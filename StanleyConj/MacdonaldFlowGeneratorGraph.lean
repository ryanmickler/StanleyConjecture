import StanleyConj.MacdonaldFlowGeneratorChains
import StanleyConj.WindowCor

/-!
# The degree-one bound on the window chart

This module proves `MacdonaldFlow.Cone.Generators.graph_bound`. Let μ be
nonempty and s := μ′₂. For every plane weight d, the degree-one
multiplicity of d in the tangent cone of the window chart, the tangent
cone of its ideal `UnionCorr.Window.Aideal ν μ lam`, is at most

  dim T_μ(d) + #{entries of Y of weight d} + #{direct slots of weight d},

where T_μ(d) is the weight-d part of the tangent space of Haiman's chart of
μ (`chartPiece`) and the direct slots are those of
`MacdonaldFlow.Cone.directWeight` with s levels.

The proof applies `weightMultiplicity_le_of_detect` to the linear map that records,
for a tangent vector of weight d, its component in the chart of μ, its
y-component and its x-entries at the selected positions (`Entry`). If
these vanish, the x-component is a matrix commuting with y and killed by
y^s (`variation_commutes`, `variation_cutoff`), so it is zero by
`chain_zero` (`detect`). The selected positions map injectively to direct
slots of the same weight (`label`, `label_injective`, `label_weight`), so
their number in weight d is at most the number of direct slots of weight
d (`slot_le`), even when several slots have the same weight.

## Notation

W := I_ν/I_λ is the skew module with the basis of the cells of λ/ν, and a
*chain* is the set of cells of λ/ν in one column. Diagrams are in French
notation and Lean cells are pairs (row, column), counted from zero. A cell
(r, c) has weight wt(r, c) := q^c u^r with u := t⁻¹. The window chart has
as coordinates the entries of two matrices X and Y on W, centred at the
matrices of multiplication by x and by y, and the coordinates of Haiman's
chart of the Hilbert scheme at I_μ. The x-component and the y-component of
a vector of the window chart are its components in the entries of X and
of Y. The matrix entry in position (a, b) is the coefficient of the cell a
in the image of the cell b; its coordinate has weight q · wt(b)/wt(a) for
X and u · wt(b)/wt(a) for Y.

## Sources

`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 3;
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §2, (5).
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {ν μ lam : YoungDiagram} {s : ℕ}

/-- The selected positions (a, b) of the x-component: b is the bottom cell of
its chain and a is among the top s cells of its chain (all cells of the
chain if it has at most s cells). By `chain_zero` these entries determine
the x-component of a tangent vector with zero y-component. They need not
be independent. -/
abbrev Entry (ν lam : YoungDiagram) (s : ℕ) :=
  {p : Skew ν lam × Skew ν lam //
    p.2.val.1 = ν.colLen p.2.val.2 ∧ lam.colLen p.1.val.2 ≤ p.1.val.1 + s}

/-- The rank, among the growing columns in increasing order, of the column of a
cell of λ/ν. -/
def index (a : Skew ν lam) : Fin (growingColumns ν lam) :=
  Classical.choose (exists_column ((bounds a).1.trans_lt (bounds a).2))

/-- The growing column whose rank is assigned to a (`index`) is the column
of a. -/
theorem column_index (a : Skew ν lam) : column ν lam (index a) = a.val.2 :=
  Classical.choose_spec (exists_column ((bounds a).1.trans_lt (bounds a).2))

/-- The direct slot (j, i, p) of a selected position (a, b): the source j of the
network is the rank of the column of a, the sink i is the rank of the
column of b, and the level p := L − 1 − (row of a) is the number of cells
of λ/ν above a in its column, where L is the length of that column in λ.
The column of the target cell a gives the source of the network because
the weight of the entry is q · wt(b)/wt(a). -/
def label (p : Entry ν lam s) :
    Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s :=
  (index p.val.1,index p.val.2,
    ⟨lam.colLen p.val.1.val.2 - 1 - p.val.1.val.1,by
      have := (bounds p.val.1).2
      have := p.property.2
      omega⟩)

/-- The assignment of direct slots to selected positions (`label`) is
injective: the row of b is fixed by its column, and the level determines
the row of a. -/
theorem label_injective : Function.Injective (label (ν := ν) (lam := lam) (s := s)) := by
  intro p q h
  have ha := congrArg (fun r => column ν lam r.1) h
  have hb := congrArg (fun r => column ν lam r.2.1) h
  have hc := congrArg (fun r => r.2.2.val) h
  simp only [label,column_index] at ha hb hc
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ha)) (Subtype.ext (Prod.ext ?_ hb)))
  · have hp := (bounds p.val.1).2
    have hq := (bounds q.val.1).2
    rw [ha] at hc hp
    omega
  · exact p.property.1.trans ((congrArg ν.colLen hb).trans q.property.1.symm)

/-- The plane weight u · wt(b)/wt(a) of the coordinate of the entry (a, b) of Y. -/
def yWeight (ν lam : YoungDiagram) (p : Skew ν lam × Skew ν lam) : Weight :=
  dirWt .y + cellWt p.2.val - cellWt p.1.val

/-- The plane weight q · wt(b)/wt(a) of the coordinate of a selected entry (a, b)
of X. -/
def xWeight (ν lam : YoungDiagram) (s : ℕ) (p : Entry ν lam s) : Weight :=
  dirWt .x + cellWt p.val.2.val - cellWt p.val.1.val

/-- The weight of the direct slot assigned to a selected entry p of X
(`label`) equals the weight of p: for p = (a, b), both are
q^{1 + c_b − c_a} u^{r_b − r_a}, where
(r_a, c_a) and (r_b, c_b) are the cells a and b. -/
theorem label_weight (p : Entry ν lam s) :
    directWeight ν lam (label p) = xWeight ν lam s p := by
  have h := (bounds p.val.1).2
  simp only [directWeight,label,column_index,xWeight,dirWt,cellWt,wt2,p.property.1]
  ext i
  cases i <;> simp
  omega

/-- For every plane weight d, the number of selected positions of weight d is
at most the number of direct slots of weight d, by `label_injective` and
`label_weight`. -/
theorem slot_le (ν lam : YoungDiagram) (s : ℕ) (d : Weight) :
    Fintype.card (Slot (xWeight ν lam s) d) ≤
      Fintype.card (Slot (directWeight ν lam (s := s)) d) := by
  apply Fintype.card_le_of_injective
    (fun i => ⟨label i.val,(label_weight i.val).trans i.property⟩)
  exact fun _ _ h => Subtype.ext (label_injective (congrArg Subtype.val h))

/-- The weight-d part T_μ(d) of the tangent space of Haiman's chart of μ at
the origin (`UnionCorr.WGA.tanSpace`): the tangent vectors supported on
the chart coordinates of weight d. -/
abbrev chartPiece (μ : YoungDiagram) (d : Weight) :=
  tanSpace μ ⊓ wtPiece (chartWt μ) d

/-- Let μ be nonempty and let x be a tangent vector of weight d of the window
chart, so the linear part of every element of its ideal (`Aideal ν μ lam`)
vanishes at x. If the components of x in the chart of μ vanish, its y-component
vanishes on the entries of weight d, and its x-component vanishes on the
selected positions of weight d, then x = 0. -/
theorem detect {x : ACoord ν μ lam → ℂ} (h0 : (0,0) ∈ μ.cells) {d : Weight}
    (hw : x ∈ wtPiece (wA ν μ lam) d)
    (ht : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0)
    (hz : x ∘ Sum.inr = 0)
    (hy : ∀ p : Slot (yWeight ν lam) d, variation x .y p.val.1 p.val.2 = 0)
    (hx : ∀ p : Slot (xWeight ν lam (μ.colLen 1)) d,
      variation x .x p.val.val.1 p.val.val.2 = 0) :
    x = 0 := by
  have hY : variation x .y = 0 := by
    ext a b
    by_cases h : yWeight ν lam (a,b) = d
    · exact hy ⟨(a,b),h⟩
    exact hw (.inl (.y,a,b)) h
  have hX : variation x .x = 0 := by
    apply chain_zero _ (variation_commutes ht hY) (variation_cutoff h0 ht hY hz)
    intro a b hb ha
    let p : Entry ν lam (μ.colLen 1) := ⟨(a,b),hb,ha⟩
    by_cases h : xWeight ν lam (μ.colLen 1) p = d
    · exact hx ⟨p,h⟩
    exact hw (.inl (.x,a,b)) h
  funext i
  rcases i with ⟨d,a,b⟩|i
  · cases d
    · exact congrArg (fun M => M a b) hX
    · exact congrArg (fun M => M a b) hY
  · exact congrFun hz i

/-- Let μ be nonempty and s := μ′₂. For every plane weight d, the degree-one
multiplicity of d in the tangent cone of the window chart is at most
dim T_μ(d) (`chartPiece`) plus the number of entries of Y of weight d plus
the number of direct slots of weight d with s levels.

The proof applies `weightMultiplicity_le_of_detect` to the map that records the
component in the chart of μ, the y-component and the selected x-entries
of weight d. It is injective on tangent vectors of weight d by `detect`,
and `slot_le` bounds the number of selected entries. -/
theorem graph_bound (h0 : (0,0) ∈ μ.cells) (ν lam : YoungDiagram) (d : Weight) :
    weightMultiplicity (wA ν μ lam) (tangentConeIdeal (Aideal ν μ lam)) d ≤
      Module.finrank ℂ (chartPiece μ d) + Fintype.card (Slot (yWeight ν lam) d) +
        Fintype.card (Slot (directWeight ν lam (s := μ.colLen 1)) d) := by
  let Z := chartPiece μ d
  obtain ⟨π,hπ⟩ := LinearMap.exists_leftInverse_of_injective Z.subtype
    (LinearMap.ker_eq_bot.mpr Z.subtype_injective)
  let F : (ACoord ν μ lam → ℂ) →ₗ[ℂ] Z := π.comp (LinearMap.funLeft ℂ ℂ Sum.inr)
  let G : (ACoord ν μ lam → ℂ) →ₗ[ℂ] (Slot (yWeight ν lam) d → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun p => .inl (.y,p.val))
  let H : (ACoord ν μ lam → ℂ) →ₗ[ℂ] (Slot (xWeight ν lam (μ.colLen 1)) d → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun p => .inl (.x,p.val.val))
  refine le_trans (weightMultiplicity_le_of_detect (Aideal_homogeneous_wA ν μ lam) d
    ((F.prod G).prod H) ?_) ?_
  · intro x hw ht he
    have hz : x ∘ Sum.inr ∈ Z :=
      ⟨chart_tangent ht,fun i hi => hw (.inr i) hi⟩
    have hF : F x = 0 := congrArg (fun u => u.1.1) he
    have hG : G x = 0 := congrArg (fun u => u.1.2) he
    have hH : H x = 0 := congrArg Prod.snd he
    refine detect h0 hw ht ?_ (congrFun hG) (congrFun hH)
    have eq : F x = ⟨_,hz⟩ := LinearMap.congr_fun hπ ⟨_,hz⟩
    rw [eq] at hF
    exact congrArg Subtype.val hF
  · rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi]
    exact Nat.add_le_add_left (slot_le ν lam _ d) _

end MacdonaldFlow.Cone.Generators
