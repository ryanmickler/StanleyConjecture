import StanleyConj.MacdonaldFlowGeneratorChains
import StanleyConj.WindowCor

/-!
# The degree-one bound on the framed graph

Keep the tangent vector of the input ideal, all entries of the
y variation and the selected entries of the x variation. On
each weight space these data detect every tangent vector.
The selected entries inject into the direct labels, including
their multiplicities.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {ν μ lam : YoungDiagram} {s : ℕ}

/-- A selected matrix entry for the x variation on the skew module.
The second index is the initial cell of the source chain. The first
index is one of the last s cells of the target chain. A shorter target
chain contributes all its cells. The definition gives a detecting list
and does not assert independence of its entries. -/
abbrev Entry (ν lam : YoungDiagram) (s : ℕ) :=
  {p : Skew ν lam × Skew ν lam //
    p.2.val.1 = ν.colLen p.2.val.2 ∧ lam.colLen p.1.val.2 ≤ p.1.val.1 + s}

/-- Physical column index in the growing alphabet. -/
def index (a : Skew ν lam) : Fin (growingColumns ν lam) :=
  Classical.choose (exists_column ((bounds a).1.trans_lt (bounds a).2))

/-- The physical label recovered from a skew cell. -/
theorem column_index (a : Skew ν lam) : column ν lam (index a) = a.val.2 :=
  Classical.choose_spec (exists_column ((bounds a).1.trans_lt (bounds a).2))

/-- Map a selected matrix entry to a direct edge. The target chain of
the matrix gives the source j of the network, and the initial cell
of the matrix source gives its sink i. This reversal comes from the
coefficient weight, which uses the cell character of the matrix source
divided by that of its target. The level counts cells above the target. -/
def label (p : Entry ν lam s) :
    Fin (growingColumns ν lam) × Fin (growingColumns ν lam) × Fin s :=
  (index p.val.1,index p.val.2,
    ⟨lam.colLen p.val.1.val.2 - 1 - p.val.1.val.1,by
      have := (bounds p.val.1).2
      have := p.property.2
      omega⟩)

/-- The source has its prescribed initial height, and the level
determines the target. Hence different entries use different slots. -/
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

/-- Plane weight of the variation of the y matrix. -/
def yWeight (ν lam : YoungDiagram) (p : Skew ν lam × Skew ν lam) : Weight :=
  dirWt .y + cellWt p.2.val - cellWt p.1.val

/-- Plane weight of the selected variation of the x matrix. -/
def xWeight (ν lam : YoungDiagram) (s : ℕ) (p : Entry ν lam s) : Weight :=
  dirWt .x + cellWt p.val.2.val - cellWt p.val.1.val

/-- With the matrix source and target converted by `label`, the plane
weight of an x variation is precisely the weight of the corresponding
direct slot. Its extra x character supplies the factor q, and the
distance to the last target cell supplies the power of u = t⁻¹.
The index convention matters even for a single selected entry. -/
theorem label_weight (p : Entry ν lam s) :
    directWeight ν lam (label p) = xWeight ν lam s p := by
  have h := (bounds p.val.1).2
  simp only [directWeight,label,column_index,xWeight,dirWt,cellWt,wt2,p.property.1]
  ext i
  cases i <;> simp
  omega

/-- The multiplicity of any selected x weight is bounded by the
multiplicity in the entire direct representation. -/
theorem slot_le (ν lam : YoungDiagram) (s : ℕ) (d : Weight) :
    Fintype.card (Slot (xWeight ν lam s) d) ≤
      Fintype.card (Slot (directWeight ν lam (s := s)) d) := by
  apply Fintype.card_le_of_injective
    (fun i => ⟨label i.val,(label_weight i.val).trans i.property⟩)
  exact fun _ _ h => Subtype.ext (label_injective (congrArg Subtype.val h))

/-- At the annihilator chart use the degree-d part of the Hilbert
tangent space. -/
abbrev chartPiece (μ : YoungDiagram) (d : Weight) :=
  tanSpace μ ⊓ wtPiece (chartWt μ) d

/-- A framed tangent direction is determined by the input deformation,
the y matrix, and the chosen coefficients of the truncated chain maps. -/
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

/-- Assume μ contains the unit cell. In each plane weight the degree-one
multiplicity of the framed annihilator graph is bounded by the sum of
the Hilbert tangent multiplicity of μ, the number of y matrix entries
and the number of direct slots at s = μ′₂.

Record the annihilator and y variations and the selected x entries.
If the first two vanish, the x variation is a chain map killed by y^s.
The selected entries detect it by `chain_zero`. The weight-preserving
injection `label` then bounds their number by the available direct slots. -/
theorem graph_bound (h0 : (0,0) ∈ μ.cells) (ν lam : YoungDiagram) (d : Weight) :
    number (wA ν μ lam) (tangentConeIdeal (Aideal ν μ lam)) d ≤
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
  refine le_trans (number_le_of_detect (Aideal_homogeneous_wA ν μ lam) d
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
