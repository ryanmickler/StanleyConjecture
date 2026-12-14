import StanleyConj.MacdonaldFlowGeneratorBound
import StanleyConj.MacdonaldFlowGeneratorFrame
import StanleyConj.MacdonaldFlowGeneratorGraph
import StanleyConj.WGAAssembly
import StanleyConj.MacdonaldFlowTriangle

/-!
# The framed comparison for degree-one generators

We use Proposition 2.4 and Corollary 4.5 of the algebraic window
germ note (`window_germ_algebraic.tex`, build of 8 December 2026),
with ν as nested input. Only the inclusion of the displayed equations
in the ideal of the framed graph is needed. This avoids using
irreducibility of the nested Hilbert scheme for this bound.
`on_union` uses Claim K separately to obtain point membership from
Schur support. The distinction allows `nonempty_presentation_of_onUnion`
to be used directly whenever point membership is already known.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window StairTC

variable {σ : Type} [Fintype σ] {μ ν lam : YoungDiagram}

/-- Adding equations can only decrease the number of degree-one
generators. Homogeneity is unnecessary for this direction. -/
theorem number_mono {I J : Ideal (MvPolynomial σ ℂ)} (h : I ≤ J)
    (w : σ → Weight) (d : Weight) : number w J d ≤ number w I d := by
  let f := Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ ℂ J)
    (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (h hp))
  have hm : piece w J d ≤ (piece w I d).map f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨coord I i.val,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hm).trans (number_map_le f.toLinearMap d)

/-- Swapping the two inputs preserves the union equations. -/
def swap (μ ν lam : YoungDiagram) : TVar μ ν lam ≃ TVar ν μ lam where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv x := by rcases x with x|x|x <;> rfl
  right_inv x := by rcases x with x|x|x <;> rfl

/-- The chart of a disjoint union is symmetric in its factors. -/
theorem swap_point {z : TVar ν μ lam → ℂ} (hz : z ∈ unionSet ν μ lam) :
    z ∘ swap μ ν lam ∈ unionSet μ ν lam := by
  obtain ⟨hν,hμ,hl,hs,hi⟩ := hz
  exact ⟨hμ,hν,hl,(sup_comm _ _).trans hs,hi.trans (inf_comm _ _)⟩

/-- The union ideal is the inverse image under transposition of the two
lists of chart coordinates. -/
theorem swap_ideal (μ ν lam : YoungDiagram) :
    unionIdeal μ ν lam = (unionIdeal ν μ lam).comap (rename (swap μ ν lam)) := by
  ext f
  rw [Ideal.mem_comap]
  constructor
  · intro hf z hz
    rw [aeval_eq_eval,eval_rename,← aeval_eq_eval]
    exact hf _ (swap_point hz)
  · intro hf z hz
    have he := hf _ (swap_point hz)
    rw [aeval_eq_eval,eval_rename] at he
    have hh : (z ∘ swap ν μ lam) ∘ swap μ ν lam = z := by
      funext i
      rcases i with i|i|i <;> rfl
    rw [hh] at he
    rwa [aeval_eq_eval]

/-- The cone ideal at an input on the union vanishes at the origin. -/
theorem cone_origin (h : OnUnion μ ν lam) :
    ∀ f ∈ tangentConeIdeal (unionIdeal μ ν lam), constantCoeff f = 0 := by
  suffices he : tangentConeIdeal (unionIdeal μ ν lam) ≤ RingHom.ker
      (constantCoeff : MvPolynomial (TVar μ ν lam) ℂ →+* ℂ) from fun _ hf => he hf
  rw [tangentConeIdeal,Ideal.span_le]
  rintro _ ⟨g,hg,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,lowForm,constantCoeff_eq,coeff_homogeneousComponent]
  split
  · rw [← constantCoeff_eq]
    exact h g hg
  · rfl

/-- Swap the two input charts so that ν is nested in λ and μ is the
annihilator diagram. The permutation of coordinates identifies the
union ideals and their lowest-form ideals. Equivariance in the forward
direction is enough to transfer the generator bound back to (μ,ν;λ). -/
theorem number_swap_le (μ ν lam : YoungDiagram) (d : Weight) :
    number (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d ≤
      number (wT ν μ lam) (tangentConeIdeal (unionIdeal ν μ lam)) d := by
  let e := renameEquiv ℂ (swap μ ν lam)
  have hi : tangentConeIdeal (unionIdeal ν μ lam) =
      (tangentConeIdeal (unionIdeal μ ν lam)).map e := by
    rw [swap_ideal μ ν lam,tangentConeIdeal_comap_renameEquiv]
    exact (Ideal.map_comap_of_surjective _ e.surjective _).symm
  apply number_le_of_equivariant (wT_deg _ _ _) (wT_deg _ _ _) (Ideal.quotientEquivAlg _ _ e hi)
  intro i
  refine ⟨X (swap μ ν lam i),?_,?_⟩
  · have he : wT μ ν lam i = wT ν μ lam (swap μ ν lam i) := by
      rcases i with i|i|i <;> rfl
    rw [Function.comp_apply,he]
    exact isWeightedHomogeneous_X ℂ (addDeg ∘ wT ν μ lam) _
  · change Ideal.Quotient.mk _ (rename (swap μ ν lam) (X i)) = _
    rw [rename_X]

/-- Positive ordinary LR coefficient places the monomial point on the
union correspondence. The integral pairing has nonzero specialization
at the Schur point, whereas outside the union the cone restriction
vanishes. Claim K equates these quantities up to a nonzero scalar.
This is where the proof from Schur support uses `UnionCorr.unionMacAll`.
The framed generator bound itself takes point membership as an input. -/
theorem on_union (h : Supported μ ν lam) : OnUnion μ ν lam := by
  obtain ⟨P,hP⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  by_contra hn
  apply h.macPair_ne_zero hP
  rw [macPair_eq_claimKFactor_mul_corrRestrK hP,corrRestrK,ite_eq_left h.size.symm,
    FKProofs.kEval_kTC_of_not_onUnion hn,zero_div,mul_zero]

/-- Swapping the inputs fixes the origin of the chart. -/
theorem on_union_swap (h : OnUnion μ ν lam) : OnUnion ν μ lam := by
  intro f hf
  have hg : rename (swap ν μ lam) f ∈ unionIdeal μ ν lam := by
    rwa [swap_ideal ν μ lam,Ideal.mem_comap] at hf
  simpa [constantCoeff_rename] using h _ hg


/-- No variable on the framed incidence chart has a degree
component before refinement. -/
theorem aWt_plane (ν μ lam : YoungDiagram) (i : AVar ν μ lam) : aWt ν μ lam i .deg = 0 := by
  rcases i with i|i|i
  · exact chartWt_deg _ i
  · change pqWt ν lam i .deg = 0
    rcases i with ⟨⟨d,a,b⟩,h⟩
    cases d <;> simp [pqWt,dirWt,cellWt]
  · exact wA_deg _ _ _ i

/-- Character L of the free chart coordinates in `UnionCorr.WGA.lowFormsA`,
with ν in the nested position. For W = I_ν/I_λ and Q_ν the sum of the
cell characters of ν, it is the tangent character of ν plus
`(1 − (1 − q)(1 − u) Q_ν)` times the dual character of W.
These free coordinates and the frame variables are separate summands
of the comparison in `framed_bound`. -/
def smoothChar (ν lam : YoungDiagram) : UnionCorr.Char :=
  tanChar ν + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar ν.cells) *
    conj (qChar (lam.cells \ ν.cells))

/-- Assume both inputs contain the unit cell, ν ⊆ λ, the sizes match
and the swapped monomial point lies on the union. Let C count the
degree-one generators of the original cone by plane weight. Write
D = End(W) for the frame character of W = I_ν/I_λ, uD for the y
variation, T_μ for the first input tangent character and Dₛ for the
direct slots. The conclusion supplies free weights L of character
`smoothChar` and proves `C + D ≤ T_μ + uD + Dₛ + L` weight by weight.

`UnionCorr.WGA.chartTC` adds the frame. Point membership gives exact
additivity of its multiplicity by `number_extend`. On the other side,
the inclusion `UnionCorr.WGA.aIdeal_le_piIdeal`, the lowest-form chart
isomorphism and `graph_bound` suffice for the upper bound. No equality
of the two framed ideals is assumed. -/
theorem framed_bound (h0 : (0,0) ∈ μ.cells) (hν : (0,0) ∈ ν.cells)
    (hn : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion ν μ lam) :
    ∃ L : Fin (2*ν.size + μ.size) → Weight, (∀ i, L i .deg = 0) ∧
      ∑ i, ex (L i) = smoothChar ν lam ∧ ∀ d : Weight,
        number (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d +
          Fintype.card (Slot (glWt ν lam) d) ≤
        Module.finrank ℂ (chartPiece μ d) + Fintype.card (Slot (yWeight ν lam) d) +
          Fintype.card (Slot (directWeight ν lam (s := μ.colLen 1)) d) +
          Fintype.card (Slot L d) := by
  obtain ⟨e,_,he⟩ := chartTC ν μ lam hn hν
  obtain ⟨L,g,_,hL,hχ,hg⟩ := lowFormsA ν μ lam hn hν (by omega)
  refine ⟨L,hL,hχ,fun d => ?_⟩
  have hl (i : LVar ν μ lam) : lWt ν μ lam i .deg = 0 := by
    cases i with
    | inl i => exact wT_deg _ _ _ i
    | inr i => exact glWt_deg _ _ i
  have hm (i : ACoord ν μ lam ⊕ Fin (2*ν.size + μ.size)) :
      Sum.elim (wA ν μ lam) L i .deg = 0 := by
    cases i with
    | inl i => exact wA_deg _ _ _ i
    | inr i => exact hL i
  have htc : tcAt (aIdeal ν μ lam) (aPt ν μ lam) ≤ tcAt (piIdeal ν μ lam) (aPt ν μ lam) :=
    Ideal.span_mono (Set.image_mono (Ideal.map_mono (aIdeal_le_piIdeal ν μ lam)))
  have h₁ := number_le_of_equivariant hl (aWt_plane ν μ lam) e he d
  have h₂ := number_le_of_equivariant (aWt_plane ν μ lam) hm g hg d
  rw [tangentConeIdeal_map_rename_inl] at h₁ h₂
  unfold lWt at h₁
  refine (Nat.add_le_add_right (number_swap_le μ ν lam d) _).trans ?_
  rw [← number_extend (wT ν μ lam) (glWt ν lam) _ (cone_origin hu) d]
  exact h₁.trans ((number_mono htc _ _).trans (h₂.trans
    ((number_extend_le _ _ _ _).trans (Nat.add_le_add_right (graph_bound h0 ν lam d) _))))

end MacdonaldFlow.Cone.Generators
