import StanleyConj.HookRibbonInitialDifferential

/-!
# The strict total rank bound from a cut

Codex, `bdd_circular_loops.md` §§4–5 at 52e4bc7. A differential
supported on two odd paths has rank at most p−1. We use just one subset
with more X than Y vertices and no entries across its boundary. The
proof works with any imbalance, without assuming connectedness.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℂ} {S T : Finset (Fin p)}

/-- The matrix respects the cut into the selected and complementary
parts of the row and column indices. -/
def RespectsCut (A : Matrix (Fin p) (Fin p) ℂ) (S T : Finset (Fin p)) : Prop :=
  ∀ i j, A i j ≠ 0 → (i ∈ S ↔ j ∈ T)

/-- Taking both complements describes the same cut. -/
theorem RespectsCut.compl (h : RespectsCut A S T) : RespectsCut A Sᶜ Tᶜ := by
  intro i j he
  simpa only [mem_compl] using not_congr (h i j he)

/-- Subadditivity of rank in the square matrix ambient space. -/
theorem cut_rank_add (A B : Matrix (Fin p) (Fin p) ℂ) :
    (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add,
    ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _)) (Nat.le_add_right _ _)

/-- Sum of the selected rows and complementary columns covers the
matrix without overlap. This bounds rank in terms of the two restrictions. -/
theorem RespectsCut.rank_le (h : RespectsCut A S T) :
    A.rank ≤ (A.submatrix (Subtype.val : S → Fin p) id).rank +
      (A.submatrix id (Subtype.val : ↥(Tᶜ) → Fin p)).rank := by
  let P : Matrix (Fin p) S ℂ := Matrix.of fun i j => if i = j.val then 1 else 0
  let Q : Matrix ↥(Tᶜ) (Fin p) ℂ := Matrix.of fun i j => if i.val = j then 1 else 0
  let C := A.submatrix (Subtype.val : S → Fin p) id
  let D := A.submatrix id (Subtype.val : ↥(Tᶜ) → Fin p)
  have he : A = P * C + D * Q := by
    ext i j
    simp only [P,Q,C,D,Matrix.add_apply,mul_apply,of_apply,submatrix_apply,id_eq,ite_mul,
      mul_ite,one_mul,zero_mul,mul_one,mul_zero]
    rw [sum_coe_sort S (fun k => if i = k then A k j else 0),
      sum_coe_sort Tᶜ (fun k => if k = j then A i k else 0),
      sum_ite_eq,sum_ite_eq']
    simp only [mem_compl]
    by_cases hz : A i j = 0
    · simp [hz]
    · by_cases ht : j ∈ T <;> simp [h i j hz,ht]
  exact (congrArg Matrix.rank he).le.trans ((cut_rank_add _ _).trans
    (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _)))

/-- A zero composition through all middle indices remains zero when
restricted to the selected part, since the outer row fixes the part. -/
theorem RespectsCut.restrict_product (h : RespectsCut A S T) (hz : A * B = 0) :
    A.submatrix id (Subtype.val : T → Fin p) * B.submatrix (Subtype.val : T → Fin p) id = 0 := by
  ext i j
  simp only [mul_apply,submatrix_apply,id_eq,Matrix.zero_apply]
  rw [sum_coe_sort T (fun k => A i k * B k j)]
  by_cases hi : i ∈ S
  · have he := congrFun (congrFun hz i) j
    rw [mul_apply,Matrix.zero_apply] at he
    refine Eq.trans (sum_subset (subset_univ _) ?_) he
    intro k _ hk
    rw [show A i k = 0 from Classical.byContradiction fun hn => hk ((h i k hn).mp hi),zero_mul]
  · apply sum_eq_zero
    intro k hk
    rw [show A i k = 0 from Classical.byContradiction fun hn => hi ((h i k hn).mpr hk),zero_mul]

/-- Both zero products and one unbalanced cut force a strict loss of
total rank. The smaller intermediate spaces have sizes |T| and p−|S|. -/
theorem rank_sum_le_of_cut (ha : RespectsCut A T S) (hb : RespectsCut B S T)
    (hab : A * B = 0) (hba : B * A = 0) :
    A.rank + B.rank ≤ T.card + (p-S.card) := by
  have h₁ := rank_add_rank_le_card_of_mul_eq_zero (hb.restrict_product hba)
  have h₂ := rank_add_rank_le_card_of_mul_eq_zero (ha.compl.restrict_product hab)
  have h₃ := ha.rank_le
  have h₄ := hb.compl.rank_le
  simp only [Fintype.card_coe,card_compl,Fintype.card_fin] at h₁ h₂
  let rB (U : Finset (Fin p)) := (B.submatrix id (Subtype.val : U → Fin p)).rank
  change B.rank ≤ _ + rB (Tᶜ)ᶜ at h₄
  rw [compl_compl] at h₄
  unfold rB at h₄
  omega

/-- A subset of the physical vertices with strictly more X than Y
vertices, along whose boundary there are no matrix arrows. -/
def UnbalancedCut (x : NCoord p → ℂ) : Prop :=
  ∃ S T : Finset (Fin p), T.card < S.card ∧
    RespectsCut (matA x) T S ∧ RespectsCut (matB x) S T

/-- For a square-zero differential supported on separated parts, one
part with excess X vertices rules out total rank p. -/
theorem UnbalancedCut.rank_lt {x : NCoord p → ℂ} (h : UnbalancedCut x)
    (hab : matA x * matB x = 0) (hba : matB x * matA x = 0) :
    (matA x).rank + (matB x).rank < p := by
  obtain ⟨S,T,hc,ha,hb⟩ := h
  have := rank_sum_le_of_cut ha hb hab hba
  have hS : S.card ≤ p := by simpa using card_le_univ S
  omega

end SymFun.HookRibbon.Circular
