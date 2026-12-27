import StanleyConj.HookRibbonConeProduct

/-!
# Linear equations in a chamber of the torus

A weight is oriented if all components of its exponent vector have
the same weak sign. We use this condition only on the multiset of
linear equation weights. A weight trivial on every chosen direction
makes the whole numerator zero.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {L σ : Type} {N a b : ℕ}

/-- The exponent vector is nonnegative or nonpositive in every direction.
Zero components are allowed in either case. -/
def Oriented (x : σ → ℤ) : Prop :=
  (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0)

variable [Fintype σ]

/-- An oriented weight evaluates to a monomial or the inverse of one. -/
theorem Oriented.exists_character {x : σ → ℤ} (h : Oriented x) :
    ∃ (d : σ →₀ ℕ) (r : Bool), laurent x = if r then (character d)⁻¹ else character d := by
  have pos (y : σ → ℤ) (hy : ∀ i, 0 ≤ y i) : ∃ d : σ →₀ ℕ, laurent y = character d := by
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (y i).toNat), ?_⟩
    rw [← laurent_nat]
    congr 1
    funext i
    simp [hy i]
  rcases h with h | h
  · obtain ⟨d, hd⟩ := pos x h
    exact ⟨d, false, hd⟩
  · obtain ⟨d, hd⟩ := pos (-x) (by simpa using h)
    exact ⟨d, true, by simp [← hd, laurent, zpow_neg, Finset.prod_inv_distrib]⟩

variable [DecidableEq L]

/-- Enumerating the multiset retains repeated weights. Either a trivial
equation character makes the Euler product zero or the product has one
nonconstant oriented factor for each occurrence. -/
theorem eulerProduct_of_oriented (u : (L →₀ ℤ) →+ (σ → ℤ)) (M : Multiset (L →₀ ℤ))
    (ho : ∀ γ ∈ M, Oriented (u γ)) :
    (M.map fun γ => 1 - laurent (u γ)).prod = 0 ∨
    ∃ (w : M → σ →₀ ℕ) (rev : M → Bool), (∀ i, w i ≠ 0) ∧
      (M.map fun γ => 1 - laurent (u γ)).prod = linearProduct Finset.univ w rev := by
  classical
  choose w rev hw using fun i : M => (ho i Multiset.coe_mem).exists_character
  have hl : LinearWeights (fun i : M => (i : L →₀ ℤ)) u w rev := hw
  have eq : (M.map fun γ => 1 - laurent (u γ)).prod = linearProduct Finset.univ w rev := by
    rw [← hl.prod, ← Multiset.map_univ M (fun γ => 1 - laurent (u γ))]
    rfl
  by_cases hn : ∀ i, w i ≠ 0
  · exact Or.inr ⟨w, rev, hn, eq⟩
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    left
    rw [eq, linearProduct]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype σ] in
/-- A chamber condition on ambient coordinates implies the same condition
on the equation weights computed from any two lists of model weights. -/
theorem oriented_equationWeights {B C H : Type} [Fintype B] [Fintype C] [Fintype H]
    (w : B → L →₀ ℤ) (v : C → L →₀ ℤ) (f : H → L →₀ ℤ)
    (u : (L →₀ ℤ) →+ (σ → ℤ)) (ho : ∀ i, Oriented (u (w i))) :
    ∀ γ ∈ equationWeights w v f, Oriented (u γ) := by
  intro γ hγ
  have sub : equationWeights w v f ≤ Finset.univ.val.map w := Multiset.sub_le_self _ _
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.subset_of_le sub hγ)
  exact ho i

/-- Positivity for a multiset of oriented linear equations of the full
expected codimension, including restrictions giving zero. -/
theorem linear_positive_of_oriented (u : (L →₀ ℤ) →+ (σ → ℤ)) (M : Multiset (L →₀ ℤ))
    (ho : ∀ γ ∈ M, Oriented (u γ)) (hm : M.card = 2*N) :
    PositiveNormalization N (M.map fun γ => 1 - laurent (u γ)).prod := by
  rcases eulerProduct_of_oriented u M ho with h | ⟨w, rev, hw, he⟩
  · exact Or.inl h
  rw [he]
  exact linearProduct_positive w rev hw (by simpa using hm)

/-- The interval argument applies to the multiset of linear equation
weights without a prescribed enumeration or choices of signs. -/
theorem matrixK_positive_of_oriented (u : (L →₀ ℤ) →+ (σ → ℤ)) (M : Multiset (L →₀ ℤ))
    (c : Chamber σ (a+b+1)) (hi : CircularSquarefreeInitial a b)
    (hp : FacetIntervals (circularFacets a b)) (ho : ∀ γ ∈ M, Oriented (u γ))
    (hm : M.card + ((a+b+1)^2+1) = 2*N) :
    PositiveNormalization N ((M.map fun γ => 1 - laurent (u γ)).prod * matrixK a b c) := by
  rcases eulerProduct_of_oriented u M ho with h | ⟨w, rev, hw, he⟩
  · exact Or.inl (by rw [h, zero_mul])
  rw [he]
  exact matrixK_linear_positive_of_intervals c hi hp w rev hw (by simpa using hm)

end SymFun.HookRibbon.Characters
