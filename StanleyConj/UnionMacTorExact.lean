import StanleyConj.UnionMacTorBaseChange

/-!
# Exactness of the polynomial Koszul resolution

After setting a subset of the variables equal to zero the complex is exact
in cohomological degrees below the number of remaining variables. For a
cycle a, contraction gives d b = Xᵢ a. Modulo Xᵢ the class of b is a cycle
in the shorter problem. Lift its boundary expression, subtract a boundary
from b and cancel the non-zero-divisor Xᵢ.
-/

set_option maxHeartbeats 500000
open Module MvPolynomial
namespace UnionCorr.ConeTor
noncomputable section
variable {σ : Type} [DecidableEq σ]
local notation "P" => MvPolynomial σ ℂ

/-- The coordinate ideal setting the variables indexed by s to zero. -/
def variablesIdeal (s : Finset σ) : Ideal P := Ideal.span (X '' (s : Set σ))

/-- Adding one variable to the coordinate ideal. -/
theorem variables_insert (s : Finset σ) (i : σ) :
    variablesIdeal (insert i s) = variablesIdeal s ⊔ Ideal.span {X i} := by
  simp [variablesIdeal, Set.image_insert_eq, Ideal.span_insert, sup_comm]

/-- The quotient map setting one more variable equal to zero is defined. -/
theorem variables_le (s : Finset σ) (i : σ) : variablesIdeal s ≤ variablesIdeal (insert i s) := by
  rw [variables_insert]
  exact le_sup_left

omit [DecidableEq σ] in
/-- Multiplication by a remaining variable is injective on the coefficient
ring. Multiplication shifts just the corresponding monomial exponent. -/
theorem cancel_variable (s : Finset σ) {i : σ} (hi : i ∉ s)
    (x : P ⧸ variablesIdeal s) (hx : (X i : P) • x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (X i) * Ideal.Quotient.mk _ p = 0 at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, variablesIdeal, mem_ideal_span_X_image] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, variablesIdeal, mem_ideal_span_X_image]
  intro m hm
  obtain ⟨j, hj, h⟩ := hx (Finsupp.single i 1 + m)
    (by rw [MvPolynomial.mem_support_iff, coeff_X_mul]; exact MvPolynomial.mem_support_iff.mp hm)
  have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
  exact ⟨j, hj, by simpa [Finsupp.single_eq_of_ne hne.symm] using h⟩

omit [DecidableEq σ] in
/-- Multiplication by a remaining variable is injective in every term. -/
theorem cancel_term (s : Finset σ) {i : σ} (hi : i ∉ s)
    {n : ℕ} (a b : Cochain (variablesIdeal s) n) (h : (X i : P) • a = (X i : P) • b) :
    a = b := by
  apply sub_eq_zero.mp
  have he : (X i : P) • (a - b) = 0 := by rw [smul_sub, h, sub_self]
  exact AlternatingMap.ext fun v => cancel_variable s hi _ (DFunLike.congr_fun he v)

/-- The kernel of reduction by one more variable consists of its multiples. -/
theorem divide_value (s : Finset σ) (i : σ) (x : P ⧸ variablesIdeal s)
    (h : Ideal.Quotient.factor (variables_le s i) x = 0) :
    ∃ y, x = (X i : P) • y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, variables_insert] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_mul]
  rfl

variable [Fintype σ]

omit [Fintype σ] in
/-- Exterior coordinates allow simultaneous division of a form in the kernel. -/
theorem divide_form (s : Finset σ) (i : σ) {n : ℕ} (a : Cochain (variablesIdeal s) n)
    (h : reduce (variables_le s i) n a = 0) : ∃ b, a = (X i : P) • b := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let e := coefficients (variablesIdeal s) n
  have he (u : Set.powersetCard σ n) : Ideal.Quotient.factor (variables_le s i) (e a u) = 0 := by
    unfold e
    rw [coefficients_apply, ← reduce_apply, h]
    rfl
  choose y hy using fun u => divide_value s i (e a u) (he u)
  refine ⟨e.symm y, e.injective ?_⟩
  funext u
  rw [hy, ← show e (e.symm y) u = y u from congrFun (e.apply_symm_apply y) u]
  unfold e
  rw [coefficients_apply, coefficients_apply]
  rfl

omit [Fintype σ] [DecidableEq σ] in
/-- Every boundary after reduction lifts to a boundary before reduction. -/
theorem lift_boundary {I J : Ideal (MvPolynomial σ ℂ)} (h : I ≤ J)
    {n : ℕ} (b : Cochain J n) (hb : b ∈ boundaries J n) :
    ∃ c ∈ boundaries I n, reduce h n c = b := by
  cases n with
  | zero =>
    exact ⟨0, Submodule.zero_mem _, (map_zero _).trans ((Submodule.mem_bot ..).mp hb).symm⟩
  | succ n =>
    obtain ⟨x, rfl⟩ := hb
    obtain ⟨a, rfl⟩ := reduce_surjective h n x
    exact ⟨_, ⟨a, rfl⟩, reduce_d h n a⟩

/-- Koszul exactness below the number of remaining variables. The induction
lowers the form degree and kills one unused non-zero-divisor. -/
theorem exact_below (s : Finset σ) (n : ℕ) (hn : n + s.card < Fintype.card σ)
    (a : Cochain (variablesIdeal s) n) (ha : a ∈ cycles (variablesIdeal s) n) :
    a ∈ boundaries (variablesIdeal s) n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < (Finset.univ : Finset σ).card by rw [Finset.card_univ]; omega)
    have hx := variable_boundary _ i a ha
    exact (Submodule.mem_bot ..).mpr
      (cancel_term s hi a 0 (((Submodule.mem_bot ..).mp hx).trans (smul_zero _).symm))
  | succ n ih =>
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < (Finset.univ : Finset σ).card by rw [Finset.card_univ]; omega)
    obtain ⟨b, hb⟩ := variable_boundary _ i a ha
    have h : reduce (variables_le s i) n b ∈ cycles (variablesIdeal (insert i s)) n := by
      change d _ _ _ = 0
      rw [← reduce_d, hb, map_smul, smul_form]
      have hx : X i ∈ variablesIdeal (insert i s) :=
        Ideal.subset_span ⟨i, Finset.mem_insert_self _ _, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      ext
      simp
    have hn' : n + (insert i s).card < Fintype.card σ := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    obtain ⟨c, hc, he⟩ := lift_boundary (variables_le s i) _ (ih _ hn' _ h)
    obtain ⟨q, hq⟩ := divide_form s i (b - c) (by rw [map_sub, he, sub_self])
    have hz : d _ n c = 0 := bd_le _ n hc
    refine ⟨q, cancel_term s hi _ _ ?_⟩
    rw [← d_smul, ← hq, map_sub, hz, sub_zero, hb]

/-- The polynomial Koszul complex is exact in all positive homological degrees. -/
theorem free_exact {n : ℕ} (hn : n < Fintype.card σ) :
    cycles (⊥ : Ideal P) n = boundaries (⊥ : Ideal P) n := by
  refine le_antisymm ?_ (bd_le _ n)
  have h := exact_below (∅ : Finset σ) n (by simpa using hn)
  have he : variablesIdeal (∅ : Finset σ) = ⊥ := by simp [variablesIdeal]
  rw [he] at h
  exact fun _ ha => h _ ha

end
end UnionCorr.ConeTor
