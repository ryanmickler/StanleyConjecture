import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-!
# Elimination of the off-block ideal by derivations

The local algebra argument in *Exact prefix and circular counts*,
`prefix_count.md` §5 at `6ea539c`, applies over any field of characteristic
zero. We use the Euler derivation in place of the order-by-order extraction
of coefficients in the note. On the associated graded ring of the ideal it
acts by the degree. Thus every invariant in the ideal belongs to all its
powers, even when the chosen derivations do not commute.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {K : Type*} [Field K] {A : Type u} [CommRing A] [Algebra K A]
  {ι : Type*} {L : Ideal A} {t : A}

/-- Evaluation of an algebra-linear combination of derivations at one element. -/
theorem combination_apply [Fintype ι] (c : ι → A) (D : ι → Derivation K A A) (z : A) :
    (∑ i, c i • D i : Derivation K A A) z = ∑ i, c i * D i z := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

/-- A derivation taking values in `L` and fixing a generating family acts by
multiplication by `k` on the quotient of `L ^ k` by `L ^ (k + 1)`. -/
theorem euler_mod_pow_succ {y : ι → A} (hgen : Ideal.span (Set.range y) = L)
    (E : Derivation K A A) (hE : ∀ z, E z ∈ L) (hy : ∀ i, E (y i) = y i)
    (k : ℕ) {z : A} (hz : z ∈ L ^ k) :
    E z - (k : A) * z ∈ L ^ (k + 1) := by
  induction k generalizing z with
  | zero => simpa using hE z
  | succ k ih =>
    rw [pow_succ, ← hgen] at hz
    obtain ⟨a, ha, rfl⟩ :=
      (Submodule.mem_ideal_smul_span_iff_exists_sum
        ((Ideal.span (Set.range y)) ^ k) y z).mp hz
    rw [hgen] at ha
    rw [Finsupp.sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hi : y i ∈ L := hgen ▸ Ideal.subset_span (Set.mem_range_self i)
    rw [smul_eq_mul, Derivation.leibniz, hy, smul_eq_mul, smul_eq_mul, Nat.cast_succ,
      show a i * y i + y i * E (a i) - ((k : A) + 1) * (a i * y i) =
        (E (a i) - (k : A) * a i) * y i by ring, pow_succ L (k + 1)]
    exact Ideal.mul_mem_mul (ih (ha i)) hi

/-- In characteristic zero a positive degree is a unit. Hence an invariant
in a positive power of the ideal belongs to the next power. -/
theorem mem_pow_succ_of_euler [CharZero K] {y : ι → A}
    (hgen : Ideal.span (Set.range y) = L) (E : Derivation K A A)
    (hE : ∀ z, E z ∈ L) (hy : ∀ i, E (y i) = y i)
    {k : ℕ} (hk : k ≠ 0) {z : A} (hz : z ∈ L ^ k) (hEz : E z = 0) :
    z ∈ L ^ (k + 1) := by
  have hm := euler_mod_pow_succ hgen E hE hy k hz
  rw [hEz, zero_sub] at hm
  have hu : IsUnit (k : A) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := K) |>.mpr hk)).map
      (algebraMap K A)
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  simpa only [neg_neg, ← mul_assoc, hb, one_mul] using
    (L ^ (k + 1)).mul_mem_left b ((L ^ (k + 1)).neg_mem hm)

/-- Any ideal disjoint from the powers of `t` vanishes under a map to an
extension field keeping `t` and every unit nonzero. The prime used for the
specialization need not be a maximal ideal. -/
theorem exists_field_of_pow_notMem (h : ∀ n : ℕ, t ^ n ∉ L) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : A →ₐ[K] F),
      (∀ z ∈ L, φ z = 0) ∧ φ t ≠ 0 ∧ ∀ z : A, IsUnit z → φ z ≠ 0 := by
  have hdis : Disjoint (L : Set A) (Submonoid.powers t : Set A) := by
    refine Set.disjoint_left.mpr fun z hz hzt => ?_
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff z t).mp hzt
    exact h n hz
  obtain ⟨P, hp, hLP, hPt⟩ := L.exists_le_prime_disjoint _ hdis
  let F := FractionRing (A ⧸ P)
  let φ : A →ₐ[K] F := (IsScalarTower.toAlgHom K (A ⧸ P) F).comp (Ideal.Quotient.mkₐ K P)
  have hφ (z : A) : φ z = 0 ↔ z ∈ P := by
    change algebraMap (A ⧸ P) F (Ideal.Quotient.mk P z) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ P) F), Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨F, inferInstance, inferInstance, φ, fun z hz => (hφ z).mpr (hLP hz),
    fun ht => Set.disjoint_left.mp hPt ((hφ t).mp ht) (Submonoid.mem_powers t),
    fun _ hu => (hu.map φ).ne_zero⟩

variable [CharZero K] [IsNoetherianRing A] [IsLocalRing A]

/-- Krull intersection for the Euler derivation. No nonzero invariant lies
in a proper ideal on whose generators the derivation acts as the identity,
provided all its values belong to the ideal. -/
theorem eq_zero_of_euler {y : ι → A} (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (E : Derivation K A A) (hE : ∀ z, E z ∈ L)
    (hy : ∀ i, E (y i) = y i) {z : A} (hz : z ∈ L) (hEz : E z = 0) : z = 0 := by
  have hproper : L ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hL
  rw [← Ideal.mem_bot, ← L.iInf_pow_eq_bot_of_isLocalRing hproper, Ideal.mem_iInf]
  intro k
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    by_cases hk : k = 0
    · simpa [hk] using hz
    · exact mem_pow_succ_of_euler hgen E hE hy hk ih hEz

variable [Fintype ι] [DecidableEq ι] {y : ι → A}

/-- If the derivations differentiate the generators as independent coordinates,
their common kernel intersects the off-block ideal trivially. -/
theorem eq_zero_of_derivations (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (D : ι → Derivation K A A)
    (hD : ∀ i j, D i (y j) = if i = j then 1 else 0)
    {z : A} (hz : z ∈ L) (hDz : ∀ i, D i z = 0) : z = 0 := by
  refine eq_zero_of_euler hgen hL (∑ i, y i • D i) ?_ ?_ hz ?_
  · intro x
    rw [combination_apply]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hgen ▸
      Ideal.subset_span (Set.mem_range_self i))
  · intro j
    simp [combination_apply, hD]
  · simp [combination_apply, hDz]

/-- No power of a non-nilpotent parameter fixed by coordinate derivations
belongs to the off-block ideal. The ambient ring may have zero divisors. -/
theorem pow_notMem_of_derivations (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (D : ι → Derivation K A A)
    (hD : ∀ i j, D i (y j) = if i = j then 1 else 0)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) (n : ℕ) : t ^ n ∉ L := by
  intro hn
  exact hne n (eq_zero_of_derivations hgen hL D hD hn fun i => by
    simp [Derivation.leibniz_pow, ht])

/-- Specialize every generator to zero while keeping the parameter and all
units nonzero, under the exact coordinate-derivative hypotheses of §5. -/
theorem exists_field_of_derivations (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (D : ι → Derivation K A A)
    (hD : ∀ i j, D i (y j) = if i = j then 1 else 0)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : A →ₐ[K] F),
      (∀ i, φ (y i) = 0) ∧ φ t ≠ 0 ∧ ∀ z : A, IsUnit z → φ z ≠ 0 := by
  obtain ⟨F, _, _, φ, hφ, hφt, hunit⟩ := exists_field_of_pow_notMem (K := K)
    (pow_notMem_of_derivations hgen hL D hD ht hne)
  exact ⟨F, inferInstance, inferInstance, φ,
    fun i => hφ _ (hgen ▸ Ideal.subset_span (Set.mem_range_self i)), hφt, hunit⟩

end SymFun.HookRibbon.OffBlock
