import StanleyConj.HookRibbonOffBlock

/-!
# The off-block sign and the cotangent space of the special fibre

In *Exact prefix and circular counts*, `prefix_count.md` §5 at `6ea539c`, conjugation by
the component sign negates the off-block generators, fixes the parameter and induces the
identity modulo the off-block ideal. These three properties suffice. When two is
invertible, we prove that the intersection of `L` with `𝔪² + (t)` is precisely `𝔪 L`.
Thus detection by the vertical tangent directions suffices for elimination.
-/

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] {L m : Ideal A} {t : A} {ι : Type*} {y : ι → A}

/-- If a ring endomorphism induces the identity modulo `L` and negates
its generators, it acts by minus the identity on `L / (m L)` for `L ≤ m`. -/
theorem add_sign_mem (hgen : Ideal.span (Set.range y) = L) (hL : L ≤ m)
    (σ : A →+* A) (hmod : ∀ x, x - σ x ∈ L) (hy : ∀ i, σ (y i) = -y i)
    {z : A} (hz : z ∈ L) : z + σ z ∈ m * L := by
  rw [← hgen] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    simp [hy]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_add_add_comm]
    exact (m * L).add_mem hx hy
  | smul a z hz ih =>
    change z ∈ Ideal.span (Set.range y) at hz
    rw [hgen] at hz
    rw [smul_eq_mul, map_mul, show a * z + σ a * σ z =
      (a - σ a) * z + σ a * (z + σ z) by ring]
    exact (m * L).add_mem (Ideal.mul_mem_mul (hL (hmod a)) hz)
      ((m * L).mul_mem_left _ ih)

/-- The difference between an element of `m²` and its sign transform
belongs to `m L`, by expanding products of pairs of elements of `m`. -/
theorem sub_sign_mem_of_sq (hL : L ≤ m) (σ : A →+* A) (hmod : ∀ x, x - σ x ∈ L)
    {z : A} (hz : z ∈ m ^ 2) : z - σ z ∈ m * L := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    have hσy : σ y ∈ m := by simpa using m.sub_mem hy (hL (hmod y))
    rw [map_mul, show x * y - σ x * σ y =
      x * (y - σ y) + σ y * (x - σ x) by ring]
    exact (m * L).add_mem (Ideal.mul_mem_mul hx (hmod y))
      (Ideal.mul_mem_mul hσy (hmod x))
  · intro x y hx hy
    rw [map_add, add_sub_add_comm]
    exact (m * L).add_mem hx hy

/-- A sign fixing the parameter `t ∈ m` also makes the difference of
any element of `m² + (t)` and its transform a member of `m L`. -/
theorem sub_sign_mem_of_special (hL : L ≤ m) (ht : t ∈ m)
    (σ : A →+* A) (hmod : ∀ x, x - σ x ∈ L) (hfix : σ t = t)
    {z : A} (hz : z ∈ m ^ 2 ⊔ Ideal.span {t}) : z - σ z ∈ m * L := by
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [map_add, add_sub_add_comm, map_mul, hfix, ← mul_sub]
  exact (m * L).add_mem (sub_sign_mem_of_sq hL σ hmod hx)
    (Ideal.mul_mem_mul ht (hmod a))

/-- The off-block classes inject into the special-fibre cotangent space.
The identity of ideals holds for arbitrary `m` containing `L` and `t`
as long as two is invertible. -/
theorem inf_special_eq_mul (hgen : Ideal.span (Set.range y) = L) (hL : L ≤ m)
    (ht : t ∈ m) (h2 : IsUnit (2 : A)) (σ : A →+* A)
    (hmod : ∀ x, x - σ x ∈ L) (hy : ∀ i, σ (y i) = -y i) (hfix : σ t = t) :
    L ⊓ (m ^ 2 ⊔ Ideal.span {t}) = m * L := by
  apply le_antisymm
  · intro z hz
    have hmem := (m * L).add_mem (add_sign_mem hgen hL σ hmod hy hz.1)
      (sub_sign_mem_of_special hL ht σ hmod hfix hz.2)
    rw [show z + σ z + (z - σ z) = 2 * z by ring] at hmem
    obtain ⟨a, ha⟩ := h2.exists_left_inv
    simpa only [← mul_assoc, ha, one_mul] using (m * L).mul_mem_left a hmem
  · rw [pow_two]
    exact le_inf Ideal.mul_le_right (le_sup_of_le_left (mul_le_mul_right hL m))

end SymFun.HookRibbon.OffBlock
