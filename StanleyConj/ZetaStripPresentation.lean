import StanleyConj.ZetaStripShears

/-!
# Scheme equations and normalized linear symmetries

Section 4 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026) asserts
that four families of quadrics generate the full initial ideal. We state
this as an explicit hypothesis using points over commutative ℂ-algebras.
The verification of the shear identities over these rings is unconditional.
-/

open Geo MvPolynomial Matrix
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ} {D : Type} [CommRing D] [Algebra ℂ D]
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "MatD" => Matrix (Fin n) (Fin n) D
local notation "ι" => algebraMap ℂ D

/-- The A matrix of a point over a coefficient ring. -/
def blockA (z : YCoord n → D) : MatD := fun i j => z (.c (.A i j))

/-- The B matrix of a point over a coefficient ring. -/
def blockB (z : YCoord n → D) : MatD := fun j i => z (.c (.B j i))

/-- The four families bA, AB + abI, BA + abI and the minors of A in §1.
The last condition is an identity of entries, valid over nonreduced rings. -/
def Relations (a : D) (A B : MatD) (b : D) : Prop :=
  b • A = 0 ∧ A * B = (-(a*b)) • (1 : MatD) ∧ B * A = (-(a*b)) • (1 : MatD) ∧
    ∀ i j k l, A i j * A k l = A i l * A k j

/-- The scheme generation assertion of §4 in evaluation form. Requiring the
equivalence for every algebra includes both universal quotient rings. -/
def QuadricPresentation (n : ℕ) : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra ℂ D] (z : YCoord n → D),
    (∀ f ∈ tangentConeIdeal (Yideal n), aeval z f = 0) ↔
      Relations (z .ap) (blockA z) (blockB z) (z (.c .Bp))

/-- Evaluate the tensor of the shear after scalar extension. -/
def extendedShear (R : Mat →ₗ[ℂ] Mat) (A : MatD) : MatD :=
  fun j i => ∑ k, ∑ l, ι (tensor R i j k l) * A k l

/-- A double sum of skew terms vanishes, since two is invertible in D. -/
private theorem skew_sum (f : Fin n → Fin n → D) (h : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  let x := ∑ i, ∑ j, f i j
  have he : x + x = 0 := by
    change x + (∑ i, ∑ j, f i j) = 0
    rw [Finset.sum_comm]
    unfold x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => h i j
  have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact he
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The left product A R(A) vanishes by alternation in the column indices. -/
theorem MinorShear.mul_left {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R) (A : MatD)
    (hm : ∀ i j k l, A i j * A k l = A i l * A k j) : A * extendedShear R A = 0 := by
  ext p i
  simp only [Matrix.mul_apply, extendedShear, Finset.mul_sum, Matrix.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  apply skew_sum
  intro j l
  have hs : ι (tensor R i j k l) + ι (tensor R i l k j) = 0 := by
    rw [← map_add, show tensor R i j k l + tensor R i l k j = 0 from (h i j k l).2, map_zero]
  rw [mul_left_comm, mul_left_comm (A p l), hm, ← add_mul, hs, zero_mul]

/-- The right product R(A) A vanishes by alternation in the row indices. -/
theorem MinorShear.mul_right {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R) (A : MatD)
    (hm : ∀ i j k l, A i j * A k l = A i l * A k j) : extendedShear R A * A = 0 := by
  ext j p
  simp only [Matrix.mul_apply, extendedShear, Finset.sum_mul, Matrix.zero_apply]
  apply skew_sum
  intro i k
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro l _
  have hs : ι (tensor R i j k l) + ι (tensor R k j i l) = 0 := by
    rw [← map_add, show tensor R i j k l + tensor R k j i l = 0 from (h i j k l).1, map_zero]
  rw [mul_assoc, mul_assoc, hm, mul_comm (A k p), ← add_mul, hs, zero_mul]

/-- Extend a linear functional on matrices by its values on matrix units. -/
def extendedForm (l : Mat →ₗ[ℂ] ℂ) (A : MatD) : D :=
  ∑ i, ∑ j, ι (l (Matrix.single i j 1)) * A i j

/-- In the original field the scalar extension recovers the functional. -/
theorem extendedForm_self (l : Mat →ₗ[ℂ] ℂ) (A : Mat) : extendedForm l A = l A := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [extendedForm, Algebra.algebraMap_self, RingHom.id_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- In the original field the tensor expansion recovers the endomorphism. -/
theorem extendedShear_self (R : Mat →ₗ[ℂ] Mat) (A : Mat) : extendedShear R A = R A := by
  ext j i
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [extendedShear, tensor, Algebra.algebraMap_self, RingHom.id_apply, map_sum,
    Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, ← map_smul,
    Matrix.smul_single, smul_eq_mul, mul_one]

/-- The normalized transformation over a complex algebra. -/
def transform (v w : ℂ) (R : Mat →ₗ[ℂ] Mat) (l : Mat →ₗ[ℂ] ℂ) (N : Mat)
    (z : YCoord n → D) : YCoord n → D
  | .ap => ι v * z .ap + extendedForm l (blockA z)
  | .c .Bp => ι w * z (.c .Bp)
  | .c (.A i j) => z (.c (.A i j))
  | .c (.B j i) => ι (v*w) * z (.c (.B j i)) +
      (extendedShear R (blockA z) j i + z (.c .Bp) * ι (N j i))

/-- An arbitrary linear functional of A is killed by b under the first relation. -/
theorem extendedForm_mul_zero (l : Mat →ₗ[ℂ] ℂ) {A : MatD} {b : D}
    (hb : b • A = 0) : extendedForm l A * b = 0 := by
  simp only [extendedForm, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [mul_assoc, mul_comm (A i j), ← smul_eq_mul b, ← Matrix.smul_apply, hb, Matrix.zero_apply,
    mul_zero]

/-- The four families of relations are preserved over every complex algebra.
This includes all three independent shear parameters. -/
theorem transform_relations (v w : ℂ) {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R)
    (l : Mat →ₗ[ℂ] ℂ) (N : Mat) (z : YCoord n → D)
    (hz : Relations (z .ap) (blockA z) (blockB z) (z (.c .Bp))) :
    let t := transform v w R l N z
    Relations (t .ap) (blockA t) (blockB t) (t (.c .Bp)) := by
  obtain ⟨hb, hab, hba, hm⟩ := hz
  have he : blockB (transform v w R l N z) =
      ι (v*w) • blockB z + (extendedShear R (blockA z) + z (.c .Bp) • N.map ι) := rfl
  have hp : -(transform v w R l N z .ap * transform v w R l N z (.c .Bp)) =
      ι (v*w) * -(z .ap * z (.c .Bp)) := by
    simp only [transform, map_mul]
    linear_combination -(ι w) * extendedForm_mul_zero l hb
  dsimp only
  unfold Relations
  rw [he, hp, show blockA (transform v w R l N z) = blockA z from rfl]
  refine ⟨?_, ?_, ?_, hm⟩
  · change (ι w * z (.c .Bp)) • blockA z = 0
    rw [mul_smul, hb, smul_zero]
  · rw [mul_add, mul_add, Matrix.mul_smul, hab, h.mul_left _ hm, Matrix.mul_smul, ← Matrix.smul_mul,
      hb, zero_mul, zero_add, add_zero, smul_smul]
  · rw [add_mul, add_mul, Matrix.smul_mul, hba, h.mul_right _ hm, Matrix.smul_mul, ← Matrix.mul_smul,
      hb, mul_zero, zero_add, add_zero, smul_smul]

/-- For a complex block map with Q equal to the scalar vw, the same
formula computes its linear substitution after any extension of scalars. -/
theorem HasBlocks.eval_transform {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (h : HasBlocks F v w Q R l N) (hq : ∀ B, Q B = (v*w) • B) (z : YCoord n → D) :
    (aeval (R := ℂ) z).comp (linSubst F) = aeval (transform v w R l N z) := by
  have he (m : YCoord n) : linSubst F (X m) =
      transform v w R l N (X : YCoord n → MvPolynomial (YCoord n) ℂ) m := by
    apply MvPolynomial.funext
    intro x
    have hx : point (x .ap) (blockA x) (blockB x) (x (.c .Bp)) = x := by
      funext y
      rcases y with _ | (_ | _ | _) <;> rfl
    have h' := h (x .ap) (blockA x) (blockB x) (x (.c .Bp))
    rw [hx, hq, ← extendedForm_self l, ← extendedShear_self R] at h'
    have hx' : eval x (linSubst F (X m)) = (F.val *ᵥ x) m := by simp [mulVec, dotProduct]
    rw [hx', h']
    rcases m with _ | (_ | _ | _) <;>
      simp [point, transform, extendedForm, extendedShear, blockA, blockB, algebraMap_eq]
  ext m
  rw [AlgHom.comp_apply, he, aeval_X]
  rcases m with _ | (_ | _ | _) <;>
    simp [transform, extendedForm, extendedShear, blockA, algebraMap_eq, algHom_C]

/-- Under the presentation of §4 the normalized block criterion is necessary
and sufficient. Only the reverse implication uses the presentation. -/
theorem HasBlocks.mem_linSymm_iff {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (hn : 4 ≤ n) (hp : QuadricPresentation n) (h : HasBlocks F v w Q R l N) :
    F ∈ linSymm I ↔ (∀ B, Q B = (v*w) • B) ∧ MinorShear R := by
  refine ⟨fun hF => h.necessary hn hF, ?_⟩
  rintro ⟨hq, hr⟩
  let π := Ideal.Quotient.mkₐ ℂ (I)
  let z := fun m : YCoord n => π (X m)
  have he : aeval (R := ℂ) z = π := by ext m; rw [aeval_X]
  have hz := (hp _ z).mp (by
    intro f hf
    rw [he, show π = Ideal.Quotient.mkₐ ℂ (I) from rfl, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  have ht := (hp _ _).mpr (transform_relations v w hr l N z hz)
  change (I).map (linSubst F) ≤ I
  rw [MonSymm.map_le_iff]
  intro f hf
  have hf' := ht f hf
  rw [← h.eval_transform hq z, AlgHom.comp_apply, he] at hf'
  exact Ideal.Quotient.eq_zero_iff_mem.mp hf'

end
end UnionCorr.StripCone
