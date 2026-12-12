import StanleyConj.UnionIsospectralSplit
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The infinitesimal lifting property of disjoint union

Across a surjective base map with nil kernel, a lift of the union and a decomposition
over the target determine a unique lift into comaximal ideals. The coordinate algebras of the
factors are direct summands of the coordinate algebra of the union. This proves the
affine infinitesimal lifting assertion used for the union map in Theorem F.1, Step 5
of `union_correspondence_note.tex`.
-/

namespace UnionCorr.Isospectral

section NilKernel

variable {B S : Type*} [CommRing B] [CommRing S]
variable (f : B →+* S) (hf : Function.Surjective f)
variable (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x)

include hf hnil in
/-- Membership in the extended ideal implies nilpotence modulo the original ideal under the
given surjection with nil kernel. -/
private theorem nilpotent_mk_of_mem_map {I : Ideal B} {b : B} (hb : f b ∈ I.map f) :
    IsNilpotent (Ideal.Quotient.mk I b) := by
  obtain ⟨a, ha, hab⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hb
  have h : b - a ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
  have hn := (hnil _ h).map (Ideal.Quotient.mk I)
  rwa [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr ha, sub_zero] at hn

/-- If complementary elements sum to one and the first is nilpotent modulo the ideal, the second is
a unit there, so its power can be cancelled. -/
private theorem pow_mem_of_nilpotent_mk {L : Ideal B} {p q : B} {n : ℕ}
    (hs : p + q = 1) (hp : IsNilpotent (Ideal.Quotient.mk L p))
    (hpq : p ^ n * q ^ n ∈ L) : p ^ n ∈ L := by
  have hq : Ideal.Quotient.mk L q = 1 - Ideal.Quotient.mk L p := by
    rw [eq_sub_iff_add_eq, add_comm, ← map_add, hs, map_one]
  have hu : IsUnit (Ideal.Quotient.mk L (q ^ n)) := by
    rw [map_pow, hq]
    exact hp.isUnit_one_sub.pow n
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hpq
  rw [map_mul, hu.mul_left_eq_zero] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

include hf hnil in
/-- A comaximal decomposition of the image quotient extends uniquely to any given
lift of the quotient across a surjective ring map with nil kernel. -/
theorem existsUnique_disjointLift (I : Ideal B) {L₀ M₀ : Ideal S}
    (hc₀ : IsCoprime L₀ M₀) (h₀ : I.map f = L₀ ⊓ M₀) :
    ∃! LM : Ideal B × Ideal B, LM.1 ⊓ LM.2 = I ∧ IsCoprime LM.1 LM.2 ∧
      LM.1.map f = L₀ ∧ LM.2.map f = M₀ := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hsum₀⟩ := Ideal.isCoprime_iff_exists.mp hc₀
  obtain ⟨p, hp⟩ := hf p₀
  let q := 1 - p
  have hq : f q = q₀ := by
    dsimp [q]
    rw [map_sub, map_one, hp, ← hsum₀, add_sub_cancel_left]
  have hsum : p + q = 1 := add_sub_cancel p 1
  have hc : IsCoprime p q := ⟨1, 1, by simpa only [one_mul] using hsum⟩
  have hprod : f (p * q) ∈ I.map f := by
    rw [map_mul, hp, hq, h₀, Ideal.mem_inf]
    exact ⟨L₀.mul_mem_right _ hp₀, M₀.mul_mem_left _ hq₀⟩
  obtain ⟨n, hn⟩ := nilpotent_mk_of_mem_map f hf hnil hprod
  have hpow : p ^ (n + 1) * q ^ (n + 1) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← mul_pow, map_pow, pow_succ, hn, zero_mul]
  have hcpow : IsCoprime (p ^ (n + 1)) (q ^ (n + 1)) := hc.pow
  refine ⟨(addEquation I (p ^ (n + 1)), addEquation I (q ^ (n + 1))), ⟨
    addEquation_inf_addEquation hcpow hpow,
    isCoprime_of_mem hcpow (mem_addEquation I _) (mem_addEquation I _), ?_, ?_⟩, ?_⟩
  · rw [map_addEquation, h₀]
    exact addEquation_inf_eq_left (hcpow.map f)
      (by rw [map_pow, hp]; exact L₀.pow_mem_of_mem hp₀ _ (Nat.succ_pos n))
      (by rw [map_pow, hq]; exact M₀.pow_mem_of_mem hq₀ _ (Nat.succ_pos n))
  · rw [map_addEquation, h₀, inf_comm]
    exact addEquation_inf_eq_left (hcpow.symm.map f)
      (by rw [map_pow, hq]; exact M₀.pow_mem_of_mem hq₀ _ (Nat.succ_pos n))
      (by rw [map_pow, hp]; exact L₀.pow_mem_of_mem hp₀ _ (Nat.succ_pos n))
  · rintro ⟨L, M⟩ ⟨hLM, _, hL, hM⟩
    dsimp only at hLM hL hM
    have hpn : IsNilpotent (Ideal.Quotient.mk L p) :=
      nilpotent_mk_of_mem_map f hf hnil (by rw [hp, hL]; exact hp₀)
    have hqn : IsNilpotent (Ideal.Quotient.mk M q) :=
      nilpotent_mk_of_mem_map f hf hnil (by rw [hq, hM]; exact hq₀)
    rw [← hLM] at hpow ⊢
    have hpL := pow_mem_of_nilpotent_mk hsum hpn (Ideal.mem_inf.mp hpow).1
    have hqM := pow_mem_of_nilpotent_mk (by rwa [add_comm]) hqn
      (mul_comm (p ^ (n + 1)) (q ^ (n + 1)) ▸ (Ideal.mem_inf.mp hpow).2)
    apply Prod.ext
    · exact (addEquation_inf_eq_left hcpow hpL hqM).symm
    · change M = addEquation (L ⊓ M) (q ^ (n + 1))
      rw [inf_comm L M]
      exact (addEquation_inf_eq_left hcpow.symm hqM hpL).symm

end NilKernel

section FiniteProjective

variable (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]

/-- A decomposition of a finite projective quotient into comaximal factors still consists
of finite projective quotients over the base. -/
theorem finite_projective_of_disjoint (L M : Ideal B) (h : IsCoprime L M)
    [Module.Finite R (B ⧸ L ⊓ M)] [Module.Projective R (B ⧸ L ⊓ M)] :
    (Module.Finite R (B ⧸ L) ∧ Module.Projective R (B ⧸ L)) ∧
      (Module.Finite R (B ⧸ M) ∧ Module.Projective R (B ⧸ M)) := by
  let e := (quotientInfAlgEquiv R L M h).toLinearEquiv
  let : Module.Finite R ((B ⧸ L) × (B ⧸ M)) := Module.Finite.equiv e
  let : Module.Projective R ((B ⧸ L) × (B ⧸ M)) := Module.Projective.of_equiv e
  let p := LinearMap.fst R (B ⧸ L) (B ⧸ M)
  let q := LinearMap.snd R (B ⧸ L) (B ⧸ M)
  exact ⟨⟨Module.Finite.of_surjective p (fun x => ⟨(x, 0), rfl⟩),
      Module.Projective.of_split (LinearMap.inl R _ _) p (LinearMap.ext fun _ => rfl)⟩,
    ⟨Module.Finite.of_surjective q (fun y => ⟨(0, y), rfl⟩),
      Module.Projective.of_split (LinearMap.inr R _ _) q (LinearMap.ext fun _ => rfl)⟩⟩

end FiniteProjective

open MvPolynomial

/-- Polynomial families have the disjoint-union lifting property under a nil thickening
of the base ring. -/
theorem existsUnique_planeDisjointLift {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x)
    (I : Ideal (MvPolynomial (Fin 2) R)) {L₀ M₀ : Ideal (MvPolynomial (Fin 2) S)}
    (hc₀ : IsCoprime L₀ M₀) (h₀ : I.map (MvPolynomial.map f) = L₀ ⊓ M₀) :
    ∃! LM : Ideal (MvPolynomial (Fin 2) R) × Ideal (MvPolynomial (Fin 2) R),
      LM.1 ⊓ LM.2 = I ∧ IsCoprime LM.1 LM.2 ∧
      LM.1.map (MvPolynomial.map f) = L₀ ∧ LM.2.map (MvPolynomial.map f) = M₀ := by
  apply existsUnique_disjointLift (MvPolynomial.map f) (MvPolynomial.map_surjective f hf)
    _ I hc₀ h₀
  intro p hp
  apply MvPolynomial.isNilpotent_iff.mpr
  intro m
  apply hnil
  rw [RingHom.mem_ker, ← MvPolynomial.coeff_map, RingHom.mem_ker.mp hp, MvPolynomial.coeff_zero]

end UnionCorr.Isospectral
