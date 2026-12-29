import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# A bilinear form along a discrete valuation

Let `k` be a field of characteristic zero, let `O` be a discrete valuation ring that contains `k`,
and let `t` be a nonzero element of its maximal ideal. Take elements `x_a` of `O`, weights
`ω_a ∈ ℕ`, and a matrix `B` over `k` such that `ω_a + ω_b = N` whenever `B_{ab} ≠ 0`. Put
`z_a = t^{ω_a} x_a`. Suppose that `Σ B_{ab} z_a D(z_b)` is killed by a nonzero element of `O` for
every derivation `D` of `O` with values in an `O`-algebra. Then the residues `x̄_a` satisfy

* `Σ B_{ab} ω_b x̄_a x̄_b = 0`, and
* `Σ B_{ab} x̄_a δ(x̄_b) = 0` for every derivation `δ` of the residue field over `k`.

This is `residue_eq_zero_of_forall_derivation`. It is the local step in the proof that an initial
ideal of an isotropic ideal is isotropic (`LagrangianLimit.lean`).

**The proof.** The residue field `κ` is formally smooth over `k`, so `O / 𝔪^n` is isomorphic to
`κ[X] / (X^n)` for every `n`, with a uniformizer mapping to `X` (`exists_truncation`). We apply the
hypothesis to the derivations `X d/dX` and `δ` (coefficientwise) of `κ[X] / (X^n)`, for `n` large.
For a derivation `D` with `D(t) = ρ t` the sum is `t^N (Σ B_{ab} x_a D(x_b) + ρ m)`, where
`m = Σ B_{ab} ω_b x_a x_b`. For `X d/dX` the residue of `ρ` is the order of `t`, which is not zero
in characteristic zero, and the residue of `D(x_b)` is zero. So the residue of `m` is zero. For `δ`
the sum then has residue `Σ B_{ab} x̄_a δ(x̄_b)`.
-/

open Polynomial IsLocalRing

namespace UnionCorr.Lagrangian

noncomputable section

/-- Every extension of fields of characteristic zero is formally smooth. Mathlib has this for
extensions that are essentially of finite type. -/
theorem formallySmooth_of_charZero (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- The linear map `D` from the `k`-algebra `A` to the `k`-algebra `S` is a derivation along the
algebra homomorphism `φ`, that is, `D (a b) = φ(a) D(b) + φ(b) D(a)`. -/
def IsDerAlong {k A S : Type*} [CommRing k] [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
    (φ : A →ₐ[k] S) (D : A →ₗ[k] S) : Prop :=
  ∀ a b, D (a * b) = φ a * D b + φ b * D a

variable {k : Type*} [Field k] [CharZero k]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]

/-- **The truncations of a discrete valuation ring.** Let `O` be a discrete valuation ring that
contains a field `k` of characteristic zero, with residue field `κ` and uniformizer `π`. For
`n ≥ 1` there is a homomorphism of `k`-algebras `O → κ[X] / (X^n)` that maps `π` to `X` and is the
residue map modulo `X`. -/
theorem exists_truncation {π : O} (hπ : Irreducible π) {n : ℕ} (hn : n ≠ 0) :
    ∃ ψ : O →ₐ[k] (ResidueField O)[X] ⧸ Ideal.span {(X : (ResidueField O)[X]) ^ n},
      ψ π = Ideal.Quotient.mk _ X ∧
        ∀ a f, ψ a = Ideal.Quotient.mk _ f → f.coeff 0 = residue O a := by
  have hsm := formallySmooth_of_charZero k (ResidueField O)
  have hm : maximalIdeal O = Ideal.span {π} := hπ.maximalIdeal_eq
  have hπm : π ∈ maximalIdeal O := hm ▸ Ideal.mem_span_singleton_self π
  let J : Ideal O := maximalIdeal O ^ n
  have hJ : J ≤ maximalIdeal O := Ideal.pow_le_self hn
  let g : O ⧸ J →ₐ[k] ResidueField O :=
    Ideal.Quotient.liftₐ J (IsScalarTower.toAlgHom k O (ResidueField O))
      (fun a ha => (residue_eq_zero_iff a).2 (hJ ha))
  have hg : ∀ a, g (Ideal.Quotient.mk J a) = residue O a := fun a => rfl
  have hgs : Function.Surjective g := fun r => by
    obtain ⟨a, rfl⟩ := residue_surjective r
    exact ⟨Ideal.Quotient.mk J a, hg a⟩
  have hker : ∀ y : O ⧸ J, g y = 0 →
      ∃ b : O, y = Ideal.Quotient.mk J π * Ideal.Quotient.mk J b := by
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hg, residue_eq_zero_iff, hm, Ideal.mem_span_singleton] at hy
    obtain ⟨b, rfl⟩ := hy
    exact ⟨b, map_mul _ _ _⟩
  have hπn : Ideal.Quotient.mk J π ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hπm n)
  have hnil : IsNilpotent (RingHom.ker (g : O ⧸ J →+* ResidueField O)) := by
    refine ⟨n, ?_⟩
    have hle : RingHom.ker (g : O ⧸ J →+* ResidueField O) ≤
        Ideal.span {Ideal.Quotient.mk J π} := by
      intro y hy
      obtain ⟨b, rfl⟩ := hker y hy
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    refine le_bot_iff.1 ((Ideal.pow_right_mono hle n).trans ?_)
    rw [Ideal.span_singleton_pow, hπn]
    simp
  let s : ResidueField O →ₐ[k] O ⧸ J :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k _) g hgs hnil
  have hs : ∀ r, g (s r) = r := fun r =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) g hgs hnil r
  let Φ : (ResidueField O)[X] →ₐ[k] O ⧸ J :=
    { eval₂RingHom (s : ResidueField O →+* O ⧸ J) (Ideal.Quotient.mk J π) with
      commutes' := fun c => by
        simp [Polynomial.algebraMap_apply] }
  have hΦC : ∀ r, Φ (C r) = s r := fun r => eval₂_C (s : ResidueField O →+* O ⧸ J) _
  have hΦX : Φ X = Ideal.Quotient.mk J π := eval₂_X (s : ResidueField O →+* O ⧸ J) _
  have hgΦ : ∀ f, g (Φ f) = f.coeff 0 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, coeff_add]
    | monomial i r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hΦC, hs, hΦX, hg,
        (residue_eq_zero_iff π).2 hπm]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · simp [hi.ne', coeff_X_pow, hi.ne]
  have happrox : ∀ m : ℕ, ∀ y : O ⧸ J, ∃ f : (ResidueField O)[X], ∃ z,
      y = Φ f + Ideal.Quotient.mk J π ^ m * z := by
    intro m
    induction m with
    | zero => exact fun y => ⟨0, y, by simp⟩
    | succ m ih =>
      intro y
      obtain ⟨b, hb⟩ := hker (y - s (g y)) (by rw [map_sub, hs, sub_self])
      obtain ⟨f, z, hz⟩ := ih (Ideal.Quotient.mk J b)
      refine ⟨C (g y) + X * f, z, ?_⟩
      rw [map_add, map_mul, hΦC, hΦX, pow_succ]
      linear_combination hb + Ideal.Quotient.mk J π * hz
  have hΦs : Function.Surjective Φ := by
    intro y
    obtain ⟨f, z, hz⟩ := happrox n y
    exact ⟨f, by rw [hz, hπn, zero_mul, add_zero]⟩
  have hunit : ∀ f : (ResidueField O)[X], f.coeff 0 ≠ 0 → IsUnit (Φ f) := by
    intro f hf
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Φ f)
    rw [← ha]
    refine IsUnit.map _ ?_
    rw [← residue_ne_zero_iff_isUnit, ← hg, ha, hgΦ]
    exact hf
  have hkerΦ : RingHom.ker Φ ≤ Ideal.span {(X : (ResidueField O)[X]) ^ n} := by
    intro f hf
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      by_contra hne
      have hdvd : (X : (ResidueField O)[X]) ^ d ∣ f :=
        X_pow_dvd_iff.2 fun j hj => ih j hj (hj.trans hd)
      obtain ⟨p, rfl⟩ := hdvd
      have hp0 : p.coeff 0 ≠ 0 := by
        simpa [coeff_X_pow_mul'] using hne
      have h0 : Φ (X ^ d * p) = 0 := hf
      rw [map_mul, map_pow, hΦX, (hunit p hp0).mul_left_eq_zero, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem] at h0
      have h1 : π ^ n ∣ π ^ d := by
        rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hm]
        exact h0
      exact absurd ((pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).1 h1) (not_le.2 hd)
  let ψ : O →ₐ[k] (ResidueField O)[X] ⧸ Ideal.span {(X : (ResidueField O)[X]) ^ n} :=
    ((Ideal.Quotient.factorₐ k hkerΦ).comp
      (Ideal.quotientKerAlgEquivOfSurjective hΦs).symm.toAlgHom).comp (Ideal.Quotient.mkₐ k J)
  have hψ : ∀ a f, Φ f = Ideal.Quotient.mk J a → ψ a = Ideal.Quotient.mk _ f := by
    intro a f h
    change Ideal.Quotient.factorₐ k hkerΦ
      ((Ideal.quotientKerAlgEquivOfSurjective hΦs).symm (Ideal.Quotient.mk J a)) = _
    have h' : (Ideal.quotientKerAlgEquivOfSurjective hΦs).symm (Ideal.Quotient.mk J a) =
        Ideal.Quotient.mk _ f := by
      rw [AlgEquiv.symm_apply_eq, ← h]
      rfl
    rw [h']
    rfl
  refine ⟨ψ, hψ π X hΦX, fun a f h => ?_⟩
  obtain ⟨f', hf'⟩ := hΦs (Ideal.Quotient.mk J a)
  rw [hψ a f' hf', Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h0 := h 0 (Nat.pos_of_ne_zero hn)
  rw [coeff_sub, sub_eq_zero] at h0
  rw [← h0, ← hgΦ, hf', hg]

variable {σ : Type*} [Fintype σ]

omit [CharZero k] in
/-- One derivation in the proof of `residue_eq_zero_of_forall_derivation`. Here `S` is a local
quotient of a truncated polynomial ring, `ε` its residue map, `τ` the image of `t`, and `y` a
nilpotent element such that only elements of `ker ε` are killed by the power `y^p`. If
`D(τ) = ρ τ` and a unit multiple of `y^p` kills `Σ B_{ab} z_a D(z_b)` divided by `τ^N`, then
`ε(Σ B_{ab} ξ_a D(ξ_b)) + ε(ρ) ε(Σ B_{ab} ω_b ξ_a ξ_b) = 0`. -/
private theorem sum_eq_of_derivation {S κ : Type*} [CommRing S] [Algebra k S] [Field κ]
    (ε : S →+* κ) (D : Derivation k S S) (B : σ → σ → k) (ω : σ → ℕ) (N : ℕ)
    (hB : ∀ a b, B a b ≠ 0 → ω a + ω b = N) (τ ρ γ : S) (ξ : σ → S) (hτ : D τ = ρ * τ)
    (hγ : ∀ s, γ * τ ^ N * s = 0 → ε s = 0)
    (h : γ * ∑ a, ∑ b, algebraMap k S (B a b) * (τ ^ ω a * ξ a) * D (τ ^ ω b * ξ b) = 0) :
    ε (∑ a, ∑ b, algebraMap k S (B a b) * ξ a * D (ξ b)) +
      ε ρ * ε (∑ a, ∑ b, algebraMap k S (B a b * ω b) * ξ a * ξ b) = 0 := by
  rw [← map_mul, ← map_add]
  apply hγ
  rw [mul_assoc]
  refine Eq.trans (congrArg (γ * ·) ?_) h
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : B a b = 0
  · simp [hab]
  have hpow : D (τ ^ ω b) = ω b * ρ * τ ^ ω b := by
    rcases Nat.eq_zero_or_pos (ω b) with h0 | h0
    · simp [h0]
    · rw [Derivation.leibniz_pow, hτ, smul_eq_mul, nsmul_eq_mul]
      obtain ⟨j, hj⟩ : ∃ j, ω b = j + 1 := ⟨ω b - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]
      ring
  rw [Derivation.leibniz, hpow, ← hB a b hab, map_mul, map_natCast, smul_eq_mul, smul_eq_mul,
    pow_add]
  ring

omit [CharZero k] in
/-- The derivation of `κ[X] / (X^n)` induced by a derivation of `κ[X]` that maps `X` to a multiple
of `X`. -/
private theorem exists_quotient_derivation {κ : Type*} [Field κ] [Algebra k κ] (n : ℕ)
    (D : Derivation k κ[X] κ[X]) (r : κ[X]) (hX : D X = r * X) :
    ∃ D' : Derivation k (κ[X] ⧸ Ideal.span {(X : κ[X]) ^ n}) (κ[X] ⧸ Ideal.span {(X : κ[X]) ^ n}),
      ∀ f, D' (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (D f) := by
  have hd : ∀ f, Ideal.Quotient.mkₐ k (Ideal.span {(X : κ[X]) ^ n}) f = 0 →
      Ideal.Quotient.mkₐ k (Ideal.span {(X : κ[X]) ^ n}) (D f) = 0 := by
    intro f hf
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hf ⊢
    obtain ⟨g, rfl⟩ := hf
    rw [Derivation.leibniz, Derivation.leibniz_pow, hX]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      refine ⟨D g + (j + 1 : ℕ) * r * g, ?_⟩
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  exact ⟨Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective k _) hd,
    fun f => Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective k _) hd f⟩

/-- **A bilinear form along a discrete valuation.** Let `O` be a discrete valuation ring that
contains a field `k` of characteristic zero, `t ≠ 0` an element of its maximal ideal, `x_a ∈ O`,
and `B` a matrix over `k` with `ω_a + ω_b = N` whenever `B_{ab} ≠ 0`. Put `z_a = t^{ω_a} x_a`.
Assume that there is `c ≠ 0` in `O` such that `c Σ B_{ab} z_a D(z_b) = 0` for every derivation `D`
of `O` along a homomorphism to a `k`-algebra. Then, in the residue field,
`Σ B_{ab} ω_b x̄_a x̄_b = 0`, and `Σ B_{ab} x̄_a δ(x̄_b) = 0` for every derivation `δ` of the
residue field over `k`. -/
theorem residue_eq_zero_of_forall_derivation {k O : Type} [Field k] [CharZero k] [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
    (B : σ → σ → k) (ω : σ → ℕ) (N : ℕ) (hB : ∀ a b, B a b ≠ 0 → ω a + ω b = N)
    {t : O} (ht0 : t ≠ 0) (ht : t ∈ maximalIdeal O) (x : σ → O) {c : O} (hc : c ≠ 0)
    (h : ∀ (S : Type) [CommRing S] [Algebra k S] (φ : O →ₐ[k] S) (D : O →ₗ[k] S),
      IsDerAlong φ D →
        φ c * ∑ a, ∑ b, algebraMap k S (B a b) * φ (t ^ ω a * x a) * D (t ^ ω b * x b) = 0) :
    (∑ a, ∑ b, algebraMap k (ResidueField O) (B a b * ω b) * residue O (x a) *
        residue O (x b) = 0) ∧
      ∀ δ : Derivation k (ResidueField O) (ResidueField O),
        ∑ a, ∑ b, algebraMap k (ResidueField O) (B a b) * residue O (x a) *
          δ (residue O (x b)) = 0 := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hπ
  obtain ⟨p, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hπ
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hu
    exact (mem_maximalIdeal _).1 (hu ▸ ht) u.isUnit
  set κ := ResidueField O with hκ
  have hchar : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  set n := p + e * N + 1 with hn
  set I : Ideal κ[X] := Ideal.span {(X : κ[X]) ^ n} with hI
  obtain ⟨ψ, hψπ, hψ⟩ := exists_truncation (k := k) hπ (n := n) (by omega)
  let ε : κ[X] ⧸ I →+* κ := Ideal.Quotient.lift I (constantCoeff : κ[X] →+* κ) (by
    intro f hf
    rw [hI, Ideal.mem_span_singleton, X_pow_dvd_iff] at hf
    exact hf 0 (by omega))
  have hε : ∀ f, ε (Ideal.Quotient.mk I f) = f.coeff 0 := fun f => rfl
  have hεψ : ∀ a, ε (ψ a) = residue O a := by
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ a)
    rw [← hf, hε, hψ a f hf.symm]
  -- An element killed by `ψ(c) ψ(t)^N` has residue zero.
  have hkill : ∀ s, ψ c * ψ t ^ N * s = 0 → ε s = 0 := by
    intro s hs
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 : ψ c * ψ t ^ N * Ideal.Quotient.mk I f =
        ψ ((v * u ^ N : Oˣ) : O) * Ideal.Quotient.mk I (X ^ (p + e * N) * f) := by
      rw [hu, hv]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hψπ]
      ring
    rw [h1, (((v * u ^ N : Oˣ).isUnit).map ψ).mul_right_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton, X_pow_dvd_iff] at hs
    have h2 := hs (p + e * N) (by omega)
    rw [hε]
    simpa [coeff_X_pow_mul'] using h2
  -- The two sums for a derivation of `κ[X] / (X^n)` that maps `X` to a multiple of `X`.
  have key : ∀ (D' : Derivation k (κ[X] ⧸ I) (κ[X] ⧸ I)) (r : κ[X] ⧸ I),
      D' (Ideal.Quotient.mk I X) = r * Ideal.Quotient.mk I X →
      ∑ a, ∑ b, algebraMap k κ (B a b) * residue O (x a) * ε (D' (ψ (x b))) +
        (residue O (u⁻¹ : Oˣ) * ε (D' (ψ (u : O))) + e * ε r) *
          ∑ a, ∑ b, algebraMap k κ (B a b * ω b) * residue O (x a) * residue O (x b) = 0 := by
    intro D' r hr
    have hτ : D' (ψ t) = (ψ (u⁻¹ : Oˣ) * D' (ψ (u : O)) + e * r) * ψ t := by
      have huu : ψ (u : O) * ψ ((u⁻¹ : Oˣ) : O) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
      rw [hu, map_mul, map_pow, hψπ, Derivation.leibniz, Derivation.leibniz_pow, hr,
        smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
      linear_combination (-(D' (ψ (u : O))) * Ideal.Quotient.mk I X ^ (j + 1)) * huu
    have hD : IsDerAlong ψ ((D' : κ[X] ⧸ I →ₗ[k] κ[X] ⧸ I).comp ψ.toLinearMap) := by
      intro a b
      change D' (ψ (a * b)) = ψ a * D' (ψ b) + ψ b * D' (ψ a)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := h _ ψ _ hD
    have h2 := sum_eq_of_derivation ε D' B ω N hB (ψ t) _ (ψ c) (fun a => ψ (x a)) hτ hkill (by
      refine Eq.trans ?_ h1
      refine congrArg (ψ c * ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
      change _ = _ * ψ (t ^ ω a * x a) * D' (ψ (t ^ ω b * x b))
      rw [map_mul ψ, map_mul ψ, map_pow ψ, map_pow ψ])
    have hεalg : ∀ r : k, ε (algebraMap k (κ[X] ⧸ I) r) = algebraMap k κ r := by
      intro r
      rw [← ψ.commutes r, hεψ]
      rfl
    simpa only [map_sum, map_mul, map_add, map_natCast, hεψ, hεalg] using h2
  -- The derivation `X d/dX` shows that the residue of `Σ B ω x x` is zero.
  have hm : ∑ a, ∑ b, algebraMap k κ (B a b * ω b) * residue O (x a) * residue O (x b) = 0 := by
    let D₁ : Derivation k κ[X] κ[X] :=
      (X : κ[X]) • (derivative' (R := κ)).restrictScalars k
    have hD₁ : ∀ f, D₁ f = X * derivative f := fun f => rfl
    obtain ⟨D', hD'⟩ := exists_quotient_derivation n D₁ 1 (by rw [hD₁, derivative_X]; ring)
    have hzero : ∀ y, ε (D' y) = 0 := by
      intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hD', hε, hD₁, coeff_X_mul_zero]
    have h1 := key D' 1 (by rw [hD', hD₁, derivative_X, mul_one, one_mul])
    simp only [hzero, mul_zero, Finset.sum_const_zero, zero_add, map_one, mul_one] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 he)
  refine ⟨hm, fun δ => ?_⟩
  -- The coefficientwise derivation `δ` gives the second statement.
  let D₂ : Derivation k κ[X] κ[X] := PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs
  have hD₂ : ∀ f i, (D₂ f).coeff i = δ (f.coeff i) := fun f i => rfl
  have hD₂X : D₂ X = 0 := by
    ext i
    rw [hD₂, coeff_X, coeff_zero]
    split_ifs <;> simp
  obtain ⟨D', hD'⟩ := exists_quotient_derivation n D₂ 0 (by rw [hD₂X, zero_mul])
  have hδ : ∀ a, ε (D' (ψ a)) = δ (residue O a) := by
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (ψ a)
    rw [← hf, hD', hε, hD₂, hψ a f hf.symm]
  have h1 := key D' 0 (by rw [hD', hD₂X, map_zero, zero_mul])
  simpa only [hm, mul_zero, add_zero, hδ] using h1

end

end UnionCorr.Lagrangian
