import StanleyConj.GeoSplit
import StanleyConj.GeoDet
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Proofs of five dimension statements

This file proves five statements of textbook dimension theory.

* `krullDim_le_card`: `dim ℂ[σ]/I ≤ |σ|`.
* `le_krullDim_of_injective`: a domain `ℂ[σ]/P` into which `ℂ[y_1, …, y_d]` embeds has
  dimension at least `d`.
* `krullDim_ker_le`: for `g ≠ 0` and `φ : ℂ[σ] → ℂ[y_1, …, y_d][g⁻¹]`,
  `dim ℂ[σ]/ker φ ≤ d`.
* `eq_of_le_of_krullDim_eq`: primes `Q ≤ P` of `ℂ[σ]` with `dim ℂ[σ]/P = dim ℂ[σ]/Q` are
  equal.
* `krullDim_extSum`: `dim ℂ[σ]/extSum I₊ I₋ = dim ℂ[𝕍⁺]/I₊ + dim ℂ[𝕍⁻]/I₋` for proper
  ideals.

The general results proved on the way are in the namespace `Geo.KrullAux`:
* the Krull dimension is preserved by an injective integral ring map
  (`ringKrullDim_eq_of_isIntegral_of_injective`, from going up and incomparability);
* for a nonzero finitely generated algebra `A` over a field, Noether normalization
  `k[x_1, …, x_s] → A` gives `dim A = s` (`exists_noether`), and if `A` is a domain then
  `trdeg_k A = s` (`trdeg_eq_of_integral`);
* `dim (A ⊗_k B) = dim A + dim B` for nonzero finitely generated algebras over a field
  (`ringKrullDim_tensorProduct`);
* `ℂ[σ]/extSum I₊ I₋ ≅ ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` (`extSumEquiv`).

The statement `isPrime_extSum` is proved in `GeoKrullPrime.lean` (it needs `IsAlgClosed ℂ`), and
`krullDim_eq_of_hilb_eq` in `GeoKrullHilb.lean`.

**Sources.** Stacks Project (version of 14 July 2026), Chapter 10 (Commutative Algebra):
Lemma 10.112.3 (tag 00OJ) and Lemma 10.112.4 (tag 00OK) on the dimension and integral ring
maps, Lemma 10.115.4 (tag 00OY, Noether normalization, with `dim S = r`, and for `I = 0` the
dimension of a polynomial ring), Lemma 10.116.1 (tag 00P0, `dim S = trdeg` for a finite type
domain over a field). The statements are proved here from Mathlib and these facts.

The section variables include `[DecidableEq σ]`. That instance is unused in some of them, so the
linter for unused section variables is switched off in this file.
-/

set_option linter.unusedSectionVars false

open MvPolynomial TensorProduct

namespace Geo

namespace KrullAux

section Integral

variable {R S : Type*} [CommRing R] [CommRing S]

/-- An integral ring map `f : R → S` gives `dim S ≤ dim R` (Stacks Project, Lemma 10.112.3, tag
00OJ). A strict chain of primes of `S` contracts to a strict chain of primes of `R`
(incomparability, Mathlib's `Ideal.IsIntegral.comap_lt_comap`), and
`Order.krullDim_le_of_strictMono` applies. -/
theorem ringKrullDim_le_of_isIntegral (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) fun p q hpq => ?_
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
  exact Ideal.IsIntegral.comap_lt_comap (R := R) (A := S) hpq

/-- An injective integral ring map `f : R → S` gives `dim R ≤ dim S`, one inequality of Stacks
Project, Lemma 10.112.4 (tag 00OK). The first prime of a chain of `R` has a prime of `S` over it
(`Ideal.exists_ideal_over_prime_of_isIntegral`, lying over), and the chain lifts to a chain of `S`
of the same length (`Ideal.exists_ltSeries_of_hasGoingUp`, going up). -/
theorem ringKrullDim_le_of_isIntegral_of_injective (f : R →+* S) (hf : f.IsIntegral)
    (hinj : Function.Injective f) : ringKrullDim R ≤ ringKrullDim S := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  refine iSup_le fun l => ?_
  have hker : (⊥ : Ideal S).comap (algebraMap R S) ≤ l.head.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot]
    change RingHom.ker f ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
  obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ hker
  have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp (S := S) l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- An injective integral ring map `f : R → S` gives `dim S = dim R` (Stacks Project,
Lemma 10.112.4, tag 00OK, for `R ⊂ S`). -/
theorem ringKrullDim_eq_of_isIntegral_of_injective (f : R →+* S) (hf : f.IsIntegral)
    (hinj : Function.Injective f) : ringKrullDim S = ringKrullDim R :=
  le_antisymm (ringKrullDim_le_of_isIntegral f hf)
    (ringKrullDim_le_of_isIntegral_of_injective f hf hinj)

end Integral

/-- `dim k[x_i, i ∈ ι] = |ι|` for a field `k` and a finite type `ι` (Stacks Project,
Proposition 10.114.2, tag 00OQ). Proved by Mathlib's `MvPolynomial.ringKrullDim_of_isNoetherianRing`
and `ringKrullDim_eq_zero_of_field`. -/
theorem ringKrullDim_mvPolynomial_field (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = Nat.card ι := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Noether normalization with the dimension (Stacks Project, Lemma 10.115.4, tag 00OY, stated
there for a quotient of a polynomial ring): a nonzero finitely generated algebra `A` over a field
`k` has an injective integral `k`-algebra map `g : k[x_1, …, x_s] → A`
(Mathlib's `exists_integral_inj_algHom_of_fg`), and then `dim A = s`
(`ringKrullDim_eq_of_isIntegral_of_injective`). -/
theorem exists_noether (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] A, Function.Injective g ∧ g.IsIntegral ∧
      ringKrullDim A = s := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  refine ⟨s, g, hinj, hint, ?_⟩
  rw [ringKrullDim_eq_of_isIntegral_of_injective g.toRingHom hint hinj,
    ringKrullDim_mvPolynomial_field, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For a domain `A` over a field `k` and an injective integral `k`-algebra map
`g : k[x_1, …, x_s] → A`, `trdeg_k A = s`. With `dim A = s` (`exists_noether`) this is the
equality `dim A = trdeg_k Frac(A)` of Stacks Project, Lemma 10.116.1 (tag 00P0). The tower
`k → k[x] → A` gives `trdeg_k k[x] + trdeg_{k[x]} A = trdeg_k A` (Mathlib's `lift_trdeg_add_eq`),
the second term is `0` since `A` is integral, hence algebraic, over `k[x]` (`trdeg_eq_zero`), and
`trdeg_k k[x] = s` (`MvPolynomial.trdeg_of_isDomain`). -/
theorem trdeg_eq_of_integral {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (s : ℕ) (g : MvPolynomial (Fin s) k →ₐ[k] A) (hinj : Function.Injective g)
    (hint : g.IsIntegral) : Algebra.trdeg k A = s := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have h := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) A
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), MvPolynomial.trdeg_of_isDomain] at h
  simpa using h.symm

/-- In `WithBot ℕ∞`, an element `x` with `⊥ < x ≤ n` for a natural number `n` satisfies
`¬ x + 1 ≤ x`. -/
theorem not_add_one_le_self (x : WithBot ℕ∞) (n : ℕ) (hx : x ≤ n) (h0 : x ≠ ⊥) :
    ¬ x + 1 ≤ x := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd rfl h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have : (⊤ : ℕ∞) ≤ n := by exact_mod_cast hx
      exact absurd this (not_le.mpr (ENat.natCast_lt_top n))
    | coe m => norm_cast; omega

/-- If `f : R → S`, `f' : R' → S'`, `i : R → R'`, `j : S → S'` satisfy `f' ∘ i = j ∘ f`, then `j`
sends elements integral over `R` along `f` to elements integral over `R'` along `f'`: a monic
equation `p` of `x` gives the monic equation `p.map i` of `j x` (Mathlib's `Polynomial.eval₂_map`,
`Polynomial.hom_eval₂`). -/
theorem isIntegralElem_map_of_comp {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] (f : R →+* S) (f' : R' →+* S') (i : R →+* R') (j : S →+* S')
    (h : f'.comp i = j.comp f) {x : S} (hx : f.IsIntegralElem x) : f'.IsIntegralElem (j x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map i, hp.map i, ?_⟩
  rw [Polynomial.eval₂_map, h, ← Polynomial.hom_eval₂, hpx, map_zero]

/-- The tensor product `f ⊗ g : A ⊗_k B → A' ⊗_k B'` of integral `k`-algebra maps is integral:
`x ⊗ 1` and `1 ⊗ y` are integral (`isIntegralElem_map_of_comp`), hence so are their products
and sums (`RingHom.IsIntegralElem.mul`, `RingHom.IsIntegralElem.add`). -/
theorem isIntegral_tensorProductMap {k A B A' B' : Type*} [Field k] [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra k A] [Algebra k B] [Algebra k A'] [Algebra k B']
    (f : A →ₐ[k] A') (g : B →ₐ[k] B') (hf : f.IsIntegral) (hg : g.IsIntegral) :
    (Algebra.TensorProduct.map f g).IsIntegral := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact RingHom.isIntegralElem_zero _
  | add x y hx hy => exact RingHom.IsIntegralElem.add _ hx hy
  | tmul x y =>
    have h1 := isIntegralElem_map_of_comp f.toRingHom (Algebra.TensorProduct.map f g).toRingHom
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom
      (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] B').toRingHom
      (RingHom.ext fun a => by simp) (hf x)
    have h2 := isIntegralElem_map_of_comp g.toRingHom (Algebra.TensorProduct.map f g).toRingHom
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
      (Algebra.TensorProduct.includeRight : B' →ₐ[k] A' ⊗[k] B').toRingHom
      (RingHom.ext fun a => by simp) (hg y)
    have hxy : x ⊗ₜ[k] y = (x ⊗ₜ[k] (1 : B')) * ((1 : A') ⊗ₜ[k] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hxy]
    exact RingHom.IsIntegralElem.mul _ (by simpa using h1) (by simpa using h2)

/-- `dim (A ⊗_k B) = dim A + dim B` for nonzero finitely generated algebras `A`, `B` over a field
`k`. With Noether normalizations `g_A : k[x_1, …, x_a] → A` and `g_B : k[y_1, …, y_b] → B`
(`exists_noether`), the map `g_A ⊗ g_B` is injective (Mathlib's
`TensorProduct.map_injective_of_flat_flat`, every module over a field being flat) and integral
(`isIntegral_tensorProductMap`), and `k[x] ⊗_k k[y] ≅ k[x, y]`
(`MvPolynomial.tensorEquivSum`) has dimension `a + b`. -/
theorem ringKrullDim_tensorProduct (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Nontrivial A] [Nontrivial B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  obtain ⟨a, gA, hA, hAi, hdA⟩ := exists_noether k A
  obtain ⟨b, gB, hB, hBi, hdB⟩ := exists_noether k B
  have hinj : Function.Injective (Algebra.TensorProduct.map gA gB) :=
    TensorProduct.map_injective_of_flat_flat gA.toLinearMap gB.toLinearMap hA hB
  have hint := isIntegral_tensorProductMap gA gB hAi hBi
  rw [ringKrullDim_eq_of_isIntegral_of_injective _ hint hinj, hdA, hdB,
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.tensorEquivSum k (Fin a) (Fin b) k).toRingEquiv,
    ringKrullDim_mvPolynomial_field]
  simp

end KrullAux

section ExtSumEquiv

variable {σ : Type*} (pos : σ → Bool) (Ip : Ideal (MvPolynomial (PlusC pos) ℂ))
  (Im : Ideal (MvPolynomial (MinusC pos) ℂ))

/-- The map `ℂ[𝕍] → ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` sending `z_m` to `z_m ⊗ 1` for positive `m` and to
`1 ⊗ z_m` for negative `m`. -/
noncomputable def extSumToTensor :
    MvPolynomial σ ℂ →ₐ[ℂ]
      (MvPolynomial (PlusC pos) ℂ ⧸ Ip) ⊗[ℂ] (MvPolynomial (MinusC pos) ℂ ⧸ Im) :=
  aeval fun m => if h : pos m = true then
      Algebra.TensorProduct.includeLeft (S := ℂ) (Ideal.Quotient.mk Ip (X ⟨m, h⟩))
    else Algebra.TensorProduct.includeRight (Ideal.Quotient.mk Im (X ⟨m, by simpa using h⟩))

/-- `extSumToTensor` restricted to `ℂ[𝕍⁺]` is `p ↦ p ⊗ 1`. -/
theorem extSumToTensor_comp_inclPlus :
    (extSumToTensor pos Ip Im).comp (inclPlus pos) =
      (Algebra.TensorProduct.includeLeft (S := ℂ)).comp (Ideal.Quotient.mkₐ ℂ Ip) := by
  refine MvPolynomial.algHom_ext fun m => ?_
  simp [extSumToTensor, inclPlus, m.2]

/-- `extSumToTensor` restricted to `ℂ[𝕍⁻]` is `p ↦ 1 ⊗ p`. -/
theorem extSumToTensor_comp_inclMinus :
    (extSumToTensor pos Ip Im).comp (inclMinus pos) =
      (Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ ℂ Im) := by
  refine MvPolynomial.algHom_ext fun m => ?_
  simp [extSumToTensor, inclMinus, m.2]

/-- `extSum I₊ I₋` lies in the kernel of `extSumToTensor`. -/
theorem extSum_le_ker : extSum pos Ip Im ≤ RingHom.ker (extSumToTensor pos Ip Im) := by
  refine sup_le ?_ ?_ <;> rw [Ideal.map_le_iff_le_comap] <;> intro p hp <;>
    rw [Ideal.mem_comap, RingHom.mem_ker]
  · have := congrArg (fun φ => φ p) (extSumToTensor_comp_inclPlus pos Ip Im)
    simp only [AlgHom.comp_apply] at this
    rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · have := congrArg (fun φ => φ p) (extSumToTensor_comp_inclMinus pos Ip Im)
    simp only [AlgHom.comp_apply] at this
    rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

/-- The map `ℂ[𝕍]/extSum I₊ I₋ → ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` induced by `extSumToTensor`. -/
noncomputable def extSumFwd :
    (MvPolynomial σ ℂ ⧸ extSum pos Ip Im) →ₐ[ℂ]
      (MvPolynomial (PlusC pos) ℂ ⧸ Ip) ⊗[ℂ] (MvPolynomial (MinusC pos) ℂ ⧸ Im) :=
  Ideal.Quotient.liftₐ _ (extSumToTensor pos Ip Im)
    fun _ ha => (RingHom.mem_ker).1 (extSum_le_ker pos Ip Im ha)

theorem extSumFwd_mk (a : MvPolynomial σ ℂ) :
    extSumFwd pos Ip Im (Ideal.Quotient.mk _ a) = extSumToTensor pos Ip Im a :=
  rfl

/-- The map `ℂ[𝕍⁺]/I₊ → ℂ[𝕍]/extSum I₊ I₋` induced by `inclPlus`. -/
noncomputable def extSumPlus :
    (MvPolynomial (PlusC pos) ℂ ⧸ Ip) →ₐ[ℂ] MvPolynomial σ ℂ ⧸ extSum pos Ip Im :=
  Ideal.Quotient.liftₐ Ip ((Ideal.Quotient.mkₐ ℂ (extSum pos Ip Im)).comp (inclPlus pos))
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (le_sup_left (b := Im.map (inclMinus pos)) (Ideal.mem_map_of_mem _ ha))

theorem extSumPlus_mk (a : MvPolynomial (PlusC pos) ℂ) :
    extSumPlus pos Ip Im (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (inclPlus pos a) :=
  rfl

/-- The map `ℂ[𝕍⁻]/I₋ → ℂ[𝕍]/extSum I₊ I₋` induced by `inclMinus`. -/
noncomputable def extSumMinus :
    (MvPolynomial (MinusC pos) ℂ ⧸ Im) →ₐ[ℂ] MvPolynomial σ ℂ ⧸ extSum pos Ip Im :=
  Ideal.Quotient.liftₐ Im ((Ideal.Quotient.mkₐ ℂ (extSum pos Ip Im)).comp (inclMinus pos))
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (le_sup_right (a := Ip.map (inclPlus pos)) (Ideal.mem_map_of_mem _ ha))

theorem extSumMinus_mk (a : MvPolynomial (MinusC pos) ℂ) :
    extSumMinus pos Ip Im (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (inclMinus pos a) :=
  rfl

/-- The map `ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋ → ℂ[𝕍]/extSum I₊ I₋`, `a ⊗ b ↦ a b`. -/
noncomputable def extSumBwd :
    (MvPolynomial (PlusC pos) ℂ ⧸ Ip) ⊗[ℂ] (MvPolynomial (MinusC pos) ℂ ⧸ Im) →ₐ[ℂ]
      MvPolynomial σ ℂ ⧸ extSum pos Ip Im :=
  Algebra.TensorProduct.lift (extSumPlus pos Ip Im) (extSumMinus pos Ip Im)
    fun _ _ => Commute.all _ _

theorem extSumBwd_tmul (a : MvPolynomial (PlusC pos) ℂ ⧸ Ip)
    (b : MvPolynomial (MinusC pos) ℂ ⧸ Im) :
    extSumBwd pos Ip Im (a ⊗ₜ b) = extSumPlus pos Ip Im a * extSumMinus pos Ip Im b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `ℂ[𝕍]/extSum I₊ I₋ ≅ ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` as `ℂ`-algebras, with inverse maps `extSumFwd`
and `extSumBwd`. Both composites are the identity on the generators `z_m`. -/
noncomputable def extSumEquiv :
    (MvPolynomial σ ℂ ⧸ extSum pos Ip Im) ≃ₐ[ℂ]
      (MvPolynomial (PlusC pos) ℂ ⧸ Ip) ⊗[ℂ] (MvPolynomial (MinusC pos) ℂ ⧸ Im) :=
  AlgEquiv.ofAlgHom (extSumFwd pos Ip Im) (extSumBwd pos Ip Im)
    (by
      refine Algebra.TensorProduct.ext ?_ ?_
      · refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun m => ?_)
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Algebra.TensorProduct.includeLeft_apply, extSumBwd_tmul, map_one, mul_one,
          extSumPlus_mk, extSumFwd_mk, AlgHom.id_apply]
        simp [extSumToTensor, inclPlus, m.2]
      · refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun m => ?_)
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeRight_apply, extSumBwd_tmul, map_one, one_mul,
          extSumMinus_mk, extSumFwd_mk, AlgHom.id_apply]
        simp [extSumToTensor, inclMinus, m.2])
    (by
      refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun m => ?_)
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, extSumFwd_mk, AlgHom.id_apply]
      by_cases h : pos m = true
      · simp only [extSumToTensor, aeval_X, h, dif_pos, Algebra.TensorProduct.includeLeft_apply,
          extSumBwd_tmul, map_one, mul_one, extSumPlus_mk, inclPlus, rename_X]
      · rw [extSumToTensor, aeval_X, dif_neg h]
        simp only [Algebra.TensorProduct.includeRight_apply, extSumBwd_tmul, map_one, one_mul,
          extSumMinus_mk, inclMinus, rename_X])

end ExtSumEquiv

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- **`dim ℂ[σ]/I ≤ |σ|`.** `dim ℂ[σ]/I ≤ dim ℂ[σ] = |σ|`, by Mathlib's
`ringKrullDim_quotient_le` and `ringKrullDim_mvPolynomial_field`. -/
theorem krullDim_le_card (I : Ideal (MvPolynomial σ ℂ)) :
    krullDim I ≤ (Fintype.card σ : WithBot ℕ∞) := by
  unfold krullDim
  refine (ringKrullDim_quotient_le I).trans ?_
  rw [KrullAux.ringKrullDim_mvPolynomial_field, Nat.card_eq_fintype_card]

/-- **If `ℂ[y_1, …, y_d]` embeds into `ℂ[σ]/P`, `P` prime, then `dim ℂ[σ]/P ≥ d`.** With a
Noether normalization `g : ℂ[x_1, …, x_s] → ℂ[σ]/P`, `dim ℂ[σ]/P = s = trdeg_ℂ ℂ[σ]/P`
(`KrullAux.exists_noether`, `KrullAux.trdeg_eq_of_integral`, Stacks Project, Lemma 10.116.1, tag
00P0). The injective map `φ` gives `d = trdeg_ℂ ℂ[y_1, …, y_d] ≤ trdeg_ℂ ℂ[σ]/P` (Mathlib's
`lift_trdeg_le_of_injective`, `MvPolynomial.trdeg_of_isDomain`). -/
theorem le_krullDim_of_injective (P : Ideal (MvPolynomial σ ℂ)) (hP : P.IsPrime) (d : ℕ)
    (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P) (hφ : Function.Injective φ) :
    (d : WithBot ℕ∞) ≤ krullDim P := by
  obtain ⟨s, g, hinj, hint, hdim⟩ := KrullAux.exists_noether ℂ (MvPolynomial σ ℂ ⧸ P)
  have htr := KrullAux.trdeg_eq_of_integral s g hinj hint
  have hle := lift_trdeg_le_of_injective φ hφ
  rw [MvPolynomial.trdeg_of_isDomain, htr] at hle
  simp at hle
  unfold krullDim
  rw [hdim]
  exact_mod_cast hle

/-- **For `g ≠ 0` and `φ : ℂ[σ] → ℂ[y_1, …, y_d][g⁻¹]`, `dim ℂ[σ]/ker φ ≤ d`.** `ℂ[y][g⁻¹]` is a
domain
(`IsLocalization.isDomain_localization`), so `ker φ` is prime. With a Noether normalization of
`ℂ[σ]/ker φ`, `dim ℂ[σ]/ker φ = trdeg_ℂ ℂ[σ]/ker φ` (`KrullAux.exists_noether`,
`KrullAux.trdeg_eq_of_integral`), which is at most `trdeg_ℂ ℂ[y][g⁻¹]` along the injective map
`Ideal.kerLiftAlg φ` (`lift_trdeg_le_of_injective`). Finally
`trdeg_ℂ ℂ[y][g⁻¹] = trdeg_ℂ ℂ[y] = d` by the tower formula `trdeg_add_eq`, since
`ℂ[y][g⁻¹]` is algebraic over `ℂ[y]` (`IsLocalization.isAlgebraic`). -/
theorem krullDim_ker_le (d : ℕ) (g : MvPolynomial (Fin d) ℂ) (hg : g ≠ 0)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] Localization.Away g) :
    krullDim (RingHom.ker φ) ≤ (d : WithBot ℕ∞) := by
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hM
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨s, g', hinj, hint, hdim⟩ :=
    KrullAux.exists_noether ℂ (MvPolynomial σ ℂ ⧸ RingHom.ker φ)
  have htr := KrullAux.trdeg_eq_of_integral s g' hinj hint
  have h1 := lift_trdeg_le_of_injective (Ideal.kerLiftAlg φ) (Ideal.kerLiftAlg_injective φ)
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (Localization.Away g) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hM)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin d) ℂ) (Localization.Away g) :=
    IsLocalization.isAlgebraic (R := MvPolynomial (Fin d) ℂ) (S := Localization.Away g)
      (Submonoid.powers g)
  have h2 := trdeg_add_eq ℂ (MvPolynomial (Fin d) ℂ) (A := Localization.Away g)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin d) ℂ) (A := Localization.Away g),
    MvPolynomial.trdeg_of_isDomain] at h2
  rw [htr, ← h2] at h1
  simp at h1
  unfold krullDim
  rw [hdim]
  exact_mod_cast h1

-- The hypothesis `hP` is not needed by the proof. It is kept so that the callers of the statement
-- stay unchanged.
set_option linter.unusedVariables false in
/-- **Primes `Q ⊆ P` of `ℂ[σ]` with `dim ℂ[σ]/P = dim ℂ[σ]/Q` are equal.** If `Q < P`, pick
`x ∈ P \ Q`. Its image in the domain
`ℂ[σ]/Q` is a nonzero divisor killed by `ℂ[σ]/Q → ℂ[σ]/P`, so
`dim ℂ[σ]/P + 1 ≤ dim ℂ[σ]/Q` (Mathlib's `ringKrullDim_succ_le_of_surjective`). Since
`dim ℂ[σ]/Q` is a natural number (`krullDim_le_card`, and `ℂ[σ]/Q ≠ 0`), this contradicts
`dim ℂ[σ]/P = dim ℂ[σ]/Q`. The primality of `P` is not used. -/
theorem eq_of_le_of_krullDim_eq (P Q : Ideal (MvPolynomial σ ℂ)) (hP : P.IsPrime)
    (hQ : Q.IsPrime) (hle : Q ≤ P) (h : krullDim P = krullDim Q) : P = Q := by
  by_contra hne
  obtain ⟨x, hxP, hxQ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
  have hr : Ideal.Quotient.mk Q x ∈ nonZeroDivisors (MvPolynomial σ ℂ ⧸ Q) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) hr
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hxP)
  have h2 := krullDim_le_card Q
  have : Nontrivial (MvPolynomial σ ℂ ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  have h0 : ringKrullDim (MvPolynomial σ ℂ ⧸ Q) ≠ ⊥ :=
    (WithBot.bot_lt_iff_ne_bot.mp ((WithBot.bot_lt_coe 0).trans_le
      ringKrullDim_nonneg_of_nontrivial))
  unfold krullDim at h h2
  rw [h] at h1
  exact KrullAux.not_add_one_le_self _ _ h2 h0 h1

/-- **For proper ideals `I₊`, `I₋`, `dim ℂ[σ]/extSum I₊ I₋ = dim ℂ[𝕍⁺]/I₊ + dim ℂ[𝕍⁻]/I₋`.**
`ℂ[σ]/extSum I₊ I₋ ≅ ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` (`extSumEquiv`), and the dimension of a tensor product
of nonzero finitely generated `ℂ`-algebras is the sum of the dimensions
(`KrullAux.ringKrullDim_tensorProduct`). -/
theorem krullDim_extSum (pos : σ → Bool) (Ip : Ideal (MvPolynomial (PlusC pos) ℂ))
    (Im : Ideal (MvPolynomial (MinusC pos) ℂ)) (hp : Ip ≠ ⊤) (hm : Im ≠ ⊤) :
    krullDim (extSum pos Ip Im) = krullDim Ip + krullDim Im := by
  have : Nontrivial (MvPolynomial (PlusC pos) ℂ ⧸ Ip) := Ideal.Quotient.nontrivial_iff.mpr hp
  have : Nontrivial (MvPolynomial (MinusC pos) ℂ ⧸ Im) := Ideal.Quotient.nontrivial_iff.mpr hm
  unfold krullDim
  rw [ringKrullDim_eq_of_ringEquiv (R := MvPolynomial σ ℂ ⧸ extSum pos Ip Im)
    (S := (MvPolynomial (PlusC pos) ℂ ⧸ Ip) ⊗[ℂ] (MvPolynomial (MinusC pos) ℂ ⧸ Im))
    (extSumEquiv pos Ip Im).toRingEquiv, KrullAux.ringKrullDim_tensorProduct]

end Geo
