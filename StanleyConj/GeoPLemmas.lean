import StanleyConj.GeoVarieties
import StanleyConj.GeoExternal
import StanleyConj.GeoKrullProofs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Lemmas on `𝒫`, the weights and the chamber

Proves the properties of the variety `𝒫` of `GeoVarieties.lean` and of the weights of `𝕍'` that
the walls and the degeneration need:

* positivity of the gradings of `𝕍` and `𝕍'` (the homomorphism `χ₊` with `χ₊(row_i) = 1`,
  `χ₊(col_j) = 0`, `χ₊(β) = 3`);
* a homomorphism `χ` that is positive on the weights of the positive coordinates and negative on
  those of the negative coordinates (a chamber for the splitting `isPlus`);
* `Pideal n` is prime and homogeneous, of dimension at least `n²`, and its zero set lies in
  `𝒫̃ = {(A, B, B_p) : (A, B) ∈ 𝒩, B_p A = adj(B)}`.

The auxiliary definitions and lemmas are in the namespace `Geo.PLem`.

**Sources.** `geo_section_draft.tex` (version of 5 December 2026): Definitions `geo:def:N` and
`geo:def:P` (positivity), Lemma `geo:lem:chamber` (the chamber), and Lemma `geo:lem:P` in the form
needed here. They are ours and unpublished.
-/

open MvPolynomial

-- `AddMonoidAlgebra R M` now has the instance `[Semiring R]` in its type, so finding
-- `CommSemiring (AddMonoidAlgebra (LaurentPolynomial (BdetRing n)) (Wt n))` needs two levels of
-- nested instance problems, and three when it arises while unifying.
set_option maxSynthPendingDepth 3

namespace Geo

noncomputable section

variable {n : ℕ}

namespace PLem

/-- The homomorphism `Wt n → ℤ` with the values `f` on the basis `row_i`, `col_j`, `β`. -/
def chiOf (f : GBasis n → ℤ) : Wt n →+ ℤ :=
  (Finsupp.linearCombination ℤ f).toAddMonoidHom

/-- The homomorphism with values `f` takes the value `f(row_i) + f(col_j)` on `t_ij`. -/
theorem chiOf_tt (f : GBasis n → ℤ) (i j : Fin n) :
    chiOf f (tt i j) = f (.row i) + f (.col j) := by
  simp [chiOf, tt, row, col]

/-- The homomorphism with values `f` takes the value `f(β)` on `β`. -/
theorem chiOf_bet (f : GBasis n → ℤ) : chiOf f bet = f .beta := by
  simp [chiOf, bet]

/-- The homomorphism with values `f` takes the value `∑_i (f(row_i) + f(col_i)) - (n - 1) f(β)` on
the lower hook `hookLp n` of the pivot. -/
theorem chiOf_hookLp (f : GBasis n → ℤ) :
    chiOf f (hookLp n) = ∑ i, (f (.row i) + f (.col i)) - ((n : ℤ) - 1) * f .beta := by
  simp only [hookLp, map_sub, map_sum, map_zsmul, chiOf_tt, chiOf_bet, smul_eq_mul]

/-- The values of `χ₊`: `row_i ↦ 1`, `col_j ↦ 0`, `β ↦ 3`. -/
def chiPlusVal : GBasis n → ℤ
  | .row _ => 1
  | .col _ => 0
  | .beta => 3

end PLem

open PLem

/-- The grading of `𝕍'` is positive for `n ≥ 2`. -/
theorem wP_positive (hn : 2 ≤ n) : IsPositiveGrading (wP (n := n)) := by
  refine ⟨chiOf chiPlusVal, fun m => ?_⟩
  cases m with
  | A i j => simp [wP, chiOf_tt, chiPlusVal]
  | B j i => simp [wP, chiOf_tt, chiOf_bet, chiPlusVal]
  | Bp =>
    simp only [wP, map_neg, chiOf_hookLp, chiPlusVal, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    linarith

/-- The grading of `𝕍` is positive. -/
theorem wN_positive : IsPositiveGrading (wN (n := n)) := by
  refine ⟨chiOf chiPlusVal, fun m => ?_⟩
  cases m with
  | A i j => simp [wN, NCoord.toCoord, wP, chiOf_tt, chiPlusVal]
  | B j i => simp [wN, NCoord.toCoord, wP, chiOf_tt, chiOf_bet, chiPlusVal]

namespace PLem

/-- The values of the chamber `χ`: `row_i ↦ 3i`, `col_j ↦ 2 - 3j`, `β ↦ 1`, so that
`χ(t_ij) = 3(i - j) + 2`. In particular `χ(t_vv) = 2` and `χ(-t_{v-1,v}) = 1` for every `v`. -/
def chiChamberVal : GBasis n → ℤ
  | .row i => 3 * (i : ℤ)
  | .col j => 2 - 3 * (j : ℤ)
  | .beta => 1

theorem isChamber_wP : IsChamber (wP (n := n)) isPlus (chiOf chiChamberVal) := by
  intro m
  cases m with
  | A i j =>
    simp only [isPlus, wP, chiOf_tt, chiChamberVal, decide_eq_true_eq, decide_eq_false_iff_not,
      not_le, Fin.le_def, Fin.lt_def]
    constructor <;> intro h <;> omega
  | B j i =>
    simp only [isPlus, wP, map_sub, chiOf_tt, chiOf_bet, chiChamberVal, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, Fin.le_def, Fin.lt_def]
    constructor <;> intro h <;> omega
  | Bp =>
    simp only [isPlus, wP, map_neg, chiOf_hookLp, chiChamberVal, Bool.false_eq_true,
      false_implies, true_and, forall_const]
    have : ∑ i : Fin n, (3 * (i : ℤ) + (2 - 3 * (i : ℤ))) = 2 * n := by
      simp [Finset.sum_const, mul_comm]
    rw [this]
    have : (0 : ℤ) ≤ n := by positivity
    linarith

end PLem

/-- Lemma `geo:lem:chamber` for `𝕍'`: some `χ` is positive on the weights of the positive
coordinates and negative on those of the negative coordinates. -/
theorem chamberP (hn : 2 ≤ n) : ∃ χ : Wt n →+ ℤ, IsChamber (wP (n := n)) isPlus χ := by
  have _h := hn
  exact ⟨_, isChamber_wP⟩

/-- Lemma `geo:lem:chamber` for `𝕍`: for `n ≥ 2` some `χ` is positive on the weights of the
positive coordinates of `𝕍` and negative on those of the negative coordinates. -/
theorem chamberN (hn : 2 ≤ n) :
    ∃ χ : Wt n →+ ℤ, IsChamber (wN (n := n)) (fun m => isPlus m.toCoord) χ := by
  have _h := hn
  exact ⟨_, fun m => isChamber_wP m.toCoord⟩

namespace PLem

/-- For `n ≥ 1`, the determinant of the generic `n × n` matrix `B` is a prime element of
`ℂ[B]`. -/
theorem det_Bgen_prime (hn : 1 ≤ n) : Prime (Bgen n).det :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_det n hn)

/-- For `n ≥ 1`, the principal ideal `(det B)` of `ℂ[B]` is prime. -/
theorem detIdeal_isPrime (hn : 1 ≤ n) : (Ideal.span {(Bgen n).det}).IsPrime :=
  (Ideal.span_singleton_prime (det_Bgen_prime hn).ne_zero).mpr (det_Bgen_prime hn)

theorem BdetRing_isDomain (hn : 1 ≤ n) : IsDomain (BdetRing n) := by
  haveI := detIdeal_isPrime hn
  exact Ideal.Quotient.isDomain _

theorem Laurent_isDomain (hn : 1 ≤ n) : IsDomain (LaurentPolynomial (BdetRing n)) := by
  haveI := BdetRing_isDomain hn
  have : NoZeroDivisors (LaurentPolynomial (BdetRing n)) := inferInstance
  exact NoZeroDivisors.to_isDomain _

end PLem

/-- For `n ≥ 1`, `Pideal n` is prime: it is the kernel of a map to a domain, since `det B` is
irreducible (`irreducible_det`). -/
theorem Pideal_isPrime (hn : 1 ≤ n) : (Pideal n).IsPrime := by
  haveI := Laurent_isDomain hn
  exact RingHom.ker_isPrime _

namespace PLem

/-- A polynomial on `𝕍'` lies in `Pideal n` if and only if `Pmap n` sends it to `0`. -/
theorem mem_Pideal (p : MvPolynomial (Coord n) ℂ) : p ∈ Pideal n ↔ Pmap n p = 0 :=
  RingHom.mem_ker

/-- `ℂ[B] → (ℂ[B]/(det B))[B_p, B_p⁻¹]`. -/
def iotaB (n : ℕ) : BRing n →+* LaurentPolynomial (BdetRing n) :=
  LaurentPolynomial.C.comp (Ideal.Quotient.mk _)

/-- The map `iotaB n : ℂ[B] → (ℂ[B]/(det B))[B_p, B_p⁻¹]` sends `det B` to `0`. -/
theorem iotaB_det : iotaB n (Bgen n).det = 0 := by
  simp [iotaB, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_self]

/-- The matrix `A` over `ℂ[𝕍']`. -/
def polA (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ) := fun i j => X (.A i j)

/-- The matrix `B` over `ℂ[𝕍']`. -/
def polB (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ) := fun j i => X (.B j i)

/-- `Pmap n` sends the coordinate `A_ij` to `adj(B)_ij · B_p⁻¹`, with `B_p` the Laurent variable
`T`. -/
theorem Pmap_polA_apply (i j : Fin n) :
    Pmap n (polA n i j) = iotaB n ((Bgen n).adjugate i j) * LaurentPolynomial.T (-1) := by
  simp [polA, Pmap, iotaB]

/-- A ring map out of `R[T, T⁻¹]` from a ring map out of `R` and the images of the `T^k`. -/
def laurentLift {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : Multiplicative ℤ →* S) : LaurentPolynomial R →+* S :=
  AddMonoidAlgebra.liftNCRingHom f g (fun _ _ => Commute.all _ _)

/-- The ring map `laurentLift f g` sends a constant `r ∈ R` of `R[T, T⁻¹]` to `f r`. -/
theorem laurentLift_C {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : Multiplicative ℤ →* S) (r : R) : laurentLift f g (LaurentPolynomial.C r) = f r := by
  show AddMonoidAlgebra.liftNC (f : R →+ S) g (AddMonoidAlgebra.single 0 r) = f r
  rw [AddMonoidAlgebra.liftNC_single, ofAdd_zero, _root_.map_one, mul_one]
  rfl

/-- The ring map `laurentLift f g` sends the Laurent monomial `T^k` to `g(k)`. -/
theorem laurentLift_T {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (g : Multiplicative ℤ →* S) (k : ℤ) :
    laurentLift f g (LaurentPolynomial.T k) = g (Multiplicative.ofAdd k) := by
  show AddMonoidAlgebra.liftNC (f : R →+ S) g (AddMonoidAlgebra.single k 1) =
    g (Multiplicative.ofAdd k)
  rw [AddMonoidAlgebra.liftNC_single, AddMonoidHom.coe_coe, _root_.map_one, one_mul]

section Coaction

variable {σ G S : Type*} [CommRing S] [Algebra ℂ S]

/-- The coaction `z_m ↦ φ(z_m) e^{w m}` of the torus with character group `G →₀ ℤ`: it sends
`f` to `∑_γ φ(f_γ) e^γ` (`coact_apply`). -/
def coact (φ : MvPolynomial σ ℂ →ₐ[ℂ] S) (w : σ → G →₀ ℤ) :
    MvPolynomial σ ℂ →+* AddMonoidAlgebra S (G →₀ ℤ) :=
  eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp (algebraMap ℂ S))
    (fun m => AddMonoidAlgebra.single (w m) (φ (X m)))

theorem coact_monomial (φ : MvPolynomial σ ℂ →ₐ[ℂ] S) (w : σ → G →₀ ℤ) (d : σ →₀ ℕ) (c : ℂ) :
    coact φ w (monomial d c) =
      AddMonoidAlgebra.single (Finsupp.weight w d) (φ (monomial d c)) := by
  rw [monomial_eq, _root_.map_mul, _root_.map_mul, coact, eval₂Hom_C, MvPolynomial.algHom_C,
    Finsupp.prod, map_prod, map_prod]
  simp only [_root_.map_pow, eval₂Hom_X', AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.prod_single, RingHom.comp_apply, AddMonoidAlgebra.singleZeroRingHom_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, Finsupp.weight_apply, Finsupp.sum]
  show AddMonoidAlgebra.single 0 _ * _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]

/-- The coefficient of `e^γ` in the coaction `coact φ w f` is `φ` of the degree-`γ` homogeneous
component of `f`. -/
theorem coact_apply [DecidableEq G] (φ : MvPolynomial σ ℂ →ₐ[ℂ] S) (w : σ → G →₀ ℤ)
    (f : MvPolynomial σ ℂ) (γ : G →₀ ℤ) :
    (coact φ w f).coeff γ = φ (weightedHomogeneousComponent w γ f) := by
  conv_lhs => rw [f.as_sum]
  rw [weightedHomogeneousComponent_apply, map_sum, map_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coact_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

end Coaction

/-- The weight of `adj(B)_ij` plus `hookLp` is `t_ij`. -/
theorem expo_identity (i j : Fin n) :
    ∑ i' ∈ Finset.univ.erase i, -row i' + ∑ j' ∈ Finset.univ.erase j, (bet - col j') +
      hookLp n = tt i j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [hookLp, tt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_smul, one_smul, ← natCast_zsmul]
  abel

/-- The inclusion `k → k[G]` of an additive monoid algebra sends `x` to `x e^0`. -/
theorem singleZeroRingHom_eq {k G : Type*} [Semiring k] [AddMonoid G] (x : k) :
    (AddMonoidAlgebra.singleZeroRingHom : k →+* AddMonoidAlgebra k G) x =
      AddMonoidAlgebra.single 0 x := rfl

/-- `ℂ[B] → L[Γ]`, `B_ji ↦ B_ji e^{β - t_ij}`, with `L = (ℂ[B]/(det B))[B_p, B_p⁻¹]`. -/
def psi0 (n : ℕ) : BRing n →+* AddMonoidAlgebra (LaurentPolynomial (BdetRing n)) (Wt n) :=
  eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp
      (algebraMap ℂ (LaurentPolynomial (BdetRing n))))
    (fun p => AddMonoidAlgebra.single (bet - tt p.2 p.1) (iotaB n (X p)))

theorem psi0_mapMatrix : (psi0 n).mapMatrix (Bgen n) =
    Matrix.diagonal (fun j => AddMonoidAlgebra.single (bet - col j) 1) *
      (AddMonoidAlgebra.singleZeroRingHom.comp (iotaB n)).mapMatrix (Bgen n) *
      Matrix.diagonal (fun i => AddMonoidAlgebra.single (-row i) 1) := by
  refine Matrix.ext fun j i => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Bgen, psi0, eval₂Hom_X',
    Matrix.diagonal_mul, Matrix.mul_diagonal, RingHom.comp_apply, singleZeroRingHom_eq]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
    tt]
  congr 1
  abel

theorem psi0_det : psi0 n (Bgen n).det = 0 := by
  have hN : (((AddMonoidAlgebra.singleZeroRingHom (M := Wt n)).comp (iotaB n)).mapMatrix
      (Bgen n)).det = 0 := by
    rw [← RingHom.map_det, RingHom.comp_apply, iotaB_det]
    exact map_zero _
  rw [RingHom.map_det, psi0_mapMatrix, Matrix.det_mul, Matrix.det_mul, hN, mul_zero, zero_mul]

theorem psi0_adjugate (i j : Fin n) :
    psi0 n ((Bgen n).adjugate i j) = AddMonoidAlgebra.single
      (∑ i' ∈ Finset.univ.erase i, -row i' + ∑ j' ∈ Finset.univ.erase j, (bet - col j'))
      (iotaB n ((Bgen n).adjugate i j)) := by
  rw [show psi0 n ((Bgen n).adjugate i j) =
      Matrix.of.symm ((psi0 n).mapMatrix (Bgen n).adjugate) i j from rfl,
    RingHom.map_adjugate, psi0_mapMatrix, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal, Matrix.adjugate_diagonal,
    ← RingHom.map_adjugate]
  simp only [Matrix.of_symm_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one, RingHom.mapMatrix_apply, Matrix.map_apply,
    RingHom.comp_apply, singleZeroRingHom_eq]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
    zero_add]

/-- `ℂ[B]/(det B) → L[Γ]`. -/
def psiR (n : ℕ) : BdetRing n →+* AddMonoidAlgebra (LaurentPolynomial (BdetRing n)) (Wt n) :=
  Ideal.Quotient.lift _ (psi0 n) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [_root_.map_mul, psi0_det, mul_zero])

/-- `T^k ↦ T^k e^{-k hookLp}`. -/
def psiT (n : ℕ) :
    Multiplicative ℤ →* AddMonoidAlgebra (LaurentPolynomial (BdetRing n)) (Wt n) where
  toFun k := AddMonoidAlgebra.single (-(Multiplicative.toAdd k • hookLp n))
    (LaurentPolynomial.T (Multiplicative.toAdd k))
  map_one' := by
    rw [toAdd_one, zero_smul, neg_zero, LaurentPolynomial.T_zero]
    rfl
  map_mul' a b := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, add_smul, neg_add, LaurentPolynomial.T_add]

/-- The coaction on `L`: `x ↦ ∑_γ x_γ e^γ` for the grading with `deg B_ji = β - t_ij` and
`deg B_p = -hookLp`. -/
def psiL (n : ℕ) :
    LaurentPolynomial (BdetRing n) →+* AddMonoidAlgebra (LaurentPolynomial (BdetRing n)) (Wt n) :=
  laurentLift (psiR n) (psiT n)

theorem psiL_iotaB (x : BRing n) : psiL n (iotaB n x) = psi0 n x := by
  rw [psiL, iotaB, RingHom.comp_apply, laurentLift_C, psiR, Ideal.Quotient.lift_mk]

theorem psiL_T (k : ℤ) :
    psiL n (LaurentPolynomial.T k) =
      AddMonoidAlgebra.single (-(k • hookLp n)) (LaurentPolynomial.T k) := by
  rw [psiL, laurentLift_T]
  rfl

/-- `Pmap n` intertwines the coactions: `Pmap` respects the gradings. -/
theorem psiL_comp : (psiL n).comp (Pmap n).toRingHom = coact (Pmap n) (wP (n := n)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
      LaurentPolynomial.algebraMap_apply, psiL, laurentLift_C, psiR,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk, MvPolynomial.algebraMap_eq, psi0,
      eval₂Hom_C, coact, eval₂Hom_C]
  · intro m
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coact, eval₂Hom_X']
    cases m with
    | A i j =>
      have hA : Pmap n (X (.A i j)) =
          iotaB n ((Bgen n).adjugate i j) * LaurentPolynomial.T (-1) :=
        Pmap_polA_apply i j
      rw [hA, _root_.map_mul, psiL_iotaB, psiL_T, psi0_adjugate,
        AddMonoidAlgebra.single_mul_single, neg_smul, one_smul, neg_neg, expo_identity]
      rfl
    | B j i =>
      have hB : Pmap n (X (.B j i)) = iotaB n (X (j, i)) := by simp [Pmap, iotaB]
      rw [hB, psiL_iotaB, psi0, eval₂Hom_X']
      rfl
    | Bp =>
      have hP : Pmap n (X .Bp) = LaurentPolynomial.T 1 := by simp [Pmap]
      rw [hP, psiL_T, one_smul]
      rfl

end PLem

/-- `Pideal n` is homogeneous: `Pmap n` respects the gradings, with `adj(B)_ij` of weight
`t_ij - hookLp`. -/
theorem Pideal_homogeneous : IsHomogeneousIdeal (wP (n := n)) (Pideal n) := by
  intro f hf γ
  rw [mem_Pideal] at hf ⊢
  rw [← coact_apply, ← psiL_comp, RingHom.comp_apply]
  simp [hf]

namespace PLem

/-- `k ↦ T^k`. -/
def Tmon (R : Type*) [CommSemiring R] : Multiplicative ℤ →* LaurentPolynomial R where
  toFun k := LaurentPolynomial.T (Multiplicative.toAdd k)
  map_one' := LaurentPolynomial.T_zero
  map_mul' _ _ := LaurentPolynomial.T_add _ _

/-- The entries of `B` other than `B_00`. -/
abbrev Bidx (m : ℕ) := {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)}

/-- The fraction field of `ℂ[B_ji : (j, i) ≠ (0, 0)]`. -/
def Kfrac (m : ℕ) := FractionRing (MvPolynomial (Bidx m) ℂ)

instance (m : ℕ) : Field (Kfrac m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Bidx m) ℂ) (Kfrac m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Bidx m) ℂ) (Kfrac m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

/-- The generic matrix with the entry `(0, 0)` replaced by `0`. -/
def Yzero (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Bidx m) ℂ) :=
  fun j i => if h : (j, i) = (0, 0) then 0 else X ⟨(j, i), h⟩

/-- The cofactor of `(0, 0)` is not zero: at `B = 1` it is `1`. -/
theorem Yzero_adjugate_ne_zero (m : ℕ) : (Yzero m).adjugate 0 0 ≠ 0 := by
  intro h
  let v : Bidx m → ℂ := fun p => if p.1.1 = p.1.2 then 1 else 0
  have h1 : eval v ((Yzero m).adjugate 0 0) = 1 := by
    rw [show eval v ((Yzero m).adjugate 0 0) = ((eval v).mapMatrix (Yzero m).adjugate) 0 0
      from rfl, RingHom.map_adjugate, Matrix.adjugate_apply]
    have hI : Matrix.updateRow ((eval v).mapMatrix (Yzero m)) 0 (Pi.single 0 1) = 1 := by
      ext j i
      by_cases hj : j = 0
      · subst hj
        simp [Matrix.updateRow_self, Pi.single_apply, Matrix.one_apply, eq_comm]
      · have hji : (j, i) ≠ (0, 0) := fun h => hj (congrArg Prod.fst h)
        simp only [Matrix.updateRow_ne hj, RingHom.mapMatrix_apply, Matrix.map_apply, Yzero,
          dif_neg hji, eval_X, Matrix.one_apply, v]
    rw [hI, Matrix.det_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The value of `B_00` for which the determinant vanishes. -/
def tPar (m : ℕ) : Kfrac m :=
  -(algebraMap _ (Kfrac m) (Yzero m).det) / algebraMap _ (Kfrac m) ((Yzero m).adjugate 0 0)

/-- `ℂ[B] → K`, `B_00 ↦ tPar`, `B_ji ↦ B_ji` otherwise. -/
def theta0 (m : ℕ) : BRing (m + 1) →+* Kfrac m :=
  eval₂Hom ((algebraMap (MvPolynomial (Bidx m) ℂ) (Kfrac m)).comp C)
    (fun p => if h : p = (0, 0) then tPar m
      else algebraMap (MvPolynomial (Bidx m) ℂ) (Kfrac m) (X ⟨p, h⟩))

theorem theta0_det (m : ℕ) : theta0 m (Bgen (m + 1)).det = 0 := by
  rw [RingHom.map_det]
  set Y' := (algebraMap _ (Kfrac m)).mapMatrix (Yzero m) with hY'
  have hM : (theta0 m).mapMatrix (Bgen (m + 1)) = Matrix.updateRow Y' 0
      (Y' 0 + tPar m • (Pi.single (0 : Fin (m + 1)) (1 : Kfrac m) : Fin (m + 1) → Kfrac m)) := by
    ext j i
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi; simp [hY', theta0, Bgen, Yzero]
      · have h0 : ((0 : Fin (m + 1)), i) ≠ (0, 0) := fun h => hi (congrArg Prod.snd h)
        simp [hY', theta0, Bgen, Yzero, hi, h0, Pi.single_apply]
    · have hji : (j, i) ≠ (0, 0) := fun h => hj (congrArg Prod.fst h)
      simp [hY', theta0, Bgen, Yzero, hj, hji, Matrix.updateRow_ne hj]
  have hne : algebraMap _ (Kfrac m) ((Yzero m).adjugate 0 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Yzero_adjugate_ne_zero m)
  rw [hM, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    ← Matrix.adjugate_apply, hY', ← RingHom.map_det, ← RingHom.map_adjugate]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [tPar, div_mul_cancel₀ _ hne]
  ring

/-- `ℂ[B]/(det B) → K`. -/
def thetaR (m : ℕ) : BdetRing (m + 1) →+* Kfrac m :=
  Ideal.Quotient.lift _ (theta0 m) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [_root_.map_mul, theta0_det, mul_zero])

/-- `(ℂ[B]/(det B))[T, T⁻¹] → K[T, T⁻¹]`. -/
def thetaL (m : ℕ) : LaurentPolynomial (BdetRing (m + 1)) →+* LaurentPolynomial (Kfrac m) :=
  laurentLift (LaurentPolynomial.C.comp (thetaR m)) (Tmon (Kfrac m))

/-- `B_p` and the entries `B_ji`, `(j, i) ≠ (0, 0)`. -/
def gIndep (m : ℕ) : Option (Bidx m) → MvPolynomial (Coord (m + 1)) ℂ
  | none => X .Bp
  | some p => X (.B p.1.1 p.1.2)

/-- On the subalgebra generated by `B_p` and the `B_ji`, `(j, i) ≠ (0, 0)`, the composite of
`Pmap` and `thetaL` is the inclusion `ℂ[B_ji][B_p] ⊆ K[B_p, B_p⁻¹]`. -/
theorem thetaL_comp (m : ℕ) :
    (thetaL m).comp ((Pmap (m + 1)).toRingHom.comp (aeval (gIndep m)).toRingHom) =
      Polynomial.toLaurent.comp ((Polynomial.mapRingHom (algebraMap _ (Kfrac m))).comp
        (optionEquivLeft ℂ (Bidx m)).toRingEquiv.toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [thetaL, laurentLift_C, LaurentPolynomial.algebraMap_apply, optionEquivLeft_C, thetaR,
      theta0, Polynomial.toLaurent_C]
    congr 1
    rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, Ideal.Quotient.lift_mk,
      eval₂Hom_C, RingHom.comp_apply]
  · intro p
    cases p with
    | none =>
      simp [gIndep, thetaL, Pmap, laurentLift_T, Tmon, optionEquivLeft_X_none,
        Polynomial.toLaurent_X]
    | some p =>
      have hp : (p : Fin (m + 1) × Fin (m + 1)) ≠ 0 := p.2
      simp [hp, gIndep, thetaL, Pmap, laurentLift_C, optionEquivLeft_X_some, thetaR, theta0, p.2,
        Polynomial.toLaurent_C]

end PLem

/-- `dim 𝒫 ≥ n²`: the `n² - 1` entries `B_ji`, `(j, i) ≠ (0, 0)`, and `B_p` are algebraically
independent modulo `Pideal n` (use `le_krullDim_of_injective`). -/
theorem le_krullDim_Pideal (hn : 1 ≤ n) :
    ((n ^ 2 : ℕ) : WithBot ℕ∞) ≤ krullDim (Pideal n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard : Fintype.card (Option (Bidx m)) = (m + 1) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_prod, Fintype.card_fin]
    have : 1 ≤ (m + 1) * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [sq]; omega
  let e : Fin ((m + 1) ^ 2) ≃ Option (Bidx m) := (Fintype.equivFinOfCardEq hcard).symm
  let φ : MvPolynomial (Fin ((m + 1) ^ 2)) ℂ →ₐ[ℂ]
      MvPolynomial (Coord (m + 1)) ℂ ⧸ Pideal (m + 1) :=
    (Ideal.Quotient.mkₐ ℂ _).comp ((aeval (R := ℂ) (gIndep m)).comp (rename e))
  have hinj : Function.Injective
      ((Pmap (m + 1)).toRingHom.comp (aeval (R := ℂ) (gIndep m)).toRingHom) := by
    have h := thetaL_comp m
    have hR : Function.Injective (Polynomial.toLaurent.comp
        ((Polynomial.mapRingHom (algebraMap _ (Kfrac m))).comp
          (optionEquivLeft ℂ (Bidx m)).toRingEquiv.toRingHom)) :=
      Polynomial.toLaurent_injective.comp
        ((Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
          (optionEquivLeft ℂ (Bidx m)).injective)
    rw [← h, RingHom.coe_comp] at hR
    exact Function.Injective.of_comp hR
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : aeval (gIndep m) (rename e p) ∈ Pideal (m + 1) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    rw [mem_Pideal] at h1
    have h2 : rename e p = 0 := hinj (by simpa using h1)
    exact rename_injective _ e.injective (by rw [h2, map_zero])
  exact le_krullDim_of_injective _ (Pideal_isPrime (by omega)) _ φ hφ

/-- The matrix `A` at a point of `𝕍'`. -/
def matAP (x : Coord n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => x (.A i j)

/-- The matrix `B` at a point of `𝕍'`. -/
def matBP (x : Coord n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun j i => x (.B j i)

/-- `𝒫̃ = {(A, B, B_p) : (A, B) ∈ 𝒩, B_p A = adj(B)}` (`geo:def:P` of `geo_section_draft.tex`). -/
def PtildeSet (n : ℕ) : Set (Coord n → ℂ) :=
  {x | (fun m : NCoord n => x m.toCoord) ∈ Nset n ∧ x .Bp • matAP x = (matBP x).adjugate}

namespace PLem

/-- Over a domain, the `2 × 2` minors of the adjugate of a singular matrix vanish. -/
theorem adjugate_minor_eq {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (b : Matrix (Fin m) (Fin m) R) (hb : b.det = 0) (i j k l : Fin m) :
    b.adjugate i j * b.adjugate k l = b.adjugate i l * b.adjugate k j := by
  by_cases hrow : ∀ p, b.adjugate k p = 0
  · simp [hrow l, hrow j]
  push_neg at hrow
  obtain ⟨p, hp⟩ := hrow
  set C := b.adjugate with hC
  set u : Fin m → R := fun r => C k l * C r j - C k j * C r l with hu
  have hBC : b * C = 0 := by rw [hC, Matrix.mul_adjugate, hb, zero_smul]
  have hbu : b.mulVec u = 0 := by
    funext r
    have h1 : ∀ s, (b * C) r s = 0 := fun s => by rw [hBC]; rfl
    have e : b.mulVec u r = C k l * (b * C) r j - C k j * (b * C) r l := by
      simp only [Matrix.mulVec, dotProduct, hu, Matrix.mul_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e, h1, h1, Pi.zero_apply]; ring
  have huk : u k = 0 := by simp only [hu]; ring
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := k.pos; omega⟩
  have hdet : (b.submatrix p.succAbove k.succAbove).det ≠ 0 := by
    intro h; apply hp; rw [hC, Matrix.adjugate_fin_succ_eq_det_submatrix, h, mul_zero]
  have hN : (b.submatrix p.succAbove k.succAbove).mulVec (u ∘ k.succAbove) = 0 := by
    funext r
    have := congrFun hbu (p.succAbove r)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_succAbove _ k, huk, mul_zero, zero_add] at this
    simpa using this
  have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hN
  have hui : u i = 0 := by
    rcases eq_or_ne i k with rfl | hik
    · exact huk
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hik
      exact congrFun hu0 i'
  simp only [hu] at hui
  linear_combination hui

/-- A matrix over a field whose `2 × 2` minors vanish has rank at most one. -/
theorem rank_le_one_of_minors {K : Type*} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (h : ∀ i j k l, A i j * A k l = A i l * A k j) : A.rank ≤ 1 := by
  by_cases h0 : A = 0
  · rw [h0, Matrix.rank_zero]; exact zero_le_one
  obtain ⟨k, l, hkl⟩ : ∃ k l, A k l ≠ 0 := by
    by_contra hc; push_neg at hc; exact h0 (Matrix.ext hc)
  have hA : A = Matrix.replicateCol Unit (fun i => A i l) *
      Matrix.replicateRow Unit (fun j => A k j / A k l) := by
    rw [← Matrix.vecMulVec_eq Unit]
    ext i j
    simp only [Matrix.vecMulVec_apply]
    rw [mul_div_assoc', eq_div_iff hkl]
    exact h i j k l
  rw [hA]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans (by simp)

/-- `Pmap n` sends the matrix `B` of coordinates of `𝕍'` to the image under `iotaB n` of the generic
matrix of `ℂ[B]`. -/
theorem Pmap_polB : (Pmap n).toRingHom.mapMatrix (polB n) = (iotaB n).mapMatrix (Bgen n) := by
  ext j i; simp [polB, Pmap, iotaB, Bgen]

theorem Pmap_polA : (Pmap n).toRingHom.mapMatrix (polA n) =
    (LaurentPolynomial.T (-1) : LaurentPolynomial (BdetRing n)) •
      (iotaB n).mapMatrix (Bgen n).adjugate := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Pmap_polA_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem eval_polA (x : Coord n → ℂ) : (eval x).mapMatrix (polA n) = matAP x := by
  ext; simp [polA, matAP]

theorem eval_polB (x : Coord n → ℂ) : (eval x).mapMatrix (polB n) = matBP x := by
  ext; simp [polB, matBP]

theorem iotaB_mapMatrix_det_smul :
    (iotaB n).mapMatrix ((Bgen n).det • (1 : Matrix (Fin n) (Fin n) (BRing n))) = 0 := by
  ext a b
  simp [iotaB_det]

/-- The `2 × 2` minors of `adj(B)` vanish modulo `det B`. -/
theorem iotaB_adjugate_minor (i j k l : Fin n) :
    iotaB n ((Bgen n).adjugate i j) * iotaB n ((Bgen n).adjugate k l) =
      iotaB n ((Bgen n).adjugate i l) * iotaB n ((Bgen n).adjugate k j) := by
  haveI := BdetRing_isDomain (n := n) i.pos
  have hb : ((Ideal.Quotient.mk (Ideal.span {(Bgen n).det})).mapMatrix (Bgen n)).det = 0 := by
    rw [← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := adjugate_minor_eq _ hb i j k l
  rw [← RingHom.map_adjugate] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  simp only [iotaB, RingHom.comp_apply, ← _root_.map_mul, h]

end PLem

/-- Lemma `geo:lem:P`: `𝒫 ⊆ 𝒫̃`. The equations of `𝒫̃` lie in `Pideal n`: `AB` and `BA` map to
`det(B)/B_p = 0`, the `2 × 2` minors of `adj(B)` vanish modulo `det B`, and
`B_p A - adj(B)` maps to `0`. -/
theorem zeroLocus_Pideal_subset : zeroLocus ℂ (Pideal n) ⊆ PtildeSet n := by
  intro x hx
  rw [mem_zeroLocus_iff] at hx
  simp only [MvPolynomial.aeval_eq_eval] at hx
  have key : ∀ M : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ),
      (Pmap n).toRingHom.mapMatrix M = 0 → (eval x).mapMatrix M = 0 := by
    intro M hM
    ext a b
    exact hx _ (RingHom.mem_ker.mpr (congrFun (congrFun hM a) b))
  have hAB : matAP x * matBP x = 0 := by
    rw [← eval_polA, ← eval_polB, ← _root_.map_mul]
    apply key
    rw [_root_.map_mul, Pmap_polA, Pmap_polB, Matrix.smul_mul, ← _root_.map_mul,
      Matrix.adjugate_mul, iotaB_mapMatrix_det_smul, smul_zero]
  have hBA : matBP x * matAP x = 0 := by
    rw [← eval_polA, ← eval_polB, ← _root_.map_mul]
    apply key
    rw [_root_.map_mul, Pmap_polA, Pmap_polB, Matrix.mul_smul, ← _root_.map_mul,
      Matrix.mul_adjugate, iotaB_mapMatrix_det_smul, smul_zero]
  have hdet : (matBP x).det = 0 := by
    rw [← eval_polB, ← RingHom.map_det]
    apply hx
    rw [mem_Pideal]
    change (Pmap n).toRingHom (polB n).det = 0
    rw [RingHom.map_det, Pmap_polB, ← RingHom.map_det, iotaB_det]
  have hPadj : (Pmap n).toRingHom.mapMatrix (polB n).adjugate =
      (iotaB n).mapMatrix (Bgen n).adjugate := by
    rw [RingHom.map_adjugate, Pmap_polB, ← RingHom.map_adjugate]
  have hEadj : (eval x).mapMatrix (polB n).adjugate = (matBP x).adjugate := by
    rw [RingHom.map_adjugate, eval_polB]
  have hadj : x .Bp • matAP x = (matBP x).adjugate := by
    ext a b
    have h := hx (X .Bp * polA n a b - (polB n).adjugate a b) (by
      rw [mem_Pideal, map_sub, _root_.map_mul, Pmap_polA_apply]
      have e1 : Pmap n ((polB n).adjugate a b) = iotaB n ((Bgen n).adjugate a b) :=
        congrFun (congrFun hPadj a) b
      have e2 : Pmap n (X .Bp) = LaurentPolynomial.T 1 := by simp [Pmap]
      rw [e1, e2, ← mul_assoc, mul_comm (LaurentPolynomial.T 1), mul_assoc,
        ← LaurentPolynomial.T_add]
      simp)
    have e3 : eval x ((polB n).adjugate a b) = (matBP x).adjugate a b :=
      congrFun (congrFun hEadj a) b
    rw [map_sub, _root_.map_mul, e3, sub_eq_zero] at h
    simpa [polA, matAP] using h
  have hrank : (matAP x).rank ≤ 1 := by
    refine rank_le_one_of_minors _ fun i j k l => ?_
    have h := hx (polA n i j * polA n k l - polA n i l * polA n k j) (by
      rw [mem_Pideal, map_sub, _root_.map_mul, _root_.map_mul, Pmap_polA_apply,
        Pmap_polA_apply, Pmap_polA_apply, Pmap_polA_apply]
      linear_combination
        (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) : LaurentPolynomial (BdetRing n)) *
          iotaB_adjugate_minor i j k l)
    simpa [polA, matAP, sub_eq_zero] using h
  exact ⟨⟨hrank, hAB, hBA, hdet⟩, hadj⟩

end

end Geo
