import StanleyConj.SmoothHornFlags
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Common flags for two transverse incidence problems

For the two decompositions in §2 of `notes/stanley_8_5/smoothness_and_8_5.md`
(11 December 2026), each pair of smaller problems must have a common choice of
complementary flags. We exhibit a polynomial nonvanishing condition by
choosing a left inverse for the coefficient matrix at one transverse pair.
-/

noncomputable section
open Matrix MvPolynomial
namespace UnionCorr.StanleySmooth.Horn.Flags

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The finite set of scalar equations imposed by a flag pattern. -/
def equations (T : Pattern ι κ) := {p : Side × ι × κ // T p.1 p.2.1 p.2.2}

/-- A finite pair of index sets gives a finite system of box equations. -/
instance (T : Pattern ι κ) : Fintype (equations T) := by
  classical
  unfold equations
  infer_instance

/-- Each row of the coefficient matrix is a product of two basis vectors,
one in each flag. The columns are indexed by the entries of the unknown map. -/
def coeffs {R : Type} [Mul R] (T : Pattern ι κ)
    (A : Side → Matrix ι ι R) (B : Side → Matrix κ κ R) :
    Matrix (equations T) (ι × κ) R :=
  Matrix.of fun p u => A p.val.1 p.val.2.1 u.1 * B p.val.1 p.val.2.2 u.2

omit [DecidableEq ι] [DecidableEq κ] in
/-- Flattening a matrix into a vector gives the same flag equations. -/
theorem coeffs_apply (T : Pattern ι κ) (A : Frames ι) (B : Frames κ)
    (x : ι × κ → ℂ) (p : equations T) :
    ((coeffs T A B) *ᵥ x) p =
      entries A B (Matrix.of fun i j => x (i, j)) p.val.1 p.val.2.1 p.val.2.2 := by
  unfold entries
  rw [Matrix.mul_assoc]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, coeffs, of_apply,
    mul_apply, transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- The flag equations are transverse exactly when the coefficient matrix
acts injectively on column vectors. -/
theorem transverse_iff (T : Pattern ι κ) (A : Frames ι) (B : Frames κ) :
    Transverse T A B ↔ Function.Injective (coeffs T A B).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h x hx
    have he := h (Matrix.of fun i j => x (i,j)) fun s i j ht => by
      rw [← show ((coeffs T A B) *ᵥ x) ⟨(s,i,j), ht⟩ = _ from
        coeffs_apply T A B x ⟨(s,i,j),ht⟩]
      exact congrFun hx _
    funext ⟨i,j⟩
    exact congrFun (congrFun he i) j
  · intro h M hM
    have he := h (fun x => M x.1 x.2) (by
      funext p
      rw [mulVecLin_apply, coeffs_apply]
      exact hM _ _ _ p.property)
    ext i j
    exact congrFun he (i, j)

omit [DecidableEq ι] [DecidableEq κ] in
/-- A transverse pattern has at least as many equations as unknowns. -/
theorem Transverse.card_le {T : Pattern ι κ} {A : Frames ι} {B : Frames κ}
    (h : Transverse T A B) :
    Fintype.card ι * Fintype.card κ ≤ Fintype.card (equations T) := by
  simpa using LinearMap.finrank_le_finrank_of_injective
    ((transverse_iff T A B).mp h)

omit [DecidableEq κ] [DecidableEq ι] in
/-- A left inverse at one transverse pair supplies a square determinant
which can be tested at other flags. -/
theorem Transverse.leftInverse {T : Pattern ι κ} {A : Frames ι} {B : Frames κ}
    (h : Transverse T A B) [DecidableEq (ι × κ)] :
    ∃ L : Matrix (ι × κ) (equations T) ℂ, L * coeffs T A B = 1 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr ((transverse_iff T A B).mp h))
  refine ⟨toLin'.symm g, ?_⟩
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec, ← toLin'_apply, LinearEquiv.apply_symm_apply, one_mulVec]
  exact DFunLike.congr_fun hg v

/-- The three matrices specified by an assignment of the flag variables. -/
def framesOf {R : Type} (x : Side × κ × κ → R) : Side → Matrix κ κ R :=
  fun s => Matrix.of fun i j => x (s,i,j)

/-- For fixed first flags, a transverse pair has a principal open
neighbourhood of transverse pairs in the second flags. -/
theorem principal_open {T : Pattern ι κ} {A : Frames ι} {B : Frames κ}
    (hb : Bases B) (h : Transverse T A B) :
    ∃ p : MvPolynomial (Side × κ × κ) ℂ, p ≠ 0 ∧
      ∀ x, eval x p ≠ 0 → Bases (framesOf x) ∧ Transverse T A (framesOf x) := by
  obtain ⟨L, hL⟩ := h.leftInverse
  let Y : Side → Matrix κ κ (MvPolynomial (Side × κ × κ) ℂ) := framesOf X
  let p := ((L.map C) * coeffs T (fun s => (A s).map C) Y).det * ∏ s, (Y s).det
  have hp (x : Side × κ × κ → ℂ) : eval x p =
      (L * coeffs T A (framesOf x)).det * ∏ s, (framesOf x s).det := by
    have he (s : Side) : (Y s).map (eval x) = framesOf x s := by
      ext
      simp [Y, framesOf]
    have hc : (coeffs T (fun s => (A s).map C) Y).map (eval x) =
        coeffs T A (framesOf x) := by
      ext
      simp [coeffs, framesOf, Y]
    have hl : (L.map (C : ℂ →+* MvPolynomial (Side × κ × κ) ℂ)).map (eval x) = L := by
      ext
      simp
    simp only [p, map_mul, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.map_mul, hl, hc, he]
  refine ⟨p, ?_, ?_⟩
  · intro hz
    have he := hp (fun u => B u.1 u.2.1 u.2.2)
    rw [hz, map_zero] at he
    change 0 = (L * coeffs T A B).det * ∏ s, (B s).det at he
    rw [hL, det_one, one_mul] at he
    exact (Finset.prod_ne_zero_iff.mpr fun s _ => hb s) he.symm
  · intro x hx
    rw [hp, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
    refine ⟨fun s => hx.2 s (Finset.mem_univ _), (transverse_iff _ _ _).mpr ?_⟩
    intro v w hv
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hx.1))
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg L.mulVec hv

/-- Two individually realizable flag patterns can use the same second
triple of flags, since two nonempty principal opens intersect over ℂ. -/
theorem common_flags {U V : Pattern ι κ} (hu : Realized U) (hv : Realized V) :
    ∃ A C B, Bases A ∧ Bases C ∧ Bases B ∧ Transverse U A B ∧ Transverse V C B := by
  obtain ⟨A, B, ha, hb, ht⟩ := hu
  obtain ⟨C', D, hc, hd, ht'⟩ := hv
  obtain ⟨p, hp, h₁⟩ := principal_open hb ht
  obtain ⟨q, hq, h₂⟩ := principal_open hd ht'
  have hex : ∃ x, eval x (p * q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hp hq (MvPolynomial.funext fun x => by rw [h, map_zero])
  obtain ⟨x, hx⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨A, C', framesOf x, ha, hc, (h₁ x hx.1).1, (h₁ x hx.1).2, (h₂ x hx.2).2⟩

end UnionCorr.StanleySmooth.Horn.Flags
