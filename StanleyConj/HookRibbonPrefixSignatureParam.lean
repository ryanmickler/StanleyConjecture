import StanleyConj.HookRibbonPrefixSignatureLeading
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial test family for the circular ideal

Section 3 of `prefix_count.md` at `6ea539c`. Replacing each inverse by
an adjugate multiplies the second matrix by the two determinants on
the invertible locus. This family lies in Z even at singular parameters.
The parameter for the second flag is stored transposed relative to H'
in the note, so both flag matrices use the same row convention.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Geo MvPolynomial Matrix

variable {n a b : ℕ} {R : Type} [CommRing R]

/-- Keep the first k entries of a vector, or the last k in the reversed case. -/
def mask (t : Bool) (k : ℕ) (d : Fin n → R) (i : Fin n) : R :=
  if (if t then i.rev else i).val < k then d i else 0

/-- The two diagonal masks have disjoint support for the circular ranks. -/
theorem disjoint_masks (d : Fin (a+b+1) → R) (i : Fin (a+b+1)) :
    mask false a d i * mask true b d i = 0 := by
  simp only [mask,Bool.false_eq_true,↓reduceIte,Fin.val_rev]
  split_ifs <;> first | omega | simp

/-- A masked diagonal matrix has rank at most the size of its mask. -/
theorem rank_mask (t : Bool) (k : ℕ) (d : Fin n → ℂ) :
    (diagonal (mask t k d)).rank ≤ k := by
  classical
  rw [rank_diagonal]
  let f : {i // mask t k d i ≠ 0} → Fin k := fun i =>
    ⟨(if t then i.val.rev else i.val).val,by
      by_contra h
      exact i.property (ite_eq_right h)⟩
  have hf : Function.Injective f := by
    intro i j e
    have g := congrArg Fin.val e
    apply Subtype.ext
    cases t <;> simp [f,Fin.ext_iff] at g ⊢ <;> omega
  simpa using Fintype.card_le_of_injective f hf

/-- The positive block of the polynomial parametrization. -/
def paramA (a : ℕ) (G H : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :=
  G * diagonal (mask false a d) * H

/-- The negative block with both inverses cleared by determinants. -/
def paramB (b : ℕ) (G H : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :=
  H.adjugate * diagonal (mask true b d) * G.adjugate

/-- The displayed family satisfies the first composition equation over
any commutative ring, with no determinant assumptions. -/
theorem param_AB (G H : Matrix (Fin (a+b+1)) (Fin (a+b+1)) R) (d : Fin (a+b+1) → R) :
    paramA a G H d * paramB b G H d = 0 := by
  rw [paramA,paramB,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ H H.adjugate,
    Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc,
    diagonal_mul_diagonal]
  simp [disjoint_masks]

/-- The opposite composition equation follows from the other adjugate
identity and the same disjointness. -/
theorem param_BA (G H : Matrix (Fin (a+b+1)) (Fin (a+b+1)) R) (d : Fin (a+b+1) → R) :
    paramB b G H d * paramA a G H d = 0 := by
  rw [paramA,paramB,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ G.adjugate G,
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_assoc,
    diagonal_mul_diagonal]
  have e (i : Fin (a+b+1)) : mask true b d i * mask false a d i = 0 :=
    (mul_comm _ _).trans (disjoint_masks d i)
  simp [e]

/-- Parameter values on all coordinates of the two matrices. -/
def values (a b : ℕ) (G H : Matrix (Fin n) (Fin n) R) (d : Fin n → R) : NCoord n → R
  | .A i j => paramA a G H d i j
  | .B j i => paramB b G H d j i

/-- All complex parameter values give points of the actual reduced
circular complex, including lower ranks and singular G or H. -/
theorem values_mem (G H : Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ) (d : Fin (a+b+1) → ℂ) :
    values a b G H d ∈ Zset a b := by
  refine ⟨param_AB G H d,param_BA G H d,?_,?_⟩
  · change (paramA a G H d).rank ≤ a
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_mask false a d))
  · change (paramB b G H d).rank ≤ b
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_mask true b d))

/-- Evaluation of the masked diagonal commutes with ring maps. -/
theorem map_mask {S : Type} [CommRing S] (φ : R →+* S) (t : Bool) (k : ℕ) (d : Fin n → R) :
    φ.mapMatrix (diagonal (mask t k d)) = diagonal (mask t k (φ ∘ d)) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [RingHom.mapMatrix_apply,mask,apply_ite φ]
  simp [RingHom.mapMatrix_apply,e]

/-- The parametrization is polynomial in the entries of both matrices
and the diagonal vector. -/
theorem map_values {S : Type} [CommRing S] (φ : R →+* S)
    (a b : ℕ) (G H : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (c : NCoord n) :
    φ (values a b G H d c) = values a b (φ.mapMatrix G) (φ.mapMatrix H) (φ ∘ d) c := by
  cases c with
  | A i j =>
    change φ.mapMatrix (paramA a G H d) i j = _
    rw [paramA,_root_.map_mul,_root_.map_mul,map_mask]
    rfl
  | B j i =>
    change φ.mapMatrix (paramB b G H d) j i = _
    rw [paramB,_root_.map_mul,_root_.map_mul,map_mask,RingHom.map_adjugate,RingHom.map_adjugate]
    rfl

/-- Parameters for two generic matrices and one diagonal vector. -/
abbrev Param (n : ℕ) := (Bool × Fin n × Fin n) ⊕ Fin n

/-- The two generic flag matrices. -/
def generic (n : ℕ) (s : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Param n) ℂ) :=
  Matrix.of fun i j => X (.inl (s,i,j))

/-- The diagonal parameters, with the last b used in reverse order. -/
def diagVars (n : ℕ) (i : Fin n) : MvPolynomial (Param n) ℂ := X (.inr i)

/-- Pullback to the polynomial parameter ring. -/
def pullback (a b : ℕ) :
    MvPolynomial (NCoord (a+b+1)) ℂ →ₐ[ℂ] MvPolynomial (Param (a+b+1)) ℂ :=
  aeval (values a b (generic _ false) (generic _ true)ᵀ (diagVars _))

/-- **The reduced circular ideal vanishes on the polynomial family.**
This discharges the substitution condition of the single-minor test. -/
theorem pullback_vanishes (a b : ℕ) (f : MvPolynomial (NCoord (a+b+1)) ℂ)
    (hf : f ∈ Zideal a b) : pullback a b f = 0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  let φ := eval z
  let G := generic (a+b+1) false
  let H := (generic (a+b+1) true)ᵀ
  let d := diagVars (a+b+1)
  let y := values a b (φ.mapMatrix G) (φ.mapMatrix H) (φ ∘ d)
  have he : (aeval z).comp (pullback a b) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro c
    rw [AlgHom.comp_apply,pullback,aeval_X,aeval_X,aeval_eq_eval]
    exact map_values φ a b G H d c
  rw [map_zero,← aeval_eq_eval,← AlgHom.comp_apply,he]
  exact mem_vanishingIdeal_iff.mp hf _ (values_mem _ _ _)

end SymFun.HookRibbon.Circular.PrefixSignature
