import StanleyConj.ZetaStripSplit
import Mathlib.Data.Sym.Card

/-!
# Independent coordinates on the strip shears

Sections 2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
give one free coefficient per 2 × 2 minor, in addition to a linear
functional on A and a constant matrix. We use increasing row and column
pairs to index those coefficients.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ


/-- An increasing pair of row or column indices for a minor. -/
abbrev MinorPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- There are n choose 2 increasing pairs. -/
theorem card_minorPair (n : ℕ) : Fintype.card (MinorPair n) = n.choose 2 := by
  let e : MinorPair n → {p : Sym2 (Fin n) // ¬ p.IsDiag} :=
    fun ⟨⟨i,k⟩,h⟩ => ⟨s(i,k), mt Sym2.mk_isDiag_iff.mp (ne_of_lt h)⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨⟨i,k⟩,hi⟩ ⟨⟨j,l⟩,hj⟩ h
      change i < k at hi
      change j < l at hj
      have hh : s(i,k) = s(j,l) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact False.elim (lt_asymm hi hj)
    · rintro ⟨p,hp⟩
      induction p using Sym2.inductionOn with
      | _ i k =>
        rcases lt_or_gt_of_ne (mt Sym2.mk_isDiag_iff.mpr hp) with h | h
        · exact ⟨⟨(i,k),h⟩, rfl⟩
        · exact ⟨⟨(k,i),h⟩, Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩))⟩
  rw [Fintype.card_of_bijective he, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- The array of independent coefficients of minor gradients. -/
abbrev MinorCoeffs (n : ℕ) := MinorPair n × MinorPair n → ℂ

/-- The additive parameter space for the shears, ordered as ℓ, N and minor coefficients. -/
abbrev ShearParameters (n : ℕ) := ((Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] ℂ) ×
  Matrix (Fin n) (Fin n) ℂ × MinorCoeffs n

/-- The dimension of the additive parameter space is 2n² + (n choose 2)². -/
theorem finrank_shearParameters (n : ℕ) :
    Module.finrank ℂ (ShearParameters n) = 2*n^2 + (n.choose 2)^2 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_linearMap ℂ ℂ,
    Module.finrank_matrix, Module.finrank_pi, Fintype.card_prod, card_minorPair,
    Fintype.card_fin, Module.finrank_self]
  ring

/-- Extend coefficients by zero outside increasing pairs. -/
def orderedCoeff (t : MinorCoeffs n) (i j k l : Fin n) : ℂ :=
  if hi : i < k then if hj : j < l then t (⟨(i,k),hi⟩,⟨(j,l),hj⟩) else 0 else 0

/-- Alternating extension in the row and column pairs separately. -/
def altCoeff (t : MinorCoeffs n) (i j k l : Fin n) : ℂ :=
  orderedCoeff t i j k l - orderedCoeff t k j i l -
    orderedCoeff t i l k j + orderedCoeff t k l i j

/-- The trace gradient with the given coefficients of minors. -/
def minorGradient (t : MinorCoeffs n) : Mat →ₗ[ℂ] Mat where
  toFun A := fun j i => ∑ k, ∑ l, altCoeff t i j k l * A k l
  map_add' A B := by ext j i; simp [mul_add, Finset.sum_add_distrib]; rfl
  map_smul' r A := by
    ext j i
    change ∑ k, ∑ l, altCoeff t i j k l * (r * A k l) =
      r * (∑ k, ∑ l, altCoeff t i j k l * A k l)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

/-- Each matrix unit extracts one entry of the alternating extension. -/
theorem tensor_gradient (t : MinorCoeffs n) (i j k l : Fin n) :
    tensor (minorGradient t) i j k l = altCoeff t i j k l := by
  change ∑ p, ∑ q, altCoeff t i j p q * Matrix.single k l (1 : ℂ) p q = _
  simp [Matrix.single_apply, ite_and, mul_ite]

/-- Every array gives a valid minor shear. -/
theorem gradient_minorShear (t : MinorCoeffs n) : MinorShear (minorGradient t) := by
  intro i j k l
  change tensor _ i j k l + tensor _ k j i l = 0 ∧ tensor _ i j k l + tensor _ i l k j = 0
  simp only [tensor_gradient, altCoeff]
  constructor <;> ring

/-- Increasing indices recover the original coefficient, with no factor of two. -/
theorem gradient_entry (t : MinorCoeffs n) (i j k l : Fin n) (hi : i < k) (hj : j < l) :
    tensor (minorGradient t) i j k l = t (⟨(i,k),hi⟩,⟨(j,l),hj⟩) := by
  simp [tensor_gradient, altCoeff, orderedCoeff, hi, hj, not_lt_of_ge hi.le, not_lt_of_ge hj.le]

/-- Distinct arrays give distinct gradients. -/
theorem gradient_injective : Function.Injective (minorGradient (n := n)) := by
  intro t u h
  funext p
  rcases p with ⟨⟨⟨i,k⟩,hi⟩,⟨⟨j,l⟩,hj⟩⟩
  exact (gradient_entry t i j k l hi hj).symm.trans (by rw [h, gradient_entry u i j k l hi hj])

/-- A separately alternating array is determined by its increasing pairs. -/
private theorem alt_ext (u : Fin n → Fin n → Fin n → Fin n → ℂ)
    (hr : ∀ i j k l, u i j k l + u k j i l = 0)
    (hc : ∀ i j k l, u i j k l + u i l k j = 0)
    (h : ∀ i j k l, i < k → j < l → u i j k l = 0)
    (i j k l : Fin n) : u i j k l = 0 := by
  have step (p q : Fin n) (hp : p < q) : u p j q l = 0 := by
    rcases lt_trichotomy j l with hj | rfl | hj
    · exact h _ _ _ _ hp hj
    · linear_combination (hc p j q j) / 2
    · linear_combination (hc p j q l) - (h p l q j hp hj)
  rcases lt_trichotomy i k with hi | rfl | hi
  · exact step i k hi
  · linear_combination (hr i j i l) / 2
  · linear_combination (hr i j k l) - (step k i hi)

/-- Every separately alternating endomorphism is the gradient of a
linear combination of minors with unique coefficients. -/
theorem MinorShear.exists_gradient {R : Mat →ₗ[ℂ] Mat} (hr : MinorShear R) :
    ∃! t : MinorCoeffs n, minorGradient t = R := by
  let t : MinorCoeffs n := fun ⟨⟨⟨i,k⟩,_⟩,⟨⟨j,l⟩,_⟩⟩ => tensor R i j k l
  let u := fun i j k l => tensor (minorGradient t) i j k l - tensor R i j k l
  have h (i j k l : Fin n) : tensor (minorGradient t) i j k l = tensor R i j k l := by
    apply sub_eq_zero.mp
    apply alt_ext u _ _ _ i j k l
    · intro a b c d
      unfold u tensor
      linear_combination ((gradient_minorShear t) a b c d).1 - (hr a b c d).1
    · intro a b c d
      unfold u tensor
      linear_combination ((gradient_minorShear t) a b c d).2 - (hr a b c d).2
    · intro a b c d ha hb
      unfold u
      rw [gradient_entry _ _ _ _ _ ha hb]
      exact sub_self _
  have he : minorGradient t = R := by
    apply LinearMap.ext
    intro A
    rw [← extendedShear_self (minorGradient t), ← extendedShear_self R]
    ext j i
    simp only [extendedShear, h]
  exact ⟨t,he,fun _ hu => gradient_injective (hu.trans he.symm)⟩

/-- The array construction is additive. -/
theorem gradient_add (t u : MinorCoeffs n) :
    minorGradient (t+u) = minorGradient t + minorGradient u := by
  have he (i j k l : Fin n) :
      orderedCoeff (t+u) i j k l = orderedCoeff t i j k l + orderedCoeff u i j k l := by
    unfold orderedCoeff
    split_ifs <;> simp
  have ha (i j k l : Fin n) :
      altCoeff (t+u) i j k l = altCoeff t i j k l + altCoeff u i j k l := by
    simp only [altCoeff, he]
    ring
  apply LinearMap.ext
  intro A
  ext j i
  rw [LinearMap.add_apply, Matrix.add_apply]
  change ∑ k, ∑ l, altCoeff (t+u) i j k l * A k l = _
  simp only [ha, add_mul, Finset.sum_add_distrib]
  rfl

end
end UnionCorr.StripCone
