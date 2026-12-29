import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Complex Euler integration in affine coordinates

Use the constructible-function convention for compactly supported Euler
characteristic. On the complex line a constructible function is constant
off a finite set. Its integral is that constant plus the sum of deviations.
In affine coordinates integrate successively, in the given order.

For the comparison with topological Euler characteristic over ℂ see
Dominic Joyce, *Constructible functions on Artin stacks*, arXiv:math/0403305v7,
Definitions 3.5 and 3.7, Proposition 3.6, equations (2)–(3), and Theorem 3.8, pp. 6–7.
We use the iterated integral as a definition. This file does not prove
the general comparison theorem or functoriality for arbitrary morphisms.
The localization proof works even for total extensions of the line
integral, using only change of variables and the punctured-line calculation.
-/

noncomputable section
namespace ComplexEuler
open Filter
open scoped Classical

/-- Generic value in the cofinite filter. The choice outside the domain
of functions with a generic value is immaterial for localization. -/
def generic (f : ℂ → ℤ) : ℤ :=
  Classical.epsilon fun c => ∀ᶠ z in cofinite, f z = c

/-- The complex-line Euler integral, totalized on arbitrary functions.
On a constructible function the deviation sum has finite support. -/
def line (f : ℂ → ℤ) : ℤ :=
  generic f + ∑ᶠ z, (f z - generic f)

/-- A cofinite value is unique. -/
theorem generic_eq {f : ℂ → ℤ} {c : ℤ} (h : ∀ᶠ z in cofinite, f z = c) :
    generic f = c := by
  have hg : ∀ᶠ z in cofinite, f z = generic f :=
    Classical.epsilon_spec (p := fun b => ∀ᶠ z in cofinite, f z = b) ⟨c,h⟩
  obtain ⟨_,ha,hb⟩ := (hg.and h).exists
  exact ha.symm.trans hb

/-- Reindexing preserves the cofinite value and the sum of deviations. -/
theorem line_comp (f : ℂ → ℤ) (e : ℂ ≃ ℂ) : line (f ∘ e) = line f := by
  have he : (fun c => ∀ᶠ z in cofinite, (f ∘ e) z = c) =
      (fun c => ∀ᶠ z in cofinite, f z = c) := by
    funext c
    apply propext
    constructor
    · intro h
      simpa using e.symm.injective.tendsto_cofinite.eventually h
    · exact fun h => e.injective.tendsto_cofinite.eventually h
  have hg : generic (f ∘ e) = generic f := congrArg Classical.epsilon he
  unfold line
  rw [hg]
  exact congrArg (generic f + ·) (finsum_comp_equiv e (f := fun z => f z - generic f))

/-- The punctured complex line contributes zero. -/
theorem line_off_zero (f : ℂ → ℤ) (h : ∀ z, z ≠ 0 → f z = f 1) : line f = f 0 := by
  have hg := generic_eq ((eventually_cofinite_ne 0).mono h)
  unfold line
  rw [hg, finsum_eq_single _ 0 (fun z hz => sub_eq_zero.mpr (h z hz))]
  ring

variable {I T : Type} [DecidableEq I]

/-- Integrate one coordinate, keeping the other coordinates as parameters. -/
def push (i : I) (f : (I → ℂ) → ℤ) (x : I → ℂ) : ℤ :=
  line fun z => f (Function.update x i z)

/-- Euler integration of the indicator in the specified coordinate order. -/
def chi (order : List I) (S : Set (I → ℂ)) : ℤ :=
  (order.foldl (fun f i => push i f) (fun v => if v ∈ S then 1 else 0)) 0

/-- Diagonal rescaling with unit weights. -/
def scale (w : T → I → ℂˣ) (t : T) (x : I → ℂ) (i : I) : ℂ :=
  w t i * x i

/-- Line integration preserves invariance under diagonal rescaling. -/
theorem push_invariant (w : T → I → ℂˣ) {f : (I → ℂ) → ℤ}
    (hf : ∀ t x, f (scale w t x) = f x) (i : I) (t : T) (x : I → ℂ) :
    push i f (scale w t x) = push i f x := by
  let e := Equiv.mulLeft₀ (w t i : ℂ) (w t i).ne_zero
  unfold push
  rw [← line_comp _ e]
  apply congrArg line
  funext z
  change f (Function.update _ i ((w t i : ℂ) * z)) = _
  rw [← hf t (Function.update x i z)]
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst j; simp [scale]
  · simp [scale, h]

/-- Each weight attaining all units suffices for Euler localization:
after integrating the first coordinate the remaining function is invariant,
and on the first axis its restriction is constant off zero. -/
theorem integral_eq_origin (w : T → I → ℂˣ)
    (hw : ∀ i u, ∃ t, w t i = u) (order : List I)
    (f : (I → ℂ) → ℤ) (hf : ∀ t x, f (scale w t x) = f x) :
    (order.foldl (fun g i => push i g) f) 0 = f 0 := by
  induction order generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (push_invariant w hf i)]
    unfold push
    rw [line_off_zero]
    · simp
    intro z hz
    obtain ⟨t,ht⟩ := hw i (Units.mk0 z hz)
    rw [← hf t (Function.update 0 i 1)]
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp [scale, ht]
    · simp [scale, h]

/-- Euler characteristic of a diagonally invariant chart containing the
origin, for any order of integration. -/
theorem chi_eq_one (w : T → I → ℂˣ) (hw : ∀ i u, ∃ t, w t i = u)
    (order : List I) (S : Set (I → ℂ)) (h0 : 0 ∈ S)
    (hs : ∀ t x, scale w t x ∈ S ↔ x ∈ S) : chi order S = 1 := by
  unfold chi
  rw [integral_eq_origin w hw _ _ (by intro t x; simp [hs])]
  simp [h0]

end ComplexEuler
