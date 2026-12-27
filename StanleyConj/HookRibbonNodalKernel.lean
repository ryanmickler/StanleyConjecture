import StanleyConj.HookRibbonNodalColumns
import StanleyConj.HookRibbonNodalParameters

/-!
# The kernel of the plane chart differential

We differentiate (6) of Codex, `bdd_hook_germ.md` at `52e4bc7`, §2.
Stationary plane multiplication up to infinitesimal conjugation forces
the variations of `C,D` to vanish by the first relation. Once both nodal
matrices are stationary, the other two relations determine the remaining
coefficients. The first-column argument works for all hook sizes.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA
open MvPolynomial (X)
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {a b : ℕ}

/-- Once the first matrix is stationary, the variation of one of the
two monic relations depends only on the first coefficient list and pivot. -/
theorem variation_relation (v : σ → ℂ) (S : Matrix ι ι ℂ)
    (A B : Family σ ι) (p : Fin a → σ) (q : Fin b → σ) (u : σ)
    (hA : variation v S A = 0)
    (h : A * (A^a + terms (fun i => X (p i) : Fin a → MvPolynomial σ ℂ) A) +
      (X u : MvPolynomial σ ℂ) •
        (B^b + terms (fun i => X (q i) : Fin b → MvPolynomial σ ℂ) B) = 0) :
    atZero A * terms (fun i => v (p i)) (atZero A) + v u • (atZero B)^b = 0 := by
  have e := congrArg (variation v S) h
  rw [map_add, variation_mul, hA, zero_mul, zero_add, map_add, variation_pow v S hA,
    zero_add, variation_terms v S p, variation_X_smul, map_add, map_pow, atZero_terms q,
    add_zero, map_zero] at e
  exact e

/-- Stationarity after adding a polynomial with parameter coefficients
determines the derivative before that change. -/
theorem variation_shift (v : σ → ℂ) (S : Matrix ι ι ℂ)
    (A B : Family σ ι) (p : Fin a → σ)
    (h : variation v S (A + terms (fun i => X (p i) : Fin a → MvPolynomial σ ℂ) B) = 0) :
    variation v S A = -terms (fun i => v (p i)) (atZero B) := by
  rw [map_add, variation_terms v S p] at h
  exact eq_neg_of_add_eq_zero_left h

variable (v : Param a b → ℂ) (S : Matrix (Cell (hookShape a b)) (Cell (hookShape a b)) ℂ)

local notation "X₀" => mat0 (hookShape a b) Dir.x
local notation "Y₀" => mat0 (hookShape a b) Dir.y

/-- Infinitesimal stationarity of the two original variables determines
the variations of the two nodal variables. -/
theorem nodal_variations (hx : variation v S (planeX a b) = 0)
    (hy : variation v S (planeY a b) = 0) :
    variation v S (generic a b).matX = -terms (changesOf v ∘ Sum.inl) Y₀ ∧
    variation v S (generic a b).matY = -terms (changesOf v ∘ Sum.inr) X₀ := by
  constructor
  · rw [← atZero_planeY]
    exact variation_shift v S (generic a b).matX (planeY a b)
      (fun j : Fin b => .inr (.inl j)) hx
  · rw [← atZero_matX]
    exact variation_shift v S (generic a b).matY (generic a b).matX
      (fun i : Fin a => .inr (.inr i)) hy

/-- The right side of `XY=UV I` has order at least two. -/
theorem mixed_stationary : variation v S ((generic a b).matX * (generic a b).matY) = 0 := by
  rw [Data.matX_mul_matY, mul_smul]
  change variation v S ((X (.inl (.inr (.inl ()))) : MvPolynomial (Param a b) ℂ) •
    ((X (.inl (.inr (.inr ()))) : MvPolynomial (Param a b) ℂ) • 1)) = 0
  rw [variation_X_smul, atZero_smul, MvPolynomial.eval_X, Pi.zero_apply, zero_smul, smul_zero]

/-- A zero embedded deformation determines all the parameters in (6)
and both polynomial changes, even for empty coefficient lists. -/
theorem stationary_zero (hx : variation v S (planeX a b) = 0)
    (hy : variation v S (planeY a b) = 0) : v = 0 := by
  obtain ⟨hX,hY⟩ := nodal_variations v S hx hy
  have hm := mixed_stationary v S
  rw [variation_mul, atZero_matX, atZero_matY, hX, hY, neg_mul, mul_neg,
    ← neg_add, neg_eq_zero] at hm
  obtain ⟨hc,hd⟩ := changes_zero _ _ hm
  rw [hc] at hX
  rw [hd] at hY
  simp only [terms, Pi.zero_apply, zero_smul, Finset.sum_const_zero, neg_zero] at hX hY
  have hp := variation_relation v S (generic a b).matX (generic a b).matY
    (fun i : Fin a => .inl (.inl (.inl i))) (fun j : Fin b => .inl (.inl (.inr j)))
    (.inl (.inr (.inl ()))) hX (generic a b).relationX
  have hq := variation_relation v S (generic a b).matY (generic a b).matX
    (fun j : Fin b => .inl (.inl (.inr j))) (fun i : Fin a => .inl (.inl (.inl i)))
    (.inl (.inr (.inr ()))) hY (generic a b).relationY
  rw [atZero_matX, atZero_matY] at hp hq
  obtain ⟨hp',hu⟩ := arm_zero _ _ hp
  obtain ⟨hq',hv⟩ := leg_zero _ _ hq
  funext k
  rcases k with (((i|j)|(_|_))|(j|i))
  · exact congrFun hp' i
  · exact congrFun hq' j
  · exact hu
  · exact hv
  · exact congrFun hc j
  · exact congrFun hd i

end SymFun.HookRibbon.Nodal
