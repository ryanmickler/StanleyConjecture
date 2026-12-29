import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Recovering integral edge values from vertex balances

For a finite directed graph with injective incidence map over the rationals,
each edge value is the sum of the vertex balances on one side of a cut.
A rational left inverse supplies a potential. Its level set separates the
chosen edge and no other edge. The same cut works for all right-hand sides.

The intended application is to the edge increments of a hive after removing
the diagonals of a collection of disjoint pairs of unit triangles. This
module proves the linear algebra independently of that geometric reduction.
-/

open Finset

namespace Hive

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

/-- Let `D` have one positive and one negative endpoint per column. If `D`
is injective over the rationals, every edge is the only edge crossing some
cut, oriented toward the selected side. Summing the balances there recovers
the edge coordinate for every rational assignment. -/
theorem exists_cut_of_injective_incidence (head tail : E → V)
    (D : (E → ℚ) →ₗ[ℚ] (V → ℚ))
    (hD : ∀ (i : E) (r : ℚ), D (Pi.single i r) =
      Pi.single (head i) r - Pi.single (tail i) r)
    (hinj : Function.Injective D) (e : E) :
    ∃ S : Finset V, ∀ x : E → ℚ, ∑ v ∈ S, D x v = x e := by
  obtain ⟨L, hL⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let p := fun v => L (Pi.single v 1) e
  have hp (i : E) : p (head i) - p (tail i) = if e = i then 1 else 0 := by
    have h := LinearMap.congr_fun hL (Pi.single i 1)
    rw [LinearMap.comp_apply, hD, map_sub, LinearMap.id_apply] at h
    simpa only [p, Pi.sub_apply, Pi.single_apply] using congrFun h e
  let S := univ.filter (fun v => p v = p (head e))
  have hsingle (v : V) (r : ℚ) :
      ∑ w ∈ S, (Pi.single v r : V → ℚ) w = if v ∈ S then r else 0 := by
    simp [Pi.single_apply]
  have hcol (i : E) (r : ℚ) : ∑ v ∈ S, D (Pi.single i r) v =
      if i = e then r else 0 := by
    rw [hD]
    simp only [Pi.sub_apply, sum_sub_distrib, hsingle]
    by_cases he : i = e
    · subst i
      have hne : p (tail e) ≠ p (head e) := by
        have h := hp e
        simp only [↓reduceIte] at h
        linarith
      simp [S, hne]
    · have heq : p (head i) = p (tail i) := sub_eq_zero.mp (by simpa [Ne.symm he] using hp i)
      simp [S, he, heq]
  refine ⟨S, fun x => ?_⟩
  calc
    ∑ v ∈ S, D x v = ∑ v ∈ S, D (∑ i, Pi.single i (x i)) v := by
      rw [Finset.univ_sum_single]
    _ = ∑ i, ∑ v ∈ S, D (Pi.single i (x i)) v := by
      simp only [map_sum, Finset.sum_apply]
      rw [sum_comm]
    _ = x e := by simp [hcol]

/-- Integral balances force integral edge values whenever the rational incidence
map is injective. The cut formula does not require a positivity assumption. -/
theorem integral_of_injective_incidence (head tail : E → V)
    (D : (E → ℚ) →ₗ[ℚ] (V → ℚ))
    (hD : ∀ (i : E) (r : ℚ), D (Pi.single i r) =
      Pi.single (head i) r - Pi.single (tail i) r)
    (hinj : Function.Injective D) (x : E → ℚ)
    (hx : ∀ v, ∃ z : ℤ, D x v = z) (e : E) :
    ∃ z : ℤ, x e = z := by
  obtain ⟨S, hS⟩ := exists_cut_of_injective_incidence head tail D hD hinj e
  choose z hz using hx
  exact ⟨∑ v ∈ S, z v, by rw [← hS x, Int.cast_sum]; exact sum_congr rfl (fun v _ => hz v)⟩

end Hive
