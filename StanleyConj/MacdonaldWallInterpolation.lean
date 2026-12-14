import StanleyConj.MacdonaldCrossingWall

/-!
# Interpolation of a crossing sum from its crossing stars

This module proves that a finite sum over faces whose terms are products of geometric series
is determined by its values at the walls of the crossing boxes,
`MacdonaldFlow.Wall.Crossing.interpolation`. The proof is a partial-fraction identity over an
arbitrary field. It does not use uniqueness of rational interpolation or bounds at infinity.

**Objects.** Fix a field K, η ∈ K and a finite set E of boxes with values v : E → K. A subset
C ⊆ E of crossing boxes is scaled by a parameter t ∈ K, so that the monomial of a box e is
m_e(t) := t v_e if e ∈ C and m_e(t) := v_e otherwise (`MacdonaldFlow.Wall.Crossing.mon C v t e`).
Write x(m) := η m/(1 − m). The function `MacdonaldFlow.Wall.Crossing.series η a t` is
η t a/(1 − t a) = x(t a). For a family A of faces with coefficients f : Finset E → K, which
contain all factors independent of t:

* the crossing sum Σ_C(t) (`MacdonaldFlow.Wall.Crossing.crossingSum A C f η v t`) is the sum over
  the faces S ∈ A that contain a crossing box of f(S) ∏_{r ∈ S} x(m_r(t));
* the wall value R_e of a crossing box e (`MacdonaldFlow.Wall.Crossing.atWall A C f η v e`) is
  the sum over the faces S ∋ e of f(S) ∏_{r ∈ S ∖ {e}} x(m_r(1/v_e)). It is the coefficient of
  x(t v_e) at the wall t v_e = 1.

**Main result.** `MacdonaldFlow.Wall.Crossing.interpolation`: if the values v_e for e ∈ C are
nonzero and pairwise distinct and t v_e ≠ 1 for e ∈ C, then

  Σ_C(t) = ∑_{e ∈ C} x(t v_e) R_e.

The proof splits a product of two series at their two poles (`two_poles`) and extends this to
a face by induction (`face_expansion`).

**Sources.** Theorem 2, equation (4), in §2 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice`
(commit `b0e09dd`). There the crossing sum of the two-position board is
F(s) = ∑_{i,j} P_j Q_i x(s M_{ij}), where M_{ij} := Z_i X_j and P_j Q_i is the window product
at the crossing box (i, j). The note proves it by a pole and growth argument in s. Here the
interpolation is proved for any finite family of faces and coefficients. The identification of
the wall values with P_j Q_i uses the crossing wall formula of `MacdonaldCrossingWall`; see
`MacdonaldCrossingWindowSum`. On this branch the subsection "One integral triangulation" of
§3, "Wall restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md`
records the Lean result.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

variable {E K : Type} [DecidableEq E] [Field K]

/-- The geometric series η t a/(1 − t a) = x(t a) of a box with value a, where
x(m) := η m/(1 − m) and t scales the crossing block. It is the sum over positive amounts k of
η (t a)^k when that series converges. -/
def series (η x t : K) := η * (t*x) / (1 - t*x)

/-- Partial fractions at two poles. If a and b are nonzero and distinct and t a ≠ 1 and t b ≠ 1,
then x(t a) x(t b) = x(t a) x(b/a) + x(t b) x(a/b), where x(m) := η m/(1 − m). Each term on the
right has one pole in t, with the other factor evaluated at that pole. -/
theorem two_poles (η : K) {x y t : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (htx : t*x ≠ 1) (hty : t*y ≠ 1) :
    series η x t * series η y t =
      series η x t * series η y x⁻¹ + series η y t * series η x y⁻¹ := by
  have h1 := sub_ne_zero.mpr htx.symm
  have h2 := sub_ne_zero.mpr hty.symm
  have h3 := sub_ne_zero.mpr hxy
  have h4 := sub_ne_zero.mpr hxy.symm
  have eval (a b : K) (ha : a ≠ 0) :
      series η b a⁻¹ = η * b / (a-b) := by
    unfold series
    rw [← mul_div_mul_left _ _ ha]
    congr 1
    · rw [mul_left_comm, ← mul_assoc a, mul_inv_cancel₀ ha, one_mul]
    · rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [eval x y hx, eval y x hy]
  unfold series
  field_simp
  ring

/-- Partial fractions for a face. Let S be nonempty, let v be nonzero and injective on S, and let
t v_e ≠ 1 for e ∈ S. Then ∏_{e ∈ S} x(t v_e) = ∑_{e ∈ S} x(t v_e) ∏_{r ∈ S ∖ {e}} x(v_r/v_e).
Distinctness is needed only within S. -/
theorem face_expansion (η : K) (v : E → K) (S : Finset E) (hs : S.Nonempty)
    (hv : ∀ e ∈ S, v e ≠ 0) (hinj : Set.InjOn v ↑S)
    (t : K) (ht : ∀ e ∈ S, t * v e ≠ 1) :
    ∏ e ∈ S, series η (v e) t =
      ∑ e ∈ S, series η (v e) t * ∏ r ∈ S.erase e, series η (v r) (v e)⁻¹ := by
  induction S using Finset.induction_on generalizing t with
  | empty => simp at hs
  | @insert e S he ih =>
    by_cases h : S.Nonempty
    · have hv' : ∀ r ∈ S, v r ≠ 0 := fun r hr => hv r (mem_insert_of_mem hr)
      have he0 := hv e (mem_insert_self _ _)
      have hi : Set.InjOn v ↑S := hinj.mono (by exact_mod_cast subset_insert e S)
      have het := ht e (mem_insert_self _ _)
      have ht' : ∀ r ∈ S, t * v r ≠ 1 := fun r hr => ht r (mem_insert_of_mem hr)
      have hne (r : E) (hr : r ∈ S) : v e ≠ v r := by
        intro hvr
        exact he ((hinj (mem_insert_self _ _) (mem_insert_of_mem hr) hvr).symm ▸ hr)
      have hr' : ∀ r ∈ S, (v e)⁻¹ * v r ≠ 1 := by
        intro r hr eq
        apply hne r hr
        calc
          _ = v e * ((v e)⁻¹ * v r) := by rw [eq, mul_one]
          _ = v r := by rw [← mul_assoc, mul_inv_cancel₀ he0, one_mul]
      rw [prod_insert he, sum_insert he, erase_insert he,
        ih h hv' hi t ht', ih h hv' hi _ hr', mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r hr => ?_
      have her : e ≠ r := fun her => he (her.symm ▸ hr)
      rw [erase_insert_of_ne her, prod_insert (notMem_mono (erase_subset r S) he)]
      rw [← mul_assoc, two_poles η he0 (hv' r hr) (hne r hr) het (ht' r hr)]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

/-- The monomial m_e(t) of the box e when only the crossing set C is scaled by t: t v_e if e ∈ C
and v_e otherwise. -/
def mon (C : Finset E) (v : E → K) (t : K) (e : E) :=
  if e ∈ C then t * v e else v e

/-- The crossing sum Σ_C(t): the sum over the faces S ∈ A that contain a crossing box of
f(S) ∏_{r ∈ S} x(m_r(t)). In the normalization of §2 of the note `bdd_route_walls.md` this
is η times the crossing part F. -/
def crossingSum (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (t : K) : K :=
  ∑ S ∈ A with (S ∩ C).Nonempty, f S * ∏ r ∈ S, series η (mon C v t r) 1

/-- The value R_e at the wall of the crossing box e: the sum over the faces S ∈ A containing e of
f(S) ∏_{r ∈ S ∖ {e}} x(m_r(1/v_e)). It is the coefficient of x(t v_e) in the crossing sum at
the wall t v_e = 1. -/
def atWall (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (e : E) : K :=
  ∑ S ∈ A with e ∈ S, f S * ∏ r ∈ S.erase e, series η (mon C v (v e)⁻¹ r) 1

/-- For one face S, the product of the series of its monomials is the product over its crossing
boxes of x(t v_r) times the product over its other boxes of x(v_r). -/
theorem face_split (S C : Finset E) (η : K) (v : E → K) (t : K) :
    ∏ r ∈ S, series η (mon C v t r) 1 =
      (∏ r ∈ S ∩ C, series η (v r) t) * ∏ r ∈ S \ C, series η (v r) 1 := by
  conv_lhs => rw [← prod_inter_mul_prod_sdiff S C]
  congr 1
  · exact prod_congr rfl fun r hr => by simp [series, mon, (mem_inter.mp hr).2]
  · exact prod_congr rfl fun r hr => by simp [mon, (mem_sdiff.mp hr).2]

/-- Let S contain a crossing box, let v be nonzero and injective on C, and let t v_e ≠ 1 for
e ∈ C. Then ∏_{r ∈ S} x(m_r(t)) = ∑_{e ∈ S ∩ C} x(t v_e) ∏_{r ∈ S ∖ {e}} x(m_r(1/v_e)).
This applies `face_expansion` to the crossing boxes of S. -/
theorem face_stars (S C : Finset E) (η : K) (v : E → K) (t : K)
    (hs : (S ∩ C).Nonempty) (hv : ∀ e ∈ C, v e ≠ 0)
    (hinj : Set.InjOn v ↑C) (ht : ∀ e ∈ C, t * v e ≠ 1) :
    ∏ r ∈ S, series η (mon C v t r) 1 =
      ∑ e ∈ S ∩ C, series η (v e) t *
        ∏ r ∈ S.erase e, series η (mon C v (v e)⁻¹ r) 1 := by
  rw [face_split, face_expansion η v _ hs
    (fun e h => hv e (mem_inter.mp h).2) (hinj.mono (by exact_mod_cast inter_subset_right))
    t (fun e h => ht e (mem_inter.mp h).2), sum_mul]
  refine sum_congr rfl fun e he => ?_
  have hc := (mem_inter.mp he).2
  have h1 : S.erase e ∩ C = (S ∩ C).erase e := by ext; simp
  have h2 : S.erase e \ C = S \ C := by ext; simp; grind
  rw [face_split, h1, h2, mul_assoc]

/-- Interpolation from the crossing stars. Let v be nonzero and injective on the crossing set C,
and let t v_e ≠ 1 for e ∈ C. Then for any family A of faces and any coefficients f,
Σ_C(t) = ∑_{e ∈ C} x(t v_e) R_e, where R_e is the wall value at e. The proof sums `face_stars`
over the faces. -/
theorem interpolation (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (t : K) (hv : ∀ e ∈ C, v e ≠ 0)
    (hinj : Set.InjOn v ↑C) (ht : ∀ e ∈ C, t * v e ≠ 1) :
    crossingSum A C f η v t =
      ∑ e ∈ C, series η (v e) t * atWall A C f η v e := by
  unfold crossingSum atWall
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : (S ∩ C).Nonempty
  · rw [ite_eq_left hs, face_stars _ _ _ _ _ hs hv hinj ht, mul_sum, ← sum_filter]
    have he : C.filter (fun e => e ∈ S) = S ∩ C := by ext; simp [and_comm]
    rw [he]
    exact sum_congr rfl fun e _ => by ring
  · rw [ite_eq_right hs]
    symm
    refine sum_eq_zero fun e he => ite_eq_right ?_
    exact fun h => hs ⟨e, mem_inter.mpr ⟨h, he⟩⟩

end Crossing

end MacdonaldFlow.Wall
