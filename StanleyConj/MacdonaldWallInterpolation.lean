import StanleyConj.MacdonaldCrossingWall

/-!
# Interpolation from crossing stars

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §2, (4) and (6).
A finite algebraic argument works over an arbitrary field. Group all
factors which are independent of the crossing parameter into the face
coefficient. Every remaining monomial has at least one crossing variable.
The proof splits off two distinct poles at a time. It does not assume a
priori uniqueness of rational interpolation.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

variable {E K : Type} [DecidableEq E] [Field K]

/-- A geometric series with strictly positive amount, including its
factor η. Here t scales only the crossing block. -/
def series (η x t : K) := η * (t*x) / (1 - t*x)

/-- Split a product at two distinct poles, retaining the normalized
residue at each wall. -/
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

/-- A product of crossing variables on one nonempty face equals the sum
of the corresponding star terms. Distinctness is needed only within
the face under consideration. -/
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

/-- Box monomial when only the crossing set C is scaled. -/
def mon (C : Finset E) (v : E → K) (t : K) (e : E) :=
  if e ∈ C then t * v e else v e

/-- All terms containing a crossing box. This is η times F in the
normalization of §2 of the note. -/
def crossingSum (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (t : K) : K :=
  ∑ S ∈ A with (S ∩ C).Nonempty, f S * ∏ r ∈ S, series η (mon C v t r) 1

/-- Coefficient of one crossing variable in the forest polynomial,
evaluated at its wall. -/
def atWall (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (η : K) (v : E → K) (e : E) : K :=
  ∑ S ∈ A with e ∈ S, f S * ∏ r ∈ S.erase e, series η (mon C v (v e)⁻¹ r) 1

/-- Split into the crossing and constant parts of a face. -/
theorem face_split (S C : Finset E) (η : K) (v : E → K) (t : K) :
    ∏ r ∈ S, series η (mon C v t r) 1 =
      (∏ r ∈ S ∩ C, series η (v r) t) * ∏ r ∈ S \ C, series η (v r) 1 := by
  conv_lhs => rw [← prod_inter_mul_prod_sdiff S C]
  congr 1
  · exact prod_congr rfl fun r hr => by simp [series, mon, (mem_inter.mp hr).2]
  · exact prod_congr rfl fun r hr => by simp [mon, (mem_sdiff.mp hr).2]

/-- Recover the complete crossing part of a single face by evaluating
all its crossing stars. -/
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

/-- Interpolation from the normalized stars of any finite squarefree
polynomial. All crossing nodes must be distinct and nonzero, and the
evaluation parameter must avoid the indicated poles. -/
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
