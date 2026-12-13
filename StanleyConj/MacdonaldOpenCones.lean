import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational evaluation of integral open cones

The open cones in *The kernel on each open face of a route triangulation*,
`6a0db2d:notes/bdd_route_faces.md`, §1, use positive integer amounts.
Here the ambient lattice is any additive group. A finite difference in
a primitive ray removes its geometric series. Iterating over the available
rays gives a single linear functional evaluating all the cones at once.
This justifies summing disjoint open chambers over an arbitrary field
without convergence assumptions.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Cone

variable {E M K : Type} [DecidableEq E] [Fintype E] [AddCommGroup M] [Field K]

/-- Rays used with positive amounts. -/
def live (a : E → ℕ) := univ.filter fun e => a e ≠ 0

omit [DecidableEq E] in
/-- A ray is used precisely when its amount is nonzero. -/
@[simp] theorem mem_live {a : E → ℕ} {e : E} : e ∈ live a ↔ a e ≠ 0 := by
  simp [live]

/-- Adding one unit along e inserts e in the support. -/
theorem live_add (a : E → ℕ) (e : E) :
    live (a + Pi.single e 1) = insert e (live a) := by
  ext i
  by_cases h : i = e
  · subst i
    simp
  · simp [h, Pi.single_eq_of_ne]

/-- The image of one unit of flow. -/
def ray (D : (E → ℕ) →+ M) (e : E) : M := D (Pi.single e 1)

/-- Uniqueness of integral coordinates for the generators in S. -/
def Independent (D : (E → ℕ) →+ M) (S : Finset E) : Prop :=
  ∀ a b, live a ⊆ S → live b ⊆ S → D a = D b → a = b

/-- Membership in the open cone with positive integral coordinates. -/
def Member (D : (E → ℕ) →+ M) (S : Finset E) (m : M) : Prop :=
  ∃ a, live a = S ∧ D a = m

open Classical in
/-- Indicator of this open cone, with values in the coefficient field. -/
def cell (D : (E → ℕ) →+ M) (S : Finset E) : M → K :=
  fun m => if Member D S m then 1 else 0

omit [DecidableEq E] in
/-- The empty open face consists of the origin. -/
theorem member_empty (D : (E → ℕ) →+ M) (m : M) :
    Member D ∅ m ↔ m = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hz : a = 0 := by
      ext i
      by_contra h
      have hi : i ∈ live a := mem_live.mpr h
      simp [ha] at hi
    rw [hz, map_zero]
  · rintro rfl
    exact ⟨0, by simp [live], map_zero _⟩

/-- Subtracting one unit of a used ray either leaves the support unchanged
or removes just that ray. -/
theorem member_step (D : (E → ℕ) →+ M) {S : Finset E} {e : E} (he : e ∈ S) (m : M) :
    Member D S m ↔ Member D S (m - ray D e) ∨ Member D (S.erase e) (m - ray D e) := by
  have step (a : E → ℕ) : D (a + Pi.single e 1) = m ↔ D a = m - ray D e := by
    rw [map_add, eq_sub_iff_add_eq, ray]
  constructor
  · rintro ⟨a, ha, hm⟩
    have hi : a e ≠ 0 := mem_live.mp (ha.symm ▸ he)
    let b := a - Pi.single e 1
    have hb : b + Pi.single e 1 = a := by
      ext i
      by_cases hh : i = e
      · subst i
        simp [b, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [b, hh]
    have hd := (step b).mp (by rw [hb, hm])
    have hs : insert e (live b) = S := by rw [← live_add, hb, ha]
    by_cases h : e ∈ live b
    · exact Or.inl ⟨b, by rwa [insert_eq_of_mem h] at hs, hd⟩
    · exact Or.inr ⟨b, by rw [← hs, erase_insert h], hd⟩
  · rintro (⟨a, ha, hm⟩ | ⟨a, ha, hm⟩)
    · exact ⟨a + Pi.single e 1, by rw [live_add, ha, insert_eq_of_mem he], (step a).mpr hm⟩
    · exact ⟨a + Pi.single e 1, by rw [live_add, ha, insert_erase he], (step a).mpr hm⟩

/-- Translation of lattice functions by a lattice element. -/
def shift (m : M) : (M → K) →ₗ[K] (M → K) where
  toFun f := fun t => f (t - m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation along successive vectors adds the vectors. -/
theorem shift_add (m n : M) (f : M → K) :
    shift m (shift n f) = shift (m+n) f := by
  funext t
  change f (t - m - n) = f (t - (m+n))
  rw [sub_add_eq_sub_sub]

/-- The finite difference identity for open cones with unique lattice
coordinates. It removes exactly one geometric denominator. -/
theorem cell_sub (D : (E → ℕ) →+ M) {S : Finset E} {e : E} (he : e ∈ S)
    (hi : Independent D S) :
    cell D S - shift (ray D e) (cell D S) =
      shift (ray D e) (cell D (S.erase e) : M → K) := by
  classical
  funext m
  have hdis : ¬ (Member D S (m - ray D e) ∧ Member D (S.erase e) (m - ray D e)) := by
    rintro ⟨⟨a, ha, hma⟩, b, hb, hmb⟩
    have eq := hi a b (by rw [ha]) (by rw [hb]; exact erase_subset _ _) (hma.trans hmb.symm)
    rw [eq, hb] at ha
    exact notMem_erase e S (ha.symm ▸ he)
  change (cell D S m : K) - cell D S (m - ray D e) = cell D (S.erase e) (m - ray D e)
  unfold cell
  rw [member_step D he m]
  by_cases ha : Member D S (m - ray D e)
  · have hb : ¬ Member D (S.erase e) (m - ray D e) := fun hb => hdis ⟨ha,hb⟩
    simp [ha, hb]
  · simp [ha]

omit [DecidableEq E] in
/-- Extend evaluation of finite point masses to a linear functional.
Its values on infinite supports are irrelevant at this stage. -/
theorem point_eval (D : (E → ℕ) →+ M) (χ : M → K) :
    ∃ L : (M → K) →ₗ[K] K, ∀ m, L (shift m (cell D ∅)) = χ m := by
  classical
  let f : (M →₀ K) →ₗ[K] M → K := Finsupp.lcoeFun
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Finsupp.ext (congrFun h)))
  refine ⟨(Finsupp.linearCombination K χ).comp g, fun m => ?_⟩
  have hv : shift m (cell D ∅) = f (Finsupp.single m 1) := by
    ext t
    change cell D ∅ (t-m) = Finsupp.single m (1 : K) t
    simp [cell, member_empty, sub_eq_zero, Finsupp.single_apply, eq_comm]
  rw [hv, LinearMap.comp_apply, ← LinearMap.comp_apply g f, hg, LinearMap.id_apply,
    Finsupp.linearCombination_single, one_smul]

/-- For a finite set of rays a single linear functional evaluates the
geometric series on every independent subset and every translate. -/
theorem exists_evaluator (D : (E → ℕ) →+ M) (χ : M → K)
    (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (T : Finset E) (hne : ∀ e ∈ T, χ (ray D e) ≠ 1) :
    ∃ L : (M → K) →ₗ[K] K, ∀ S ⊆ T, Independent D S → ∀ m,
      L (shift m (cell D S)) = χ m * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL⟩ := point_eval D χ
    refine ⟨L, fun S hS _ m => ?_⟩
    rw [subset_empty.mp hS, prod_empty, mul_one, hL]
  | @insert e T he ih =>
    obtain ⟨L, hL⟩ := ih fun r hr => hne r (mem_insert_of_mem hr)
    let v := ray D e
    have hn : 1 - χ v ≠ 0 := sub_ne_zero.mpr (hne e (mem_insert_self e T)).symm
    let L' : (M → K) →ₗ[K] K := (1 - χ v)⁻¹ • (L - L.comp (shift v))
    have hval (S : Finset E) (m : M) :
        L' (shift m (cell D S)) =
          (1 - χ v)⁻¹ * (L (shift m (cell D S)) - L (shift (m+v) (cell D S))) := by
      simp [L', shift_add, add_comm v]
    refine ⟨L', fun S hS hi m => ?_⟩
    rw [hval]
    by_cases h : e ∈ S
    · have hs : S.erase e ⊆ T := by
        intro i hi'
        exact (mem_insert.mp (hS (mem_erase.mp hi').2)).resolve_left (mem_erase.mp hi').1
      have hind : Independent D (S.erase e) :=
        fun a b ha hb => hi a b (ha.trans (erase_subset _ _)) (hb.trans (erase_subset _ _))
      rw [← map_sub, ← shift_add, ← map_sub, cell_sub D h hi, shift_add, hL _ hs hind,
        hmul, ← prod_erase_mul S _ h]
      change (1 - χ v)⁻¹ * (χ m * χ v * _) = χ m * (_ * (χ v / (1 - χ v)))
      rw [div_eq_mul_inv]
      simp only [div_eq_mul_inv]
      ac_rfl
    · have hs : S ⊆ T := by
        intro i hi'
        exact (mem_insert.mp (hS hi')).resolve_left (fun h' => h (h' ▸ hi'))
      rw [hL S hs hi, hL S hs hi, hmul]
      field_simp

/-- A finite weighted identity of integral open cells implies the same
identity for their rational functions, at every character away from the poles. -/
theorem eval_identity (D : (E → ℕ) →+ M) (χ : M → K) (hzero : χ 0 = 1)
    (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (hne : ∀ e, χ (ray D e) ≠ 1)
    (A B : Finset (Finset E)) (f g : Finset E → K)
    (hA : ∀ S ∈ A, Independent D S) (hB : ∀ S ∈ B, Independent D S)
    (he : ∀ m, ∑ S ∈ A, f S * cell D S m = ∑ S ∈ B, g S * cell D S m) :
    ∑ S ∈ A, f S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) =
    ∑ S ∈ B, g S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
  obtain ⟨L, hL⟩ := exists_evaluator D χ hmul univ fun e _ => hne e
  have ev (S : Finset E) (hi : Independent D S) :
      L (cell D S) = ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
    have h0 : shift (0 : M) (cell D S : M → K) = cell D S := by
      ext m
      change cell D S (m-0) = (cell D S m : K)
      rw [sub_zero]
    simpa only [h0, hzero, one_mul] using hL S (subset_univ _) hi 0
  have h : ∑ S ∈ A, f S • (cell D S : M → K) = ∑ S ∈ B, g S • (cell D S : M → K) := by
    ext m
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul] using he m
  have eq := congrArg L h
  simp only [map_sum, map_smul, smul_eq_mul] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · exact sum_congr rfl fun S hS => by rw [ev S (hA S hS)]
  · exact sum_congr rfl fun S hS => by rw [ev S (hB S hS)]

end Cone

end MacdonaldFlow.Wall
