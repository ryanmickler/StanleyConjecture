import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.Perm.Sign

/-!
# The triple CASE2: the coordinates, their even subsets, and the group of type `D_6`

The triple CASE2 is `((3,2,1), (2,2); (4,3,2,1))`. This file defines the 32 coordinates of its
tangent cone modulo the vertex space (the entries of two `4 × 4` matrices `M`, `N`), their
labelling by the subsets of even size of a set of six elements, and the group `case2Group` of type
`D_6` that acts on them. The files `Case2Forms.lean`, `Case2Check.lean`, `Case2Graph.lean`,
`Case2Group.lean` and `Case2Weyl.lean` use them to prove that `case2Group` is the geometric Weyl
group at CASE2 (`monSymmSet_case2`).

**Sources.**
* `positivity_notes.md` (`stanley/hidden_structure_2/`, main checkout), 58.10 of 9 December 2026
  (computed, not refereed).
* `geometric_weyl_group_lean_brief.md` (9 December 2026), section "Instance 2: CASE2", called the
  brief in this file. It is in `stanley/hidden_structure_2/` of the worktree `blissful-wu-bcf352`
  of the repository, not in the main checkout.
* The results are ours and unpublished.

* `Case2Coord`: the 32 coordinates, the entries `M i j` and `N j k` (`i, j, k : Fin 4`) of two
  `4 × 4` matrices.
* `case2Set`: the even subset of `Fin 6` of a coordinate (the labelling of the brief, with the
  elements `1, …, 6` of the brief written `0, …, 5`). With `A_0 = ∅`, `A_1 = {3,4}`, `A_2 = {0,4}`,
  `A_3 = {0,3}` and `B_0 = ∅`, `B_1 = {2,5}`, `B_2 = {1,5}`, `B_3 = {1,2}`, the subset of `M i j` is
  `A_i ∪ B_j`, and the subset of `N j i` is its complement. `case2Set` is injective with image the
  32 subsets of even size.
* `case2Dist m m'`: the number of elements of `case2Set m ∆ case2Set m'`.
* `qpoly L`: the quadratic form `Σ c · X a · X b` of a list of terms `(c, a, b)`. The 67 forms
  (`case2Form`, in the generated file `Case2Data.lean`) are given this way.
* `case2Elt s J hJ`: for a permutation `s` of `Fin 6` and a subset `J` of even size, the
  permutation `e` of the coordinates with `case2Set (e m) = (case2Set m).image s ∆ J`.
* `case2Group`: the subgroup of these permutations, the Weyl group of type `D_6`. Its order,
  `2^5 · 6! = 23040`, is `case2Group_card` (`Case2Group.lean`).
-/

open MvPolynomial symmDiff

namespace UnionCorr

namespace Case2

/-- **The 32 coordinates at CASE2**: the entries `M i j` and `N j k` of two `4 × 4` matrices. -/
inductive Case2Coord
  | M (i j : Fin 4)
  | N (j k : Fin 4)
  deriving DecidableEq, Fintype, Repr

/-- The position of a coordinate in the data file `checks/case2_weyl_data.json`:
`M i j ↦ 4 i + j` and `N j k ↦ 16 + 4 j + k`. -/
def case2Idx : Case2Coord → ℕ
  | .M i j => 4 * i.val + j.val
  | .N j k => 16 + 4 * j.val + k.val

/-- The sets `A_0, …, A_3` of `geometric_weyl_group_lean_brief.md` (`∅, {4,5}, {1,5}, {1,4}`),
written in `Fin 6` (element `k` is `k - 1`). -/
def case2A : Fin 4 → Finset (Fin 6) := ![∅, {3, 4}, {0, 4}, {0, 3}]

/-- The sets `B_0, …, B_3` of `geometric_weyl_group_lean_brief.md` (`∅, {3,6}, {2,6}, {2,3}`),
written in `Fin 6` (element `k` is `k - 1`). -/
def case2B : Fin 4 → Finset (Fin 6) := ![∅, {2, 5}, {1, 5}, {1, 2}]

/-- **The even subset of a coordinate** (the labelling of `geometric_weyl_group_lean_brief.md`):
`A_i ∪ B_j` for `M i j`, and the complement of `A_i ∪ B_j` for `N j i`, with `A_i = case2A i` and
`B_j = case2B j`. -/
def case2Set : Case2Coord → Finset (Fin 6)
  | .M i j => case2A i ∪ case2B j
  | .N j i => (case2A i ∪ case2B j)ᶜ

/-- A term `(c, a, b)` of a quadratic form, meaning `c · X a · X b`. -/
abbrev QTerm (σ : Type*) := ℤ × σ × σ

/-- **The quadratic form of a list of terms**: `Σ_{(c, a, b) ∈ L} c · X a · X b`. -/
noncomputable def qpoly {σ : Type*} (L : List (QTerm σ)) : MvPolynomial σ ℂ :=
  (L.map fun t => C (t.1 : ℂ) * X t.2.1 * X t.2.2).sum

/-! ## The labelling by even subsets -/

set_option maxRecDepth 100000 in
/-- The subset `case2Set m` of every coordinate `m` has even size. -/
theorem case2Set_even : ∀ m : Case2Coord, Even (case2Set m).card := by
  decide

set_option maxRecDepth 100000 in
theorem case2Set_inj : ∀ m m' : Case2Coord, case2Set m = case2Set m' → m = m' := by
  decide

/-- Distinct coordinates have distinct subsets: the map `case2Set` from the 32 coordinates to the
subsets of `Fin 6` is injective. -/
theorem case2Set_injective : Function.Injective case2Set :=
  fun m m' h => case2Set_inj m m' h

set_option maxRecDepth 100000 in
/-- Every subset of `Fin 6` of even size is the subset `case2Set m` of some coordinate `m`. -/
theorem case2Set_surj : ∀ S : Finset (Fin 6), Even S.card → ∃ m, case2Set m = S := by
  decide

/-- The image of `case2Set` is the set of the subsets of even size. -/
theorem range_case2Set : Set.range case2Set = {S | Even S.card} := by
  ext S
  exact ⟨fun ⟨m, hm⟩ => hm ▸ case2Set_even m, fun hS => case2Set_surj S hS⟩

/-- The subset of the coordinate `M 0 0` is empty. -/
theorem case2Set_M00 : case2Set (.M 0 0) = ∅ := by
  decide

/-- **The distance of two coordinates**: the number of elements of `case2Set m ∆ case2Set m'`.
Two coordinates are adjacent in the graph of `geometric_weyl_group_lean_brief.md` (the 240 free
pairs) when it is `2`. -/
def case2Dist (m m' : Case2Coord) : ℕ := (case2Set m ∆ case2Set m').card

/-- The distance of two coordinates is symmetric: `case2Dist m m' = case2Dist m' m`. -/
theorem case2Dist_comm (m m' : Case2Coord) : case2Dist m m' = case2Dist m' m := by
  rw [case2Dist, case2Dist, symmDiff_comm]

/-! ## The maps `S ↦ s(S) ∆ J` -/

/-- The symmetric difference of two subsets of `Fin 6` of even size has even size. -/
theorem even_card_symmDiff {S T : Finset (Fin 6)} (hS : Even S.card) (hT : Even T.card) :
    Even (S ∆ T).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  have h3 : (S ∆ T).card = (S \ T).card + (T \ S).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Finset.inter_comm] at h2
  rw [h3]
  rw [Nat.even_iff] at hS hT ⊢
  omega

/-- The image of a subset of `Fin 6` of even size under a permutation `s` of `Fin 6` has even
size. -/
theorem even_card_image (s : Equiv.Perm (Fin 6)) {S : Finset (Fin 6)} (hS : Even S.card) :
    Even (S.image s).card := by
  rwa [Finset.card_image_of_injective _ s.injective]

theorem even_card_image_symmDiff (s : Equiv.Perm (Fin 6)) {S J : Finset (Fin 6)}
    (hS : Even S.card) (hJ : Even J.card) : Even (S.image s ∆ J).card :=
  even_card_symmDiff (even_card_image s hS) hJ

theorem image_perm_inv_image (s : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    (S.image s).image ⇑(s⁻¹) = S := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := S)]
  congr 1
  funext x
  simp

theorem image_perm_image_inv (s : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    (S.image ⇑(s⁻¹)).image s = S := by
  have := image_perm_inv_image s⁻¹ S
  rwa [inv_inv] at this

/-- The map `S ↦ s(S) ∆ J` of the subsets of even size, with inverse `S ↦ s⁻¹(S ∆ J)`. -/
def evenMap (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    {S : Finset (Fin 6) // Even S.card} ≃ {S : Finset (Fin 6) // Even S.card} where
  toFun S := ⟨S.1.image s ∆ J, even_card_image_symmDiff s S.2 hJ⟩
  invFun S := ⟨(S.1 ∆ J).image ⇑(s⁻¹), even_card_image (s⁻¹) (even_card_symmDiff S.2 hJ)⟩
  left_inv S := by
    apply Subtype.ext
    simp only
    rw [symmDiff_symmDiff_cancel_right, image_perm_inv_image]
  right_inv S := by
    apply Subtype.ext
    simp only
    rw [image_perm_image_inv, symmDiff_symmDiff_cancel_right]

/-- The coordinates as the subsets of even size. -/
noncomputable def case2Equiv : Case2Coord ≃ {S : Finset (Fin 6) // Even S.card} :=
  Equiv.ofBijective (fun m => ⟨case2Set m, case2Set_even m⟩)
    ⟨fun m m' h => case2Set_injective (congrArg Subtype.val h),
      fun S => by
        obtain ⟨m, hm⟩ := case2Set_surj S.1 S.2
        exact ⟨m, Subtype.ext hm⟩⟩

theorem case2Equiv_val (m : Case2Coord) : (case2Equiv m).1 = case2Set m := rfl

/-- **The element `(s, J)` of the group of type `D_6`**: the permutation `e` of the coordinates
with `case2Set (e m) = (case2Set m).image s ∆ J`, for a permutation `s` of `Fin 6` and a subset
`J` of even size. -/
noncomputable def case2Elt (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    Equiv.Perm Case2Coord :=
  (case2Equiv.trans (evenMap s J hJ)).trans case2Equiv.symm

/-- The permutation `case2Elt s J hJ` sends a coordinate with subset `S` to the coordinate with
subset `s(S) ∆ J`. -/
theorem case2Set_case2Elt (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card)
    (m : Case2Coord) : case2Set (case2Elt s J hJ m) = (case2Set m).image s ∆ J := by
  rw [← case2Equiv_val]
  simp only [case2Elt, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- A permutation is `case2Elt s J hJ` exactly when it maps every coordinate as `(s, J)` does. -/
theorem eq_case2Elt_iff {e : Equiv.Perm Case2Coord} {s : Equiv.Perm (Fin 6)} {J : Finset (Fin 6)}
    {hJ : Even J.card} : e = case2Elt s J hJ ↔ ∀ m, case2Set (e m) = (case2Set m).image s ∆ J := by
  constructor
  · rintro rfl m
    exact case2Set_case2Elt s J hJ m
  · intro h
    ext m
    exact case2Set_injective ((h m).trans (case2Set_case2Elt s J hJ m).symm)

/-- Equal pairs `(s, J) = (s', J')` give the same permutation `case2Elt`, whatever the proofs of
evenness. -/
theorem case2Elt_congr {s s' : Equiv.Perm (Fin 6)} {J J' : Finset (Fin 6)} {hJ : Even J.card}
    {hJ' : Even J'.card} (hs : s = s') (hJJ : J = J') : case2Elt s J hJ = case2Elt s' J' hJ' := by
  subst hs hJJ
  rfl

/-- **The composition law**: `(s, J) · (t, K) = (s t, s(K) ∆ J)`. -/
theorem case2Elt_mul (s t : Equiv.Perm (Fin 6)) (J K : Finset (Fin 6)) (hJ : Even J.card)
    (hK : Even K.card) :
    case2Elt s J hJ * case2Elt t K hK =
      case2Elt (s * t) (K.image s ∆ J) (even_card_image_symmDiff s hK hJ) := by
  rw [eq_case2Elt_iff]
  intro m
  rw [Equiv.Perm.mul_apply, case2Set_case2Elt, case2Set_case2Elt,
    Finset.image_symmDiff _ _ s.injective, Finset.image_image, symmDiff_assoc,
    Equiv.Perm.coe_mul]

/-- The empty subset of `Fin 6` has even size. -/
theorem even_card_empty : Even (∅ : Finset (Fin 6)).card := by
  rw [Finset.card_empty]
  exact ⟨0, rfl⟩

/-- The pair `(1, ∅)` gives the identity permutation of the coordinates. -/
theorem case2Elt_one : case2Elt 1 ∅ even_card_empty = 1 := by
  symm
  rw [eq_case2Elt_iff]
  intro m
  rw [← Finset.bot_eq_empty, symmDiff_bot, Equiv.Perm.one_apply, Equiv.Perm.coe_one,
    Finset.image_id]

/-- **The inverse**: `(s, J)⁻¹ = (s⁻¹, s⁻¹(J))`. -/
theorem case2Elt_inv (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    (case2Elt s J hJ)⁻¹ = case2Elt s⁻¹ (J.image ⇑(s⁻¹)) (even_card_image (s⁻¹) hJ) := by
  symm
  rw [← mul_eq_one_iff_eq_inv, case2Elt_mul, ← case2Elt_one]
  apply case2Elt_congr (inv_mul_cancel s)
  rw [symmDiff_self, Finset.bot_eq_empty]

/-- **The geometric Weyl group at CASE2, as a group of permutations of the coordinates**: the
permutations `case2Elt s J hJ`, that is `S ↦ s(S) ∆ J` on the even subsets, for `s` a permutation
of `Fin 6` and `J` of even size. It is the Weyl group of type `D_6` (`positivity_notes.md` 58.10
(ii), `geometric_weyl_group_lean_brief.md`). -/
noncomputable def case2Group : Subgroup (Equiv.Perm Case2Coord) where
  carrier := {e | ∃ s J, ∃ hJ : Even J.card, case2Elt s J hJ = e}
  mul_mem' := by
    rintro _ _ ⟨s, J, hJ, rfl⟩ ⟨t, K, hK, rfl⟩
    exact ⟨_, _, _, (case2Elt_mul s t J K hJ hK).symm⟩
  one_mem' := ⟨1, ∅, even_card_empty, case2Elt_one⟩
  inv_mem' := by
    rintro _ ⟨s, J, hJ, rfl⟩
    exact ⟨_, _, _, (case2Elt_inv s J hJ).symm⟩

/-- Every permutation `case2Elt s J hJ` lies in `case2Group`. -/
theorem case2Elt_mem (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    case2Elt s J hJ ∈ case2Group :=
  ⟨s, J, hJ, rfl⟩

/-- Membership in `case2Group` without the evenness of `J`: it follows, since `J` is the subset
of the image of `M 0 0`. -/
theorem mem_case2Group_iff {e : Equiv.Perm Case2Coord} :
    e ∈ case2Group ↔ ∃ (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)),
      ∀ m, case2Set (e m) = (case2Set m).image s ∆ J := by
  constructor
  · rintro ⟨s, J, hJ, rfl⟩
    exact ⟨s, J, case2Set_case2Elt s J hJ⟩
  · rintro ⟨s, J, h⟩
    have hJ : Even J.card := by
      have h0 := h (.M 0 0)
      rw [case2Set_M00, Finset.image_empty, ← Finset.bot_eq_empty, bot_symmDiff] at h0
      rw [← h0]
      exact case2Set_even _
    exact ⟨s, J, hJ, (eq_case2Elt_iff.2 h).symm⟩

end Case2

end UnionCorr
