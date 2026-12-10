import StanleyConj.Case2Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# The triple CASE2: the permutations of the coordinates that preserve the free pairs

For the triple CASE2 `((3,2,1), (2,2); (4,3,2,1))`, this file proves that a permutation of the 32
coordinates that maps adjacent pairs to adjacent pairs lies in the group `case2Group` of type `D_6`
(`case2_adjAut`). Here two coordinates are adjacent when their subsets differ in exactly two
elements. It is the upper bound in `monSymmSet_case2` (`Case2Weyl.lean`).

**Sources.**
* `geometric_weyl_group_lean_brief.md` (9 December 2026), "Route for monSymm ⊆ group", steps 2 to 4,
  with the finite facts (i) to (iii), called the brief in this file. It is in
  `stanley/hidden_structure_2/` of the worktree `blissful-wu-bcf352` of the repository, not in the
  main checkout.
* `positivity_notes.md` (`stanley/hidden_structure_2/`, main checkout), 58.10 of 9 December 2026
  (computed, not refereed). The proof has the form of `S6MonSymm.lean`, the case `C = 2` of
  `positivity_notes.md` 58.8.
* The results are ours and unpublished.

Two coordinates `m`, `m'` are adjacent when `case2Dist m m' = 2`, that is when their subsets differ
in exactly two elements.

* `distAut_of_adj`: a permutation of the coordinates that maps adjacent pairs to adjacent pairs
  preserves `case2Dist`.
* `mem_of_distAut`: a permutation that preserves `case2Dist` lies in `case2Group`.
* `case2_adjAut`: a permutation that maps adjacent pairs to adjacent pairs lies in `case2Group`.

The proof does not follow the stars of steps 3 and 4 of the brief literally. It composes the
permutation with elements of `case2Group` until it fixes `M 0 0` (subset `∅`) and the five
coordinates with the subsets `{0,1}, {0,2}, {0,3}, {0,4}, {0,5}`, and then uses that a coordinate
is determined by its distances to these six (finite facts by `decide`, over at most `32³` triples
of coordinates, and over explicit lists of at most 36 permutations of `Fin 6`; no search over all
permutations).
-/

open symmDiff

namespace UnionCorr

namespace Case2

/-! ## Finite facts on the distance -/

set_option maxRecDepth 100000 in
/-- Two coordinates are at distance `0` exactly when they are equal. -/
theorem case2Dist_eq_zero : ∀ m m' : Case2Coord, case2Dist m m' = 0 ↔ m = m' := by
  decide

set_option maxRecDepth 100000 in
theorem case2Dist_cases : ∀ m m' : Case2Coord, case2Dist m m' = 0 ∨ case2Dist m m' = 2 ∨
    case2Dist m m' = 4 ∨ case2Dist m m' = 6 := by
  decide

set_option maxRecDepth 100000 in
/-- Two coordinates at distance `4` have a common neighbour. -/
theorem case2Dist_four_nbr : ∀ m m' : Case2Coord, case2Dist m m' = 4 →
    ∃ k, case2Dist m k = 2 ∧ case2Dist k m' = 2 := by
  decide

set_option maxRecDepth 100000 in
/-- Two coordinates with a common neighbour are not at distance `6`. -/
theorem case2Dist_nbr_ne_six : ∀ m k m' : Case2Coord, case2Dist m k = 2 → case2Dist k m' = 2 →
    case2Dist m m' ≠ 6 := by
  decide

set_option maxRecDepth 100000 in
/-- A coordinate is determined by its distances to the coordinates with the subsets `∅`, `{0,1}`,
`{0,2}`, `{0,3}`, `{0,4}`, `{0,5}`. -/
theorem case2Dist_rigid : ∀ m m' : Case2Coord,
    case2Dist m (.M 0 0) = case2Dist m' (.M 0 0) → case2Dist m (.N 1 1) = case2Dist m' (.N 1 1) →
    case2Dist m (.N 2 1) = case2Dist m' (.N 2 1) → case2Dist m (.M 3 0) = case2Dist m' (.M 3 0) →
    case2Dist m (.M 2 0) = case2Dist m' (.M 2 0) → case2Dist m (.N 3 1) = case2Dist m' (.N 3 1) →
    m = m' := by
  decide

theorem case2Set_fixed : case2Set (.N 1 1) = {0, 1} ∧ case2Set (.N 2 1) = {0, 2} ∧
    case2Set (.M 3 0) = {0, 3} ∧ case2Set (.M 2 0) = {0, 4} ∧ case2Set (.N 3 1) = {0, 5} := by
  decide

/-- The permutations `swap 1 b * swap 0 a`: some of them maps a given 2-subset to `{0,1}`. -/
def permList1 : List (Equiv.Perm (Fin 6)) :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => Equiv.swap 1 b * Equiv.swap 0 a

/-- The permutations `swap 2 x` and `swap 2 x * swap 0 1`. -/
def permList2 : List (Equiv.Perm (Fin 6)) :=
  (List.finRange 6).flatMap fun x => [Equiv.swap 2 x, Equiv.swap 2 x * Equiv.swap 0 1]

/-- The permutations `swap k x`. -/
def permListK (k : Fin 6) : List (Equiv.Perm (Fin 6)) :=
  (List.finRange 6).map fun x => Equiv.swap k x

set_option maxRecDepth 100000 in
theorem case2_step1 : ∀ m : Case2Coord, case2Dist m (.M 0 0) = 2 →
    ∃ s ∈ permList1, (case2Set m).image s = case2Set (.N 1 1) := by
  decide

set_option maxRecDepth 100000 in
theorem case2_step2 : ∀ m : Case2Coord, case2Dist m (.M 0 0) = 2 → case2Dist m (.N 1 1) = 2 →
    ∃ s ∈ permList2, (case2Set (.N 1 1)).image s = case2Set (.N 1 1) ∧
      (case2Set m).image s = case2Set (.N 2 1) := by
  decide

set_option maxRecDepth 100000 in
/-- The neighbours `m` of `∅`, `{0,1}`, `{0,2}` with a neighbour `m'` of the same three: then `m` is
`{0,x}` (not `{1,2}`), and some `swap 3 x` maps it to `{0,3}`. -/
theorem case2_step3 : ∀ m m' : Case2Coord, case2Dist m (.M 0 0) = 2 → case2Dist m (.N 1 1) = 2 →
    case2Dist m (.N 2 1) = 2 → case2Dist m' (.M 0 0) = 2 → case2Dist m' (.N 1 1) = 2 →
    case2Dist m' (.N 2 1) = 2 → case2Dist m' m = 2 →
    ∃ s ∈ permListK 3, (case2Set (.N 1 1)).image s = case2Set (.N 1 1) ∧
      (case2Set (.N 2 1)).image s = case2Set (.N 2 1) ∧ (case2Set m).image s = case2Set (.M 3 0) := by
  decide

set_option maxRecDepth 100000 in
theorem case2_step4 : ∀ m : Case2Coord, case2Dist m (.M 0 0) = 2 → case2Dist m (.N 1 1) = 2 →
    case2Dist m (.N 2 1) = 2 → case2Dist m (.M 3 0) = 2 →
    ∃ s ∈ permListK 4, (case2Set (.N 1 1)).image s = case2Set (.N 1 1) ∧
      (case2Set (.N 2 1)).image s = case2Set (.N 2 1) ∧
      (case2Set (.M 3 0)).image s = case2Set (.M 3 0) ∧ (case2Set m).image s = case2Set (.M 2 0) := by
  decide

set_option maxRecDepth 100000 in
theorem case2_step5 : ∀ m : Case2Coord, case2Dist m (.M 0 0) = 2 → case2Dist m (.N 1 1) = 2 →
    case2Dist m (.N 2 1) = 2 → case2Dist m (.M 3 0) = 2 → case2Dist m (.M 2 0) = 2 →
    m = .N 3 1 := by
  decide

set_option maxRecDepth 100000 in
theorem case2Dist_fixed : case2Dist (.N 1 1) (.M 0 0) = 2 ∧ case2Dist (.N 2 1) (.M 0 0) = 2 ∧
    case2Dist (.N 2 1) (.N 1 1) = 2 ∧ case2Dist (.M 3 0) (.M 0 0) = 2 ∧
    case2Dist (.M 3 0) (.N 1 1) = 2 ∧ case2Dist (.M 3 0) (.N 2 1) = 2 ∧
    case2Dist (.M 2 0) (.M 0 0) = 2 ∧ case2Dist (.M 2 0) (.N 1 1) = 2 ∧
    case2Dist (.M 2 0) (.N 2 1) = 2 ∧ case2Dist (.M 2 0) (.M 3 0) = 2 ∧
    case2Dist (.N 3 1) (.M 0 0) = 2 ∧ case2Dist (.N 3 1) (.N 1 1) = 2 ∧
    case2Dist (.N 3 1) (.N 2 1) = 2 ∧ case2Dist (.N 3 1) (.M 3 0) = 2 ∧
    case2Dist (.N 3 1) (.M 2 0) = 2 := by
  decide

/-! ## Permutations that preserve the distance -/

/-- `f` preserves the distance of every pair of coordinates. -/
def DistAut (f : Equiv.Perm Case2Coord) : Prop := ∀ m m', case2Dist (f m) (f m') = case2Dist m m'

/-- The product of two permutations that preserve the distance preserves the distance. -/
theorem DistAut.mul {f g : Equiv.Perm Case2Coord} (hf : DistAut f) (hg : DistAut g) :
    DistAut (f * g) := by
  intro m m'
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, hg]

/-- The elements of `case2Group` preserve the distance. -/
theorem distAut_case2Elt (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    DistAut (case2Elt s J hJ) := by
  intro m m'
  rw [case2Dist, case2Dist, case2Set_case2Elt, case2Set_case2Elt, symmDiff_symmDiff_symmDiff_comm,
    symmDiff_self, Finset.bot_eq_empty, ← Finset.bot_eq_empty, symmDiff_bot,
    ← Finset.image_symmDiff _ _ s.injective, Finset.card_image_of_injective _ s.injective]

/-- If `g` and `g * f` lie in `case2Group`, then `f` lies in `case2Group`. -/
theorem mem_of_mul_mem {g f : Equiv.Perm Case2Coord} (hg : g ∈ case2Group)
    (h : g * f ∈ case2Group) : f ∈ case2Group :=
  (Subgroup.mul_mem_cancel_left case2Group hg).1 h

/-- `case2Elt s ∅` maps `m` to `m'` when `s` maps the subset of `m` to that of `m'`. -/
theorem case2Elt_empty_apply (s : Equiv.Perm (Fin 6)) {m m' : Case2Coord}
    (h : (case2Set m).image s = case2Set m') : case2Elt s ∅ even_card_empty m = m' := by
  apply case2Set_injective
  rw [case2Set_case2Elt, ← Finset.bot_eq_empty, symmDiff_bot, h]

theorem case2Elt_empty_M00 (s : Equiv.Perm (Fin 6)) :
    case2Elt s ∅ even_card_empty (.M 0 0) = .M 0 0 :=
  case2Elt_empty_apply s (by rw [case2Set_M00, Finset.image_empty])

/-! ## The reduction -/

theorem eq_one_of_fix5 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0)
    (h1 : f (.N 1 1) = .N 1 1) (h2 : f (.N 2 1) = .N 2 1) (h3 : f (.M 3 0) = .M 3 0)
    (h4 : f (.M 2 0) = .M 2 0) (h5 : f (.N 3 1) = .N 3 1) : f = 1 := by
  ext m
  show f m = m
  refine case2Dist_rigid (f m) m ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hf m (.M 0 0), h0]
  · rw [← hf m (.N 1 1), h1]
  · rw [← hf m (.N 2 1), h2]
  · rw [← hf m (.M 3 0), h3]
  · rw [← hf m (.M 2 0), h4]
  · rw [← hf m (.N 3 1), h5]

theorem mem_of_fix4 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0)
    (h1 : f (.N 1 1) = .N 1 1) (h2 : f (.N 2 1) = .N 2 1) (h3 : f (.M 3 0) = .M 3 0)
    (h4 : f (.M 2 0) = .M 2 0) : f ∈ case2Group := by
  obtain ⟨d1, -, -, -, -, -, -, -, -, -, d11, d12, d13, d14, d15⟩ := case2Dist_fixed
  have h5 : f (.N 3 1) = .N 3 1 := by
    apply case2_step5
    · rw [← h0, hf, d11]
    · rw [← h1, hf, d12]
    · rw [← h2, hf, d13]
    · rw [← h3, hf, d14]
    · rw [← h4, hf, d15]
  rw [eq_one_of_fix5 f hf h0 h1 h2 h3 h4 h5]
  exact one_mem _

/-- A permutation that preserves the distance and fixes the coordinates with the subsets `∅`,
`{0,1}`, `{0,2}`, `{0,3}` (`M 0 0`, `N 1 1`, `N 2 1`, `M 3 0`) lies in `case2Group`. -/
theorem mem_of_fix3 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0)
    (h1 : f (.N 1 1) = .N 1 1) (h2 : f (.N 2 1) = .N 2 1) (h3 : f (.M 3 0) = .M 3 0) :
    f ∈ case2Group := by
  obtain ⟨-, -, -, -, -, -, d7, d8, d9, d10, -, -, -, -, -⟩ := case2Dist_fixed
  obtain ⟨s, -, hs1, hs2, hs3, hs⟩ := case2_step4 (f (.M 2 0))
    (by rw [← h0, hf, d7]) (by rw [← h1, hf, d8]) (by rw [← h2, hf, d9]) (by rw [← h3, hf, d10])
  apply mem_of_mul_mem (case2Elt_mem s ∅ even_card_empty)
  apply mem_of_fix4 _ ((distAut_case2Elt _ _ _).mul hf)
  · rw [Equiv.Perm.mul_apply, h0, case2Elt_empty_M00]
  · rw [Equiv.Perm.mul_apply, h1, case2Elt_empty_apply s hs1]
  · rw [Equiv.Perm.mul_apply, h2, case2Elt_empty_apply s hs2]
  · rw [Equiv.Perm.mul_apply, h3, case2Elt_empty_apply s hs3]
  · rw [Equiv.Perm.mul_apply, case2Elt_empty_apply s hs]

/-- A permutation that preserves the distance and fixes the coordinates with the subsets `∅`,
`{0,1}`, `{0,2}` (`M 0 0`, `N 1 1`, `N 2 1`) lies in `case2Group`. -/
theorem mem_of_fix2 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0)
    (h1 : f (.N 1 1) = .N 1 1) (h2 : f (.N 2 1) = .N 2 1) : f ∈ case2Group := by
  obtain ⟨-, -, -, d4, d5, d6, d7, d8, d9, d10, -, -, -, -, -⟩ := case2Dist_fixed
  obtain ⟨s, -, hs1, hs2, hs⟩ := case2_step3 (f (.M 3 0)) (f (.M 2 0))
    (by rw [← h0, hf, d4]) (by rw [← h1, hf, d5]) (by rw [← h2, hf, d6])
    (by rw [← h0, hf, d7]) (by rw [← h1, hf, d8]) (by rw [← h2, hf, d9]) (by rw [hf, d10])
  apply mem_of_mul_mem (case2Elt_mem s ∅ even_card_empty)
  apply mem_of_fix3 _ ((distAut_case2Elt _ _ _).mul hf)
  · rw [Equiv.Perm.mul_apply, h0, case2Elt_empty_M00]
  · rw [Equiv.Perm.mul_apply, h1, case2Elt_empty_apply s hs1]
  · rw [Equiv.Perm.mul_apply, h2, case2Elt_empty_apply s hs2]
  · rw [Equiv.Perm.mul_apply, case2Elt_empty_apply s hs]

/-- A permutation that preserves the distance and fixes the coordinates with the subsets `∅` and
`{0,1}` (`M 0 0` and `N 1 1`) lies in `case2Group`. -/
theorem mem_of_fix1 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0)
    (h1 : f (.N 1 1) = .N 1 1) : f ∈ case2Group := by
  obtain ⟨-, d2, d3, -, -, -, -, -, -, -, -, -, -, -, -⟩ := case2Dist_fixed
  obtain ⟨s, -, hs1, hs⟩ := case2_step2 (f (.N 2 1)) (by rw [← h0, hf, d2])
    (by rw [← h1, hf, d3])
  apply mem_of_mul_mem (case2Elt_mem s ∅ even_card_empty)
  apply mem_of_fix2 _ ((distAut_case2Elt _ _ _).mul hf)
  · rw [Equiv.Perm.mul_apply, h0, case2Elt_empty_M00]
  · rw [Equiv.Perm.mul_apply, h1, case2Elt_empty_apply s hs1]
  · rw [Equiv.Perm.mul_apply, case2Elt_empty_apply s hs]

theorem mem_of_fix0 (f : Equiv.Perm Case2Coord) (hf : DistAut f) (h0 : f (.M 0 0) = .M 0 0) :
    f ∈ case2Group := by
  obtain ⟨d1, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := case2Dist_fixed
  obtain ⟨s, -, hs⟩ := case2_step1 (f (.N 1 1)) (by rw [← h0, hf, d1])
  apply mem_of_mul_mem (case2Elt_mem s ∅ even_card_empty)
  apply mem_of_fix1 _ ((distAut_case2Elt _ _ _).mul hf)
  · rw [Equiv.Perm.mul_apply, h0, case2Elt_empty_M00]
  · rw [Equiv.Perm.mul_apply, case2Elt_empty_apply s hs]

/-- **A permutation that preserves the distance lies in `case2Group`.** -/
theorem mem_of_distAut (f : Equiv.Perm Case2Coord) (hf : DistAut f) : f ∈ case2Group := by
  set J := case2Set (f (.M 0 0)) with hJdef
  have hJ : Even J.card := case2Set_even _
  apply mem_of_mul_mem (case2Elt_mem 1 J hJ)
  apply mem_of_fix0 _ ((distAut_case2Elt _ _ _).mul hf)
  apply case2Set_injective
  rw [Equiv.Perm.mul_apply, case2Set_case2Elt, ← hJdef, Equiv.Perm.coe_one, Finset.image_id,
    symmDiff_self, Finset.bot_eq_empty, case2Set_M00]

/-- A permutation that maps adjacent pairs to adjacent pairs also maps non-adjacent pairs to
non-adjacent pairs. -/
theorem adj_iff_of_adj (e : Equiv.Perm Case2Coord)
    (h : ∀ m m', case2Dist m m' = 2 → case2Dist (e m) (e m') = 2) (m m' : Case2Coord) :
    case2Dist m m' = 2 ↔ case2Dist (e m) (e m') = 2 := by
  have hpow : ∀ (n : ℕ) (m m' : Case2Coord), case2Dist m m' = 2 →
      case2Dist ((e ^ n) m) ((e ^ n) m') = 2 := by
    intro n
    induction n with
    | zero => intro m m' hh; simpa using hh
    | succ n ih =>
      intro m m' hh
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih _ _ (h _ _ hh)
  have hback : ∀ x, (e ^ (orderOf e - 1)) (e x) = x := by
    intro x
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
    rfl
  refine ⟨h m m', fun hh => ?_⟩
  have := hpow (orderOf e - 1) _ _ hh
  rwa [hback, hback] at this

/-- Distance `4` is preserved by a permutation that preserves adjacency in both directions. -/
theorem dist_four_of_adj (f : Equiv.Perm Case2Coord)
    (hf : ∀ m m', case2Dist m m' = 2 ↔ case2Dist (f m) (f m') = 2) (m m' : Case2Coord)
    (h : case2Dist m m' = 4) : case2Dist (f m) (f m') = 4 := by
  obtain ⟨k, hk1, hk2⟩ := case2Dist_four_nbr m m' h
  have h6 := case2Dist_nbr_ne_six _ _ _ ((hf m k).1 hk1) ((hf k m').1 hk2)
  have h2 : case2Dist (f m) (f m') ≠ 2 := fun h' => by
    have := (hf m m').2 h'
    omega
  have h0 : case2Dist (f m) (f m') ≠ 0 := fun h' => by
    have := (case2Dist_eq_zero m m').2 (f.injective ((case2Dist_eq_zero _ _).1 h'))
    omega
  rcases case2Dist_cases (f m) (f m') with h' | h' | h' | h' <;> omega

/-- **A permutation that maps adjacent pairs to adjacent pairs preserves the distance.** -/
theorem distAut_of_adj (e : Equiv.Perm Case2Coord)
    (h : ∀ m m', case2Dist m m' = 2 → case2Dist (e m) (e m') = 2) : DistAut e := by
  have hiff := adj_iff_of_adj e h
  have hiff' : ∀ m m', case2Dist m m' = 2 ↔ case2Dist (e⁻¹ m) (e⁻¹ m') = 2 := by
    intro m m'
    have := hiff (e⁻¹ m) (e⁻¹ m')
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  intro m m'
  have h0 : case2Dist m m' = 0 ↔ case2Dist (e m) (e m') = 0 := by
    rw [case2Dist_eq_zero, case2Dist_eq_zero, e.injective.eq_iff]
  have h4 : case2Dist m m' = 4 ↔ case2Dist (e m) (e m') = 4 := by
    refine ⟨dist_four_of_adj e hiff m m', fun hh => ?_⟩
    have := dist_four_of_adj e⁻¹ hiff' _ _ hh
    rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have h2 := hiff m m'
  rcases case2Dist_cases m m' with h' | h' | h' | h'
  · rw [h', h0.1 h']
  · rw [h', h2.1 h']
  · rw [h', h4.1 h']
  · rcases case2Dist_cases (e m) (e m') with h'' | h'' | h'' | h''
    · have := h0.2 h''
      omega
    · have := h2.2 h''
      omega
    · have := h4.2 h''
      omega
    · rw [h', h'']

/- Proof (source). The brief, "Route for monSymm ⊆ group", steps 2 to 4, in the variant of
`S6MonSymm.lean`. In TeX, with $d(S, S') := |S \,\Delta\, S'|$ on the 32 even subsets of
$\{0, \dots, 5\}$ and $S \sim S'$ when $d(S, S') = 2$.

Step 1 (`distAut_of_adj`). $e$ maps $\sim$ to $\sim$, and $e^{-1} = e^{N-1}$ for the order $N$ of
$e$, so $e$ preserves $\sim$ in both directions. The values of $d$ are $0, 2, 4, 6$, and $d = 0$
exactly on the diagonal. If $d(S, S') = 4$ there is $K$ with $S \sim K \sim S'$, and if
$S \sim K \sim S'$ then $d(S, S') \ne 6$. So $d(S, S') = 4$ implies $d(eS, eS') \notin \{0, 2, 6\}$,
and the same for $e^{-1}$. Hence $e$ preserves $d$.

Step 2 (`mem_of_distAut`). With $J := e(\varnothing)$, the element $S \mapsto S \,\Delta\, J$ of the
group composed with $e$ fixes $\varnothing$. Then $e(\{0,1\})$ is a 2-subset, and some
$s \in S_6$ maps it to $\{0,1\}$; compose with $S \mapsto s(S)$. Then $e(\{0,2\})$ is a 2-subset
meeting $\{0,1\}$ in one element, $\{u, x\}$ with $u \in \{0,1\}$, and $\mathrm{swap}(2,x)$ or
$\mathrm{swap}(2,x)\,\mathrm{swap}(0,1)$ fixes $\{0,1\}$ and maps it to $\{0,2\}$. Then
$e(\{0,3\})$ meets $\{0,1\}$ and $\{0,2\}$ in one element and has a common neighbour $e(\{0,4\})$
with the same property; this excludes $\{1,2\}$, so it is $\{0,x\}$ with $x \ge 3$, and
$\mathrm{swap}(3,x)$ maps it to $\{0,3\}$, fixing $\{0,1\}$, $\{0,2\}$. In the same way
$e(\{0,4\}) = \{0,x\}$ with $x \ge 4$, and $\mathrm{swap}(4,x)$. Then $e(\{0,5\})$ is the only
2-subset adjacent to $\{0,1\}, \dots, \{0,4\}$, namely $\{0,5\}$.

Step 3 (`eq_one_of_fix5`). An even subset is determined by its distances to $\varnothing$,
$\{0,1\}, \dots, \{0,5\}$, so a permutation that preserves $d$ and fixes these six is the identity.
The finite facts are checked by `decide` over the 32 coordinates. -/
/-- **The permutations of the coordinates that preserve the free pairs**
(`geometric_weyl_group_lean_brief.md`, "Route for monSymm ⊆ group", steps 2 to 4): a permutation
of the 32 coordinates that maps pairs whose subsets differ in exactly two elements to such pairs
lies in `case2Group`. -/
theorem case2_adjAut (e : Equiv.Perm Case2Coord)
    (h : ∀ m m', case2Dist m m' = 2 → case2Dist (e m) (e m') = 2) : e ∈ case2Group :=
  mem_of_distAut e (distAut_of_adj e h)

end Case2

end UnionCorr
