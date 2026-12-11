import StanleyConj.GenStanleySumsObs
import StanleyConj.Case2Invariance
import StanleyConj.Case2GeometricWeyl
import StanleyConj.MacStanleySums

/-!
# Observations on the Stanley sums of chambers at CASE2

The triple CASE2 is `((3,2,1), (2,2); (4,3,2,1))`, with `N = 10` and `c_T = 2`. This file states,
as `def … : Prop`, what was computed about the Stanley sums of the chambers of `case2Ideal`,
the explicit quadratic model at CASE2. Its identification with the reduced tangent cone of
the triple is not formalized. This file proves the WSG of the model and hypotheses of (O3)–(O5) of
`GenStanleySumsObs.lean` that are finite checks at CASE2. The general definitions (frame, chamber,
Stanley expansion, box sums) are in `GenStanleySums.lean` and `GenStanleySumsObs.lean`.

**Sources.** The first two are in the worktree `blissful-wu-bcf352`, directory
`stanley/hidden_structure_2/`, not in the main checkout.
* `chamber_sums_observations_lean_brief.md` (9 December 2026, version with (C4′) and the corrected
  status list), Part 3, (C1)–(C5), and "Not general", called the brief in this file.
* `case2_stanley_sums_note.md` (version of 9 December 2026), Section 1.4
  (the table) and Section 3 (CASE2: the frame, the hypotheses, the computations), called the note in
  this file.
* The data file `code/chamber_fan_case2_walk.json` (uncommitted, 3 MB), keys `names`, `subsets`,
  `upper`, `complete`, `orbits[i].weightN`, `orbits[i].cycle`.
* The statements are ours and unpublished.

**The frame.** `σ = Case2Coord`, `I = case2Ideal`, `δ = case2Compl` (it sends the coordinate of an
even subset `S` to the coordinate of its complement: `M i j ↔ N j i`), and `upper = case2Upper`,
the 16 coordinates marked `true` in key `upper`. The data file numbers the coordinates `0, …, 31`
in the order of key `names`, which is the order of `case2Idx` (`case2CoordList_idx`), and its key
`subsets` (elements `1, …, 6`, written here `0, …, 5`) agrees with `case2Set`
(`case2CoordList_set`).

**The data are parameters** (`Case2WalkData`): the 250 weights (key `orbits[i].weightN`) and the
250 Stanley expansions (key `orbits[i].cycle`). The statements about the data are `def … : Prop`
with a parameter `D : Case2WalkData`; they are the claims for the instance of `D` that a generator
would write from the data file.

**Proved here** (checks of the definitions and of hypotheses of (O3)–(O5) at CASE2):
`case2Set_case2Compl`, `mem_case2Upper`, `case2UpperList_idx`, `case2CoordList_idx`,
`case2CoordList_set`, `frameSymmCase2`, `case2ContainsScalings`, `case2Specialization`, (b) `case2Duality` from
(I4) `case2ClassInvariance`, and `case2_dualMap_eq` (the substitution of (b) at CASE2 is the
canonical involution `dualMap` with `v(κ) = 1`, `v(e_i) = 0`, `d = 1`).

**Not proved here** (`def … : Prop`): (a) `Case2Separates` (by hand, the note, Section 3.2),
(C1) `Case2Orbits`, `Case2WalkIncomplete`; (C2) `Case2Checked`, `Case2ClassOfOrbits`; (C3)
`Case2AllChambers`; (C4) `Case2Shape`, `Case2DistValuesOccur`; (C4′) `Case2AttractingOrbit`;
"Not general" `Case2TwoLargest`, `Case2AttractingOtherOrbit`; (C5) `Case2NoMac`,
`Case2WideCounts`.
-/

open MvPolynomial symmDiff

namespace UnionCorr

namespace Case2

open FrameSums

/-! ## The frame -/

/-- **The complement map** `M i j ↔ N j i`: it sends the coordinate of the even subset `S` to the
coordinate of `Sᶜ` (`case2Set_case2Compl`). -/
def case2Compl : Case2Coord → Case2Coord
  | .M i j => .N j i
  | .N j i => .M i j

theorem case2Compl_case2Compl (m : Case2Coord) : case2Compl (case2Compl m) = m := by
  cases m <;> rfl

/-- The complement map sends the coordinate of `S` to the coordinate of `Sᶜ` (checked here). -/
theorem case2Set_case2Compl (m : Case2Coord) : case2Set (case2Compl m) = (case2Set m)ᶜ := by
  cases m with
  | M i j => rfl
  | N j i =>
    show case2A i ∪ case2B j = ((case2A i ∪ case2B j)ᶜ)ᶜ
    exact (compl_compl _).symm

theorem case2Compl_ne (m : Case2Coord) : case2Compl m ≠ m := by
  cases m <;> simp [case2Compl]

/-- The complement map as a permutation. -/
def case2ComplPerm : Equiv.Perm Case2Coord where
  toFun := case2Compl
  invFun := case2Compl
  left_inv := case2Compl_case2Compl
  right_inv := case2Compl_case2Compl

/-- **The upper coordinates** `u_b` of the 16 boxes (key `upper` of the data file: the coordinates
marked `true`, in the order of key `names`). -/
def case2UpperList : List Case2Coord :=
  [.M 0 0, .M 0 1, .M 0 2, .M 0 3, .M 1 0, .M 2 0, .M 2 3, .M 3 0, .M 3 3, .N 1 1, .N 1 2, .N 1 3,
    .N 2 1, .N 2 2, .N 2 3, .N 3 1]

def case2Upper : Finset Case2Coord := case2UpperList.toFinset

/-- The upper coordinates are the entries `0, 1, 2, 3, 4, 8, 11, 12, 15, 21, 22, 23, 25, 26, 27, 29`
of the data file (checked here). -/
theorem case2UpperList_idx :
    case2UpperList.map case2Idx = [0, 1, 2, 3, 4, 8, 11, 12, 15, 21, 22, 23, 25, 26, 27, 29] := by
  decide

/-- Each box has exactly one upper coordinate (checked here). -/
theorem mem_case2Upper : ∀ k, k ∈ case2Upper ↔ case2Compl k ∉ case2Upper := by
  decide

/-- **The frame at CASE2**: `δ = case2Compl` and `upper = case2Upper`, with 16 boxes.

The coordinates `M i j`, `N j k` are not weight vectors of the torus of the plane. The frame of the
triple, in which the weights are `U_b` and `-L_b`, is the image of these coordinates under an
element of the geometric symmetry group that conjugates the torus `H` of rank 7 to the maximal
torus containing the torus of the plane (`case2_stanley_sums_note.md`, Section 3.1;
`positivity_notes.md` 58.10 and 28.2). That element preserves the cone, so the statements of this
file are about the 32 coordinates with the weights `case2Wt`. -/
def case2Frame : Frame Case2Coord :=
  ⟨case2ComplPerm, case2Compl_case2Compl, case2Compl_ne, case2Upper, mem_case2Upper⟩

private theorem image_compl_symmDiff (s : Equiv.Perm (Fin 6)) (S J : Finset (Fin 6)) :
    Sᶜ.image s ∆ J = (S.image s ∆ J)ᶜ := by
  change Sᶜ.image s.toEmbedding ∆ J = (S.image s.toEmbedding ∆ J)ᶜ
  rw [← Finset.map_eq_image, ← Finset.map_eq_image]
  ext k
  simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_map_equiv]
  tauto

/-- The type-`D_6` permutations preserve the pairs of the CASE2 model: a permutation of
indices followed by symmetric difference with `J` commutes with complementation. -/
theorem frameSymmCase2 : frameSymm case2Frame case2Ideal = case2Group := by
  unfold frameSymm
  rw [monSymm_case2_eq]
  apply inf_eq_left.mpr
  intro e he
  obtain ⟨s, J, he⟩ := mem_case2Group_iff.mp he
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  have hd' : d = case2Frame.δ := Set.mem_singleton_iff.mp hd
  subst d
  ext m
  apply case2Set_injective
  change case2Set (case2Compl (e m)) = case2Set (e (case2Compl m))
  rw [case2Set_case2Compl, he, he, case2Set_case2Compl, image_compl_symmDiff]

/-- **The 32 coordinates in the order of the data file** (key `names`). -/
def case2CoordList : List Case2Coord :=
  [.M 0 0, .M 0 1, .M 0 2, .M 0 3, .M 1 0, .M 1 1, .M 1 2, .M 1 3, .M 2 0, .M 2 1, .M 2 2, .M 2 3,
    .M 3 0, .M 3 1, .M 3 2, .M 3 3, .N 0 0, .N 0 1, .N 0 2, .N 0 3, .N 1 0, .N 1 1, .N 1 2, .N 1 3,
    .N 2 0, .N 2 1, .N 2 2, .N 2 3, .N 3 0, .N 3 1, .N 3 2, .N 3 3]

/-- Entry `k` of `case2CoordList` has `case2Idx = k` (checked here). -/
theorem case2CoordList_idx : case2CoordList.map case2Idx = List.range 32 := by
  decide

/-- **The subsets of the data file** (key `subsets`, with the elements `1, …, 6` written
`0, …, 5`). -/
def case2SubsetList : List (Finset (Fin 6)) :=
  [∅, {2, 5}, {1, 5}, {1, 2}, {3, 4}, {2, 3, 4, 5}, {1, 3, 4, 5}, {1, 2, 3, 4}, {0, 4},
    {0, 2, 4, 5}, {0, 1, 4, 5}, {0, 1, 2, 4}, {0, 3}, {0, 2, 3, 5}, {0, 1, 3, 5}, {0, 1, 2, 3},
    {0, 1, 2, 3, 4, 5}, {0, 1, 2, 5}, {1, 2, 3, 5}, {1, 2, 4, 5}, {0, 1, 3, 4}, {0, 1}, {1, 3},
    {1, 4}, {0, 2, 3, 4}, {0, 2}, {2, 3}, {2, 4}, {0, 3, 4, 5}, {0, 5}, {3, 5}, {4, 5}]

set_option maxRecDepth 100000 in
/-- The labelling of the data file is `case2Set` (checked here). -/
theorem case2CoordList_set : case2CoordList.map case2Set = case2SubsetList := by
  decide

/-- The coordinate with index `k` in the data file. -/
def case2CoordOfIdx (k : ℕ) : Case2Coord := case2CoordList.getD k (.M 0 0)

/-! ## The data, as parameters -/

/-- **The data of `code/chamber_fan_case2_walk.json`**, one entry for each of the 250 orbits of
chambers found by the walk (key `orbits`). -/
structure Case2WalkData where
  /-- Key `orbits[i].weightN`: 32 integers, entry `k` at the coordinate with `case2Idx = k`. -/
  weightN : Fin 250 → List ℤ
  /-- Key `orbits[i].cycle`: pairs of the list of the indices of the 16 vanishing coordinates of a
  transversal and its multiplicity. -/
  cycle : Fin 250 → List (List ℕ × ℤ)

/-- The weight of a list in the order of the data file. -/
def case2WeightOfList (l : List ℤ) (m : Case2Coord) : ℤ := l.getD (case2Idx m) 0

/-- The shift of an integer weight to a natural one, by `Σ_m |w m|`. Adding the same number to
every coordinate does not change the limit of an ideal that is homogeneous for the total degree
(by hand: on a form of total degree `d` it adds `d` times that number to every monomial). -/
def natShift {σ : Type*} [Fintype σ] (w : σ → ℤ) (m : σ) : ℕ := (w m + ∑ m', |w m'|).toNat

/-- The function on sets of coordinates with the values of a list of pairs (indices, value). -/
noncomputable def case2CycleOfList (l : List (List ℕ × ℤ)) : Finset Case2Coord →₀ ℤ :=
  (l.map fun p => Finsupp.single (p.1.map case2CoordOfIdx).toFinset p.2).sum

/-- The weight of orbit `i` (key `orbits[i].weightN`), shifted to natural numbers. -/
def Case2WalkData.weight (D : Case2WalkData) (i : Fin 250) : Case2Coord → ℕ :=
  natShift (case2WeightOfList (D.weightN i))

/-- The Stanley expansion of orbit `i` (key `orbits[i].cycle`). -/
noncomputable def Case2WalkData.expansion (D : Case2WalkData) (i : Fin 250) :
    Finset Case2Coord →₀ ℤ :=
  case2CycleOfList (D.cycle i)

/-! ## The hypotheses of (O3)–(O5) at CASE2 -/

/-- **The character `c = 2κ - Σ_i e_i`**, the sum of the weights of the two coordinates of a box
(`case2_stanley_sums_note.md`, Section 3.1). -/
noncomputable def case2FormChar : Case2Basis →₀ ℤ := case2Wt (.M 0 0) + case2Wt (.N 0 0)

/-- **The specialization of the frame grading to `case2Wt`**: `c_frame ↦ c` and
`t_k ↦ case2Wt k`. -/
noncomputable def case2Phi : (Option Case2Coord →₀ ℤ) →+ (Case2Basis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun o : Option Case2Coord => o.elim case2FormChar case2Wt).toAddMonoidHom

theorem case2Wt_add_compl (m : Case2Coord) : case2Wt m + case2Wt (case2Compl m) = case2FormChar := by
  have key : ∀ S : Finset (Fin 6), case2WtOf S + case2WtOf Sᶜ =
      Finsupp.single none 1 + case2WtOf Finset.univ := by
    intro S
    have h : case2SumE S + case2SumE Sᶜ = case2SumE Finset.univ := by
      unfold case2SumE
      exact Finset.sum_add_sum_compl S _
    unfold case2WtOf
    rw [← h]
    abel
  have h0 : case2WtOf (∅ : Finset (Fin 6)) = Finsupp.single none 1 := by
    simp [case2WtOf, case2SumE]
  have hN : case2Set (.N 0 0) = Finset.univ := by decide
  have hM : case2Set (.M 0 0) = ∅ := case2Set_M00
  rw [case2FormChar, case2Wt, case2Wt, case2Wt, case2Wt, case2Set_case2Compl, key, hN, hM, h0]

/-- **`case2Wt` is a specialization of the frame grading** (checked here): `case2Wt k` is
`case2Phi (frameWt case2Frame k)`, because the weights of the two coordinates of a box have the
sum `c` (`case2Wt_add_compl`). -/
theorem case2Specialization : IsSpecialization case2Frame case2Wt case2Phi := by
  intro k
  unfold frameWt
  by_cases hk : k ∈ case2Frame.upper
  · rw [if_pos hk]
    simp [case2Phi, Finsupp.linearCombination_single]
  · rw [if_neg hk, map_sub]
    simp only [case2Phi, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
      Option.elim]
    rw [← case2Wt_add_compl k]
    show case2Wt k = case2Wt k + case2Wt (case2Compl k) - case2Wt (case2Compl k)
    abel

/-- **The torus of rank 7 contains the scalings** (checked here): the coefficient of `κ` is `1` on
every weight `κ - Σ_{i ∈ S} e_i`, so `v` is that coefficient and `d = 1`. -/
theorem case2ContainsScalings : ContainsScalings case2Wt := by
  refine ⟨Finsupp.applyAddHom none, 1, one_pos, fun k => ?_⟩
  simp [case2Wt, case2WtOf, case2SumE_apply_none]

/-- **Hypothesis (a) at CASE2**: modulo `c`, the 16 upper weights are nonzero and pairwise
non-proportional. Status: proved by hand in `case2_stanley_sums_note.md`, Section 3.2, refereed.
On `c = 0` the weight of the coordinate of `S` is `½ Σ_i ± e_i`, with the sign minus for `i ∈ S`.
Two of these forms are proportional only if they are equal or opposite, and opposite forms belong
to the two coordinates of one box. Not proved in Lean. -/
def Case2Separates : Prop := SeparatesBoxes case2Frame case2Wt (case2Phi (Finsupp.single none 1))

/-- **Hypothesis (b) at CASE2** (`case2_stanley_sums_note.md`, Section 3.2): `θ = case2Rho 1 univ`
(`κ ↦ κ - Σ_i e_i`, `e_i ↦ -e_i`) sends the weight of `S` to the weight of `Sᶜ` and fixes the
class. Its algebra map `linMap θ` is the `Θ` of `HasDuality`. In that note, `θ` is induced by the
map `(M, N) ↦ (Nᵀ, Mᵀ)`, which preserves the cone. Here `θ` is integral, and it is the canonical
involution `θ(x) = v(x)·c - x` with `v(κ) = 1`, `v(e_i) = 0` (`case2_dualMap_eq`). Status: proved
here (`case2Duality`) from (I4) `case2ClassInvariance` at the identity permutation and `J` the
full set. -/
def Case2Duality : Prop := HasDuality case2Frame case2Wt case2Ideal

theorem case2Duality : Case2Duality := by
  refine ⟨Geo.linMap (case2Rho 1 Finset.univ), fun k => ?_, ?_⟩
  · rw [Geo.linMap_lin]
    congr 1
    show case2Rho 1 Finset.univ (case2WtOf (case2Set k)) = case2WtOf (case2Set (case2Compl k))
    rw [case2Rho_case2WtOf, case2Set_case2Compl, Equiv.Perm.coe_one, Finset.image_id,
      ← Finset.top_eq_univ, symmDiff_top, hnot_eq_compl]
  · exact case2ClassInvariance 1 Finset.univ ⟨3, by simp⟩

/-- **The substitution of (b) at CASE2 is the canonical involution** (proved here):
`dualMap v 1 c = linMap (case2Rho 1 univ)` for `v` the coefficient of `κ` and `c = case2FormChar`. On
`κ`: `c - κ = κ - Σ_i e_i`. On `e_i`: `0 · c - e_i = -e_i`. -/
theorem case2_dualMap_eq :
    dualMap (Finsupp.applyAddHom none) 1 case2FormChar = Geo.linMap (case2Rho 1 Finset.univ) := by
  have hN : case2Set (.N 0 0) = Finset.univ := by decide
  have hc : case2FormChar = Finsupp.single none 1 + case2WtOf Finset.univ := by
    rw [case2FormChar, case2Wt, case2Wt, case2Set_M00, hN]
    simp [case2WtOf, case2SumE]
  have hp : ∀ g : Case2Basis,
      case2PermRho 1 (Finsupp.single g 1) = Finsupp.single g 1 := by
    intro g
    cases g <;> simp [case2PermRho, Finsupp.equivMapDomain_single]
  apply MvPolynomial.algHom_ext
  intro g
  rw [dualMap_X, Geo.linMap, aeval_X, case2Rho, AddMonoidHom.comp_apply, hp, case2FlipRho_single]
  cases g with
  | none =>
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_eq_same, Int.cast_one, div_one, C_1,
      one_mul, case2FlipImg]
    rw [hc, Geo.JackWalls.lin_add, Geo.JackPoly.lin_single_one]
    ring
  | some i =>
    simp [case2FlipImg, Geo.JackWalls.lin_neg, Geo.JackPoly.lin_single_one]

/-! ## (C1) The 250 orbits -/

/-- **(C1) The data** (`chamber_sums_observations_lean_brief.md`, (C1);
`case2_stanley_sums_note.md`, Section 3.3). For each `i`, the weight of orbit
`i` is generic and the expansion of orbit `i` is a Stanley expansion of its limit, and no element of
the geometric Weyl group `case2Group` maps the chamber of one orbit to the chamber of another.
Status: computed (`code/positivity_chamber_fan_case2.py`), with 5,621,760 chambers in the 250
orbits. Not proved. -/
def Case2Orbits (D : Case2WalkData) : Prop :=
  (∀ i, IsGeneric case2Frame case2Ideal (D.weight i) ∧
      IsStanleyExpansion case2Frame (limit (D.weight i) case2Ideal) (D.expansion i)) ∧
    ∀ i j, i ≠ j → ∀ e ∈ case2Group,
      limit (D.weight i ∘ e) case2Ideal ≠ limit (D.weight j) case2Ideal

/-- **The walk is not complete** (`chamber_sums_observations_lean_brief.md`, (C1); key `complete` is
`false`): some generic weight has a chamber outside the 250 orbits. In the data file, 205 of the 250
orbits have `done = false`: their facets were not crossed. Status: computed. The random chambers of
`case2_stanley_sums_note.md`, Section 3.3, have between 134 and 167 diagrams, and a chamber of the
250 orbits has between 142 and 159 (`Case2Shape`). The number of diagrams is the same in a whole
orbit by (A4). Not proved. -/
def Case2WalkIncomplete (D : Case2WalkData) : Prop :=
  ∃ ω, IsGeneric case2Frame case2Ideal ω ∧
    ∀ i, ∀ e ∈ case2Group, limit (ω ∘ e) case2Ideal ≠ limit (D.weight i) case2Ideal

/-! ## (C2) Checked for each of the 250 -/

/-- **(C2) The numbers of each of the 250 orbits** (`chamber_sums_observations_lean_brief.md`,
(C2); `case2_stanley_sums_note.md`, Section 3.3): every term of the expansion is a transversal
with a multiplicity `≥ 0`, and the multiplicities add up to 286, the degree of the spinor
variety. Also `σ = 2` and `Φ^U_b = Φ^L_b = 1` at each of the 16 boxes. The Stanley sum of the
triple has the weight 0, where the four other boxes have the hooks `α`, `2α` (upper) and `1`, `2`
(lower), so `f_U = f_L = 2`, `N = 10` and `ε = 1`. Status: computed, exact
(`code/positivity_chamber_stanley_case2.py`, log `code/positivity_logs/chamber_stanley_case2.log`).
Not proved. -/
def Case2Checked (D : Case2WalkData) : Prop :=
  ∀ i, (∀ A ∈ (D.expansion i).support, IsTransversal case2Frame A) ∧
    (∀ A, 0 ≤ D.expansion i A) ∧
    (D.expansion i).sum (fun _ n => n) = 286 ∧
    signedSum case2Frame (D.expansion i) = 2 ∧
    (∀ b ∈ case2Upper,
      boxSumU case2Frame (D.expansion i) b = 1 ∧ boxSumL case2Frame (D.expansion i) b = 1) ∧
    stanleyWeight case2Frame 2 10 (D.expansion i) = 0

/-- **(C2) The class from each of the 250 expansions** (`chamber_sums_observations_lean_brief.md`,
(C2)): the class of `case2Ideal` for the torus of rank 7 is `Σ_A s(A) ∏_{k ∈ A} wt(k)`. Status:
evidence, not a check of this identity: the script compared the two sides at two random points of
the torus of rank 7 and at the triple as a polynomial in `α`. It follows from (C1) and (A2)
`ClassOfExpansion` (Theorem 1.1 of `case2_stanley_sums_note.md`), which is not proved in Lean. -/
def Case2ClassOfOrbits (D : Case2WalkData) : Prop :=
  ∀ i, case2Class = (D.expansion i).sum fun A n => (n : ℚ) • ∏ k ∈ A, Geo.lin (case2Wt k)

/-! ## (C3) Every chamber at CASE2 -/

/-- **(C3) Every chamber at CASE2** (`chamber_sums_observations_lean_brief.md`, (C3);
`case2_stanley_sums_note.md`, Section 3.2, "Consequence"): for every generic weight and every
Stanley expansion `s` of its limit, `Φ^U_b = Φ^L_b = 1` at each of the 16 boxes, and the Stanley
sum of the triple has the weight 0. Status: by hand, refereed on 9 December 2026, from Sections 22
and 28 of `positivity_notes.md` and Theorem 1.1 of `case2_stanley_sums_note.md`. Not proved in Lean.
Inputs: (O4) `BoxSumsDual` and (O5) `WeightOfSum` (not in Lean); (A2) `ClassOfExpansion`, which
needs the cone Lagrangian for `Σ_{ij} dM_{ij} ∧ dN_{ji}` (that note, Section 3.2, not in Lean);
`case2ContainsScalings`, `case2Specialization`, (b) `case2Duality` (proved here); (a)
`Case2Separates` (not in Lean); and `σ = c_T = 2` (`stanley_sums_note.tex`, Theorem 1.2 (iv)), so
`Φ^U_b = Φ^L_b = σ/2 = 1` by (O4) and `boxSumU_add_boxSumL`. Computed: 27 random chambers outside
the 250 orbits have `σ = 2`, weight 0 and `Φ^U_b = Φ^L_b = 1` (that note, Section 3.3). -/
def Case2AllChambers : Prop :=
  ∀ ω s, IsGeneric case2Frame case2Ideal ω →
    IsStanleyExpansion case2Frame (limit ω case2Ideal) s →
    (∀ b ∈ case2Upper, boxSumU case2Frame s b = 1 ∧ boxSumL case2Frame s b = 1) ∧
      stanleyWeight case2Frame 2 10 s = 0

/-! ## (C4) The shape of the 250 -/

/-- The multiplicities that occur at the distances 1 to 7 from the attracting diagram in the 250
orbits (`chamber_sums_observations_lean_brief.md`, (C4)): 3 to 7; 2, 4; 1, 3 to 6; 2; 1, 3 to 5;
2; 1. -/
def case2DistValues : ℕ → Finset ℤ
  | 1 => {3, 4, 5, 6, 7}
  | 2 => {2, 4}
  | 3 => {1, 3, 4, 5, 6}
  | 4 => {2}
  | 5 => {1, 3, 4, 5}
  | 6 => {2}
  | 7 => {1}
  | _ => ∅

/-- **(C4) The shape of each of the 250 orbits** (`chamber_sums_observations_lean_brief.md`, (C4);
`case2_stanley_sums_note.md`, Sections 1.4 and 3.3). The expansion has an attracting diagram `X`
of multiplicity between 8 and 18. It is connected by box flips and reached by flips away from `X`.
Between 9 and 14 of the 16 box flips of `X` have a nonzero value. The largest distance from `X` of
a diagram is 5, 6 or 7, and the value of a diagram at distance `d ≥ 1` from `X` lies in
`case2DistValues d`. The expansion has between 142 and 159 diagrams. Status: computed
(`code/positivity_chamber_shape.py`, log `code/positivity_logs/chamber_shape.log`). Not proved.
These ranges hold for the 250 orbits only: the random chambers of `case2_stanley_sums_note.md`,
Section 3.3, have between 134 and 167 diagrams and largest multiplicities between 6 and 20. -/
def Case2Shape (D : Case2WalkData) : Prop :=
  ∀ i, ∃ X, IsAttracting case2Frame (D.expansion i) X ∧
    8 ≤ D.expansion i X ∧ D.expansion i X ≤ 18 ∧
    FlipConnected case2Frame (D.expansion i) ∧ ReachedByFlips case2Frame (D.expansion i) X ∧
    9 ≤ (X.filter fun k => D.expansion i (boxFlip case2Frame X k) ≠ 0).card ∧
    (X.filter fun k => D.expansion i (boxFlip case2Frame X k) ≠ 0).card ≤ 14 ∧
    ((D.expansion i).support.sup fun A => transDist case2Frame A X) ∈ ({5, 6, 7} : Finset ℕ) ∧
    (∀ A ∈ (D.expansion i).support, A ≠ X →
      D.expansion i A ∈ case2DistValues (transDist case2Frame A X)) ∧
    142 ≤ (D.expansion i).support.card ∧ (D.expansion i).support.card ≤ 159

/-- **(C4) Every listed multiplicity occurs** (`chamber_sums_observations_lean_brief.md`, (C4)):
for `1 ≤ d ≤ 7`, the values at distance `d` from the attracting diagrams, over the 250 orbits, are
exactly `case2DistValues d`. Status: computed (`code/positivity_chamber_shape.py`). Not proved. -/
def Case2DistValuesOccur (D : Case2WalkData) : Prop :=
  ∀ X : Fin 250 → Finset Case2Coord, (∀ i, IsAttracting case2Frame (D.expansion i) (X i)) →
    ∀ d, 1 ≤ d → d ≤ 7 →
      {v : ℤ | ∃ i A, A ∈ (D.expansion i).support ∧ transDist case2Frame A (X i) = d ∧
        D.expansion i A = v} = ↑(case2DistValues d)

/-! ## (C4′) The attracting diagrams of the 250 -/

/-- **(C4′) The attracting diagrams of the 250 orbits** (`chamber_sums_observations_lean_brief.md`,
(C4′); `case2_stanley_sums_note.md`, Section 1.4). They lie in one orbit of `case2Group`. The
stabilizer of each in `case2Group` has order 192, so the orbit has 120 diagrams. The stabilizer of
each chamber is contained in the stabilizer of its attracting diagram. No one-parameter subgroup of
the torus of rank 7 that is trivial on `c` is positive on the weights of the coordinates outside
the attracting diagram. Status: computed
(`code/positivity_chamber_shape.py`, part (5); `code/positivity_attracting_diagram_halfspace.py`,
which tests the first 20 orbits, the others following by the one-orbit statement). The third
clause follows from `attractingStabilizer` and `frameSymmCase2`, given the generic weights and
expansions in `Case2Orbits`. The other clauses are not proved. This
holds for the 250 orbits only: one of 28 random chambers with an attracting diagram has it in
another orbit (`Case2AttractingOtherOrbit`). -/
def Case2AttractingOrbit (D : Case2WalkData) : Prop :=
  ∀ X : Fin 250 → Finset Case2Coord, (∀ i, IsAttracting case2Frame (D.expansion i) (X i)) →
    (∀ i j, ∃ e ∈ case2Group, X j = (X i).map e.toEmbedding) ∧
    (∀ i, Nat.card {e : Equiv.Perm Case2Coord // e ∈ case2Group ∧
      (X i).map e.toEmbedding = X i} = 192) ∧
    (∀ i, ∀ e ∈ case2Group, limit (D.weight i ∘ e) case2Ideal = limit (D.weight i) case2Ideal →
      (X i).map e.toEmbedding = X i) ∧
    ∀ i, NoPositiveCocharacter case2Wt case2FormChar (X i)

/-- The chamber stabilizer fixes its attracting diagram whenever the supplied CASE2
weight and expansion are verified and the expansion has a unique maximizer. -/
theorem case2_attracting_stabilizer {ω : Case2Coord → ℕ} {X : Finset Case2Coord}
    (hω : IsGeneric case2Frame case2Ideal ω) (hX : IsChamberAttracting case2Frame case2Ideal ω X)
    {e : Equiv.Perm Case2Coord} (he : e ∈ case2Group)
    (hlimit : limit (ω ∘ e) case2Ideal = limit ω case2Ideal) :
    X.map e.toEmbedding = X :=
  attractingStabilizer case2Frame case2Ideal e (frameSymmCase2 ▸ he) ω X hω hlimit hX

/-! ## Not general: what fails outside the walk -/

/-- **A chamber without an attracting diagram** (`chamber_sums_observations_lean_brief.md`, "Not
general"; `case2_stanley_sums_note.md`, Section 1.4): some generic weight has a Stanley
expansion with two transversals at distance 3 of the largest multiplicity. Status: computed, 2 of
30 random chambers outside the walk (`code/positivity_chamber_shape_random_case2.py`, log
`chamber_shape_random_case2.log`). Their weights are not in the data file
`chamber_fan_case2_walk.json`. Not proved. -/
def Case2TwoLargest : Prop :=
  ∃ ω s A B, IsGeneric case2Frame case2Ideal ω ∧
    IsStanleyExpansion case2Frame (limit ω case2Ideal) s ∧
    IsTransversal case2Frame A ∧ IsTransversal case2Frame B ∧ A ≠ B ∧ s A = s B ∧
    transDist case2Frame A B = 3 ∧ ∀ C, IsTransversal case2Frame C → s C ≤ s A

/-- **An attracting diagram outside the orbit of (C4′)** (`chamber_sums_observations_lean_brief.md`,
(C4′); `case2_stanley_sums_note.md`, Section 1.4): some generic weight has an attracting diagram
whose stabilizer in `case2Group` has order 48, so it is not in the orbit of the attracting
diagrams of the 250 orbits (stabilizer of order 192). Status: computed, 1 of 28 random chambers
with an attracting diagram (`code/positivity_chamber_shape_random_case2.py`). Not proved. -/
def Case2AttractingOtherOrbit : Prop :=
  ∃ ω X, IsGeneric case2Frame case2Ideal ω ∧ IsChamberAttracting case2Frame case2Ideal ω X ∧
    Nat.card {e : Equiv.Perm Case2Coord // e ∈ case2Group ∧ X.map e.toEmbedding = X} = 48

/-! ## (C5) Macdonald -/

/-- **The character of the box `b` occurs with three or more exponents** in the `K`-polynomial of
`J` for the frame grading: three monomials of the `K`-polynomial with pairwise different exponents
of `t_b`. Then no monomial multiple of the `K`-polynomial is a combination of products with one
factor `1 - T_b` or `1 - T_b/c` for each box, by `HasThreeExponents.no_macExpansion`. -/
def HasThreeExponents (J : Ideal (MvPolynomial Case2Coord ℂ)) (b : Case2Coord) : Prop :=
  ∃ γ₁ γ₂ γ₃ : Option Case2Coord →₀ ℤ,
    Geo.kPoly (frameWt case2Frame) J γ₁ ≠ 0 ∧ Geo.kPoly (frameWt case2Frame) J γ₂ ≠ 0 ∧
    Geo.kPoly (frameWt case2Frame) J γ₃ ≠ 0 ∧ γ₁ (some b) ≠ γ₂ (some b) ∧
    γ₁ (some b) ≠ γ₃ (some b) ∧ γ₂ (some b) ≠ γ₃ (some b)

/-- Three distinct exponents in one box character of the CASE2 frame obstruct a
one-hook-per-box expansion for every monomial shift. The support witness is a hypothesis. -/
theorem HasThreeExponents.no_macExpansion {J : Ideal (MvPolynomial Case2Coord ℂ)}
    {b : Case2Coord} (h : HasThreeExponents J b) :
    ¬ ∃ m ψ, IsMacExpansion case2Frame J m ψ := by
  obtain ⟨γ₁, γ₂, γ₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := h
  exact no_macExpansion_of_three_exponents case2Frame J b γ₁ γ₂ γ₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃

/-- The exponent range in the `b`-th character has width at least two. The CASE2
computation measures this width, not the number of distinct exponents. -/
def HasExponentGap (J : Ideal (MvPolynomial Case2Coord ℂ)) (b : Case2Coord) : Prop :=
  ∃ γ₁ γ₂ : Option Case2Coord →₀ ℤ,
    Geo.kPoly (frameWt case2Frame) J γ₁ ≠ 0 ∧ Geo.kPoly (frameWt case2Frame) J γ₂ ≠ 0 ∧
    1 < γ₂ (some b) - γ₁ (some b)

open Classical in
/-- The number of boxes of orbit `i` whose character has exponent range of width at least two. -/
noncomputable def Case2WalkData.wideCount (D : Case2WalkData) (i : Fin 250) : ℕ :=
  (case2Upper.filter fun b => HasExponentGap (limit (D.weight i) case2Ideal) b).card

/-- **(C5) No Macdonald expansion** (`chamber_sums_observations_lean_brief.md`, (C5);
`case2_stanley_sums_note.md`, Section 3.3): for none of the 250 limits is there a Macdonald
expansion for the frame torus, and between 6 and 13 of the 16 box characters have exponent range
of width at least two. Status: computed
(`code/positivity_chamber_kpoly_case2.py`, logs `code/positivity_logs/chamber_kpoly_case2_*.log`;
the detailed output exists for 93 orbits, `chamber_kpoly_case2_pri.json`, `_r1.json`, `_r2.json`,
and the summary lines for the others). The script computes the `K`-polynomial of a monomial
initial ideal of the limit. Not proved. -/
def Case2NoMac (D : Case2WalkData) : Prop :=
  ∀ i, (¬ ∃ m ψ, IsMacExpansion case2Frame (limit (D.weight i) case2Ideal) m ψ) ∧
    6 ≤ D.wideCount i ∧ D.wideCount i ≤ 13

/-- The no-expansion part follows from the claimed support-width witness count.
The count remains a separate verification obligation. -/
theorem case2NoMac_of_wideCount (D : Case2WalkData)
    (h : ∀ i, 6 ≤ D.wideCount i ∧ D.wideCount i ≤ 13) : Case2NoMac D := by
  classical
  intro i
  have hpos : 0 < (case2Upper.filter
      fun b => HasExponentGap (limit (D.weight i) case2Ideal) b).card :=
    lt_of_lt_of_le (by decide) (h i).1
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  obtain ⟨γ₁, γ₂, h₁, h₂, hg⟩ := (Finset.mem_filter.mp hb).2
  exact ⟨no_macExpansion_of_exponent_gap case2Frame _ b γ₁ γ₂ h₁ h₂ hg, h i⟩

/-- **(C5) The distribution** (`case2_stanley_sums_note.md`, Section 3.3): the numbers of orbits
with 6, 7, …, 13 such boxes are 1, 6, 14, 22, 57, 86, 57, 7. Status: computed. Not proved. -/
def Case2WideCounts (D : Case2WalkData) : Prop :=
  ∀ t : Fin 8, (Finset.univ.filter fun i => D.wideCount i = 6 + t).card =
    ![1, 6, 14, 22, 57, 86, 57, 7] t

end Case2

end UnionCorr
