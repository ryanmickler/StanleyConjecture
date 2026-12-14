import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Graded Betti numbers of the Plücker cone from rank bounds at the origin

This module proves a numerical deduction. A family of complexes of vector spaces with the sizes
of the raw resolution and with enough independent columns in each differential has exactly the
characteristic-zero Betti table of Gruson, Sam and Weyman as homology. It concerns a resolution
after tensoring with the residue field at the origin, as in
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §4 (the deduction about
dimensions). Exactness over the polynomial ring and the rank witnesses are separate inputs.

**Source.** Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups, and free
resolutions*, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
list the minimal resolution of the cone over Gr(3,6) in characteristic zero and give its graded
Betti table on p. 31, immediately before Remark 6.11. That passage contains no proof.

**Notation.** Let R be the polynomial ring in the twenty Plücker variables, and write the terms
of a graded free resolution as F_i = ⊕_j R(−j)^{s_ij}. After tensoring with ℂ = R/𝔪, where 𝔪 is
the maximal ideal of the origin, the part of internal degree j is a complex of vector spaces
with ℂ^{s_ij} in homological degree i (`Gr36.Betti.Reduction`). Write rank d_ij for the rank of
its differential d_ij out of homological degree i and h_ij for the dimension of its homology.
Then s_ij = h_ij + rank d_ij + rank d_{i+1,j} (`Gr36.Betti.Reduction.size_eq`).
* b_ij denotes the source's Betti table (`Gr36.Betti.grusonSamWeyman2013_sec_6_3_betti`).
* The sizes s_ij of the raw resolution computed by `checks/check_gr36_schreyer.py`
  (`plucker_resolution.md`, §3) form the table `Gr36.Betti.schreyerSize`.
* r_ij denotes the ranks that these two tables require (`Gr36.Betti.pivotCount`).

**Main results.**
* `Gr36.Betti.Reduction.betti_eq_of_separated`: if s_ij = b_ij + r_ij + r_{i+1,j}, if b_ij and
  b_{i+1,j} are never both nonzero, and if each r_ij is a lower bound for rank d_ij, then
  h_ij = b_ij for all i and j.
* `Gr36.Betti.schreyerSize_spec`: the three tables satisfy the first two conditions.
* `Gr36.Betti.grusonSamWeyman2013_sec_6_3_betti_of_pivots`: a family of complexes with the sizes
  s_ij of the raw resolution and witnessed rank bounds r_ij has the source's Betti table as
  homology.

No upper bounds on ranks are needed, since no internal degree occurs in two consecutive
homological degrees of the table.
-/

noncomputable section

open Module LinearMap

namespace Gr36.Betti

/-- A family of complexes of finite-dimensional complex vector spaces, one for each internal
degree j. In homological degree i the space is ℂ^{s_ij} (`size i j`), and d_{ij} maps it to
ℂ^{s_{i−1,j}}. The map d_{0j} is the zero endomorphism of ℂ^{s_0j} (`first`), and
d_{ij} ∘ d_{i+1,j} = 0 (`consecutive`). The intended example is a graded free resolution tensored
with the residue field at the origin and split by internal degree. -/
structure Reduction where
  size : ℕ → ℕ → ℕ
  d : ∀ i j, (Fin (size i j) → ℂ) →ₗ[ℂ] (Fin (size (i-1) j) → ℂ)
  first : ∀ j, d 0 j = 0
  consecutive : ∀ i j, range (d (i+1) j) ≤ ker (d i j)

namespace Reduction

/-- The rank of the differential d_{ij} out of homological degree i, in internal degree j. -/
def imageDim (C : Reduction) (i j : ℕ) : ℕ :=
  finrank ℂ (range (C.d i j))

/-- The dimension h_ij of the homology ker d_{ij} / im d_{i+1,j}. For a graded free resolution
tensored with the residue field it is the graded Betti number in homological degree i and
internal degree j. -/
def betti (C : Reduction) (i j : ℕ) : ℕ :=
  finrank ℂ ((ker (C.d i j)) ⧸
    (range (C.d (i+1) j)).comap (ker (C.d i j)).subtype)

/-- Rank–nullity in each degree: s_ij = h_ij + rank d_ij + rank d_{i+1,j}. -/
theorem size_eq (C : Reduction) (i j : ℕ) :
    C.size i j = C.betti i j + C.imageDim i j + C.imageDim (i+1) j := by
  have h := ((range (C.d (i+1) j)).comap
    (ker (C.d i j)).subtype).finrank_quotient_add_finrank
  erw [(Submodule.comapSubtypeEquivOfLe (C.consecutive i j)).finrank_eq] at h
  have e := finrank_range_add_finrank_ker (C.d i j)
  rw [finrank_pi, Fintype.card_fin] at e
  unfold betti imageDim
  omega

/-- Witnesses of the rank bounds r: for each (i, j) with r_ij > 0, a linear map
v : ℂ^{r_ij} → ℂ^{s_ij} with d_{ij} ∘ v injective. -/
def HasPivots (C : Reduction) (r : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, 0 < r i j → ∃ v : (Fin (r i j) → ℂ) →ₗ[ℂ] (Fin (C.size i j) → ℂ),
    Function.Injective ((C.d i j).comp v)

/-- A witnessed bound is a lower bound for the rank: r_ij ≤ rank d_{ij}. -/
theorem HasPivots.le {C : Reduction} {r : ℕ → ℕ → ℕ} (h : C.HasPivots r) (i j : ℕ) :
    r i j ≤ C.imageDim i j := by
  by_cases hp : 0 < r i j
  · obtain ⟨v, hv⟩ := h i j hp
    have hle := Submodule.finrank_mono (range_comp_le_range v (C.d i j))
    rw [finrank_range_of_inj hv, finrank_pi, Fintype.card_fin] at hle
    exact hle
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

/-- Let s_ij = b_ij + r_ij + r_{i+1,j} for all i and j, let b_ij = 0 or b_{i+1,j} = 0 for all i
and j, and let r_ij ≤ rank d_{ij}. Then rank d_{ij} = r_ij for all i and j. Where b_kj = 0,
rank–nullity in degree k forces both adjacent ranks to equal their bounds, and every rank is
adjacent to such a degree k. -/
theorem imageDim_eq_of_separated (C : Reduction) (b r : ℕ → ℕ → ℕ)
    (hs : ∀ i j, C.size i j = b i j + r i j + r (i+1) j)
    (hsep : ∀ i j, b i j = 0 ∨ b (i+1) j = 0)
    (hp : ∀ i j, r i j ≤ C.imageDim i j) (i j : ℕ) : C.imageDim i j = r i j := by
  have hzero (k : ℕ) (hk : b k j = 0) :
      C.imageDim k j = r k j ∧ C.imageDim (k+1) j = r (k+1) j := by
    have := C.size_eq k j
    have := hs k j
    have := hp k j
    have := hp (k+1) j
    omega
  cases i with
  | zero =>
    have hz : C.imageDim 0 j = 0 := by simp [imageDim, C.first]
    have := hp 0 j
    omega
  | succ i =>
    rcases hsep i j with h|h
    · exact (hzero i h).2
    · exact (hzero (i+1) h).1

/-- Under the hypotheses of `imageDim_eq_of_separated`, h_ij = b_ij for all i and j. The
statement is applied both to the whole family and to each torus weight (`Gr36Characters`). -/
theorem betti_eq_of_separated (C : Reduction) (b r : ℕ → ℕ → ℕ)
    (hs : ∀ i j, C.size i j = b i j + r i j + r (i+1) j)
    (hsep : ∀ i j, b i j = 0 ∨ b (i+1) j = 0)
    (hp : ∀ i j, r i j ≤ C.imageDim i j) : C.betti = b := by
  funext i j
  have h := C.size_eq i j
  simp only [hs, C.imageDim_eq_of_separated b r hs hsep hp] at h
  omega

end Reduction

/-- The graded Betti numbers b_ij of the minimal resolution of the cone over Gr(3,6) in
characteristic zero, from Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, p. 31, the table
before Remark 6.11. An entry d in row k and column i of that table is the summand R(−i−k)^d of
F_i, recorded here at homological degree i and internal degree j = i + k. -/
def grusonSamWeyman2013_sec_6_3_betti : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 2 => 35
  | 2, 3 => 140
  | 3, 4 => 189
  | 3, 5 => 112
  | 4, 6 => 735
  | 5, 7 => 1080
  | 6, 8 => 735
  | 7, 9 => 112
  | 7, 10 => 189
  | 8, 11 => 140
  | 9, 12 => 35
  | 10, 14 => 1
  | _, _ => 0

/-- The number of basis vectors of the raw resolution in homological degree i and internal degree
j before unit entries are cancelled, as computed by `checks/check_gr36_schreyer.py`
(`plucker_resolution.md`, §3). The total is 7,770. Lean does not derive these numbers from
polynomial matrices. -/
def schreyerSize : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 2 => 35
  | 2, 3 => 140
  | 2, 4 => 80
  | 3, 4 => 269
  | 3, 5 => 417
  | 3, 6 => 29
  | 4, 5 => 305
  | 4, 6 => 983
  | 4, 7 => 160
  | 4, 8 => 1
  | 5, 6 => 219
  | 5, 7 => 1345
  | 5, 8 => 381
  | 5, 9 => 6
  | 6, 7 => 105
  | 6, 8 => 1150
  | 6, 9 => 508
  | 6, 10 => 15
  | 7, 8 => 35
  | 7, 9 => 622
  | 7, 10 => 409
  | 7, 11 => 20
  | 8, 9 => 8
  | 8, 10 => 206
  | 8, 11 => 198
  | 8, 12 => 15
  | 9, 10 => 1
  | 9, 11 => 38
  | 9, 12 => 53
  | 9, 13 => 6
  | 10, 12 => 3
  | 10, 13 => 6
  | 10, 14 => 1
  | _, _ => 0

/-- The number r_ij of independent columns of d_i in internal degree j required at the origin, so
that s_ij = b_ij + r_ij + r_{i+1,j}. The twenty nonzero entries sum to 2,133, the number of
cancelled pairs in `plucker_resolution.md`, §3. -/
def pivotCount : ℕ → ℕ → ℕ
  | 3, 4 => 80
  | 4, 5 => 305
  | 4, 6 => 29
  | 5, 6 => 219
  | 5, 7 => 160
  | 5, 8 => 1
  | 6, 7 => 105
  | 6, 8 => 380
  | 6, 9 => 6
  | 7, 8 => 35
  | 7, 9 => 502
  | 7, 10 => 15
  | 8, 9 => 8
  | 8, 10 => 205
  | 8, 11 => 20
  | 9, 10 => 1
  | 9, 11 => 38
  | 9, 12 => 15
  | 10, 12 => 3
  | 10, 13 => 6
  | _, _ => 0

local notation "gsw" => grusonSamWeyman2013_sec_6_3_betti

/-- For all i and j, s_ij = b_ij + r_ij + r_{i+1,j} for the three tables s, b and r above, and
b_ij = 0 or b_{i+1,j} = 0. The identity also covers internal degrees
that do not occur in the source's table. -/
theorem schreyerSize_spec (i j : ℕ) :
    schreyerSize i j = gsw i j + pivotCount i j + pivotCount (i+1) j ∧
    (gsw i j = 0 ∨ gsw (i+1) j = 0) := by
  have test : ∀ a : Fin 11, ∀ b : Fin 15,
      schreyerSize a b = gsw a b + pivotCount a b + pivotCount (a.val+1) b ∧
        (gsw a b = 0 ∨ gsw (a.val+1) b = 0) := by decide +kernel
  by_cases hi : i < 11
  · by_cases hj : j < 15
    · exact test ⟨i, hi⟩ ⟨j, hj⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hj)
      interval_cases i <;> exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    exact ⟨rfl, Or.inl rfl⟩

/-- The numerical part of Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, p. 31: a family of
complexes with the sizes s_ij of the raw resolution and witnessed rank bounds r_ij has homology
dimensions equal to the source's Betti table. Applying this to the cone requires the
polynomial resolution, its reduction at the origin and the rank witnesses. -/
theorem grusonSamWeyman2013_sec_6_3_betti_of_pivots
    (C : Reduction) (hs : C.size = schreyerSize) (hp : C.HasPivots pivotCount) :
    C.betti = grusonSamWeyman2013_sec_6_3_betti := by
  apply C.betti_eq_of_separated _ pivotCount
  · intro i j
    rw [hs]
    exact (schreyerSize_spec i j).1
  · exact fun i j => (schreyerSize_spec i j).2
  · exact hp.le

end Gr36.Betti
