import StanleyConj.MacdonaldFlowStrictCuts

/-!
# The facets of the flow polytope

This module gives an irredundant inequality description of the flow polytope 𝒫_{n,R,s} of
`MacdonaldFlowPolytope` inside the space of forward vectors that are conserved at the
intermediate vertices, and counts its inequalities.

## The inequalities

A pair (A, B) of a set A of sinks and a set B of sources is **admissible**
(`MacdonaldFlow.AdmissibleCut`) if |A| = 1 and B = ∅, or A is the set of all sinks and
|B| = n − 1, or A and B are both nonempty and proper. For n ≥ 2 there are
(2ⁿ − 2)² + 2n admissible pairs. The family 𝓛 (`MacdonaldFlow.FacetIneq`) consists of

* x_e ≥ 0 for every forward edge e;
* x_d ≤ 1 for every direct edge d;
* ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) ≤ s·|A|·(n − |B|) for every admissible pair (A, B).

`MacdonaldFlow.FacetIneq.lhs` and `MacdonaldFlow.FacetIneq.rhs` write each inequality as
lhs(x) ≤ rhs, with a linear left side.

## Main results

* `MacdonaldFlow.mem_polytope_iff_facetIneq`: a real forward vector lies in 𝒫_{n,R,s} if and
  only if it is conserved and satisfies every inequality of 𝓛.
* `MacdonaldFlow.exists_facet_witness`: for n ≥ 2, R ≥ 1 and s ≥ 1, every inequality of 𝓛 is
  an equality at some point of 𝒫_{n,R,s} at which every other inequality of 𝓛 is strict.
* `MacdonaldFlow.exists_violating`: under the same hypotheses, for every inequality ι of 𝓛
  there is a conserved vector that violates ι and satisfies every other inequality of 𝓛. So
  no inequality of 𝓛 can be omitted.
* `MacdonaldFlow.face_injective`: the faces {x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} for ι ∈ 𝓛 are
  pairwise distinct, and `MacdonaldFlow.ncard_faces` counts them.
* `MacdonaldFlow.card_facetIneq`: for n ≥ 2, 𝓛 has
  2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n elements.
* `MacdonaldFlow.exists_mem_polytope_forall_lt`: 𝒫_{n,R,s} has a point at which every
  inequality of 𝓛 is strict.

Together these say that, inside the affine space of conserved vectors, 𝒫_{n,R,s} is
described by 𝓛, has a point strictly inside every inequality, and each inequality of 𝓛 meets
𝒫_{n,R,s} in a face that contains a point strictly inside all the other inequalities. By the
standard dimension theory of polyhedra this makes each such face a facet, makes these faces
pairwise distinct, and shows that every facet arises this way, so 𝒫_{n,R,s} has exactly
2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n facets. That last deduction, which needs the dimension of
faces, is not formalized here.

## Proof

The description (`MacdonaldFlow.mem_polytope_iff_facetIneq`) starts from
`MacdonaldFlow.mem_polytope_iff_cuts`. The admissible cuts ({i}, ∅) and (all sinks, all
sources but j) bound every margin by s·n, and these bounds give every cut that is not
admissible.

The witnesses start from the positive conserved vector `MacdonaldFlow.baseFlow`.

* For x_e ≥ 0, subtract from the base flow a multiple of a conserved vector
  `MacdonaldFlow.detour` that is 1 on e and spreads the excess over the boundary edges at the
  ends of e, so that e becomes 0 and all other edges stay positive. After scaling, the margins
  are positive and below 1, and the rank-one table r_i c_j/∑_j c_j makes every cut strict.
* For x_d ≤ 1, add a multiple of the indicator of d and route flow through the first
  intermediate vertex (`MacdonaldFlow.route`) so that every margin is 3n/4. The constant table
  3/4 makes every cut strict.
* For an admissible cut (A, B), route flow so that the margins are those of the table
  `MacdonaldFlow.cutTable`, which is s on A × Bᶜ, 0 on Aᶜ × B and s/2 elsewhere. That table
  makes the cut (A, B) tight, and `MacdonaldFlow.AdmissibleCut.eq_of_forall` shows that it makes
  every other admissible cut strict.

## Sources

These results and their proofs are ours, found on 18 December 2026 from the facet counts
recorded in `notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md` on the branch
`copilot/flow-polytope-ehrhart` (commit `07f28f4`). The note
`notes/flow_polytope/facets_and_codegree.md` gives the argument and the exact checks of
`checks/check_flow_facets_codegree.py`.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-! ### The inequalities -/

/-- A pair (A, B) of a set A of sinks and a set B of sources is admissible if |A| = 1 and
B = ∅, or A is the set of all sinks and |B| = n − 1, or A and B are both nonempty and proper
subsets. The admissible pairs index the cut inequalities of the irredundant description of
𝒫_{n,R,s} (`MacdonaldFlow.mem_polytope_iff_facetIneq`). -/
def AdmissibleCut (n : ℕ) (A B : Finset (Fin n)) : Prop :=
  (#A = 1 ∧ B = ∅) ∨ (A = univ ∧ #B + 1 = n) ∨ (A.Nonempty ∧ A ≠ univ ∧ B.Nonempty ∧ B ≠ univ)

instance (n : ℕ) (A B : Finset (Fin n)) : Decidable (AdmissibleCut n A B) := by
  unfold AdmissibleCut
  infer_instance

/-- The admissible pairs (A, B) of a set of sinks and a set of sources. -/
abbrev AdmissiblePair (n : ℕ) :=
  {p : Finset (Fin n) × Finset (Fin n) // AdmissibleCut n p.1 p.2}

/-- The index set of the inequality family 𝓛: one nonnegativity inequality for each forward
edge, one capacity inequality for each direct edge (indexed by source, sink and level) and one
cut inequality for each admissible pair. -/
abbrev FacetIneq (n R s : ℕ) := Forward n R s ⊕ (Fin n × Fin n × Fin s) ⊕ AdmissiblePair n

/-- The left side of an inequality of 𝓛, a linear function of the forward vector x: −x_e for
the nonnegativity inequality of e, x_d for the capacity inequality of the direct edge d, and
the cut value ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) for the cut inequality of (A, B). -/
def FacetIneq.lhs : FacetIneq n R s → (Forward n R s → ℝ) → ℝ
  | .inl e, x => -x e
  | .inr (.inl (j, i, a)), x => x (direct j i a)
  | .inr (.inr p), x => cutValue x p.1.1 p.1.2

/-- The right side of an inequality of 𝓛: 0 for a nonnegativity inequality, 1 for a capacity
inequality and s·|A|·(n − |B|) for the cut inequality of (A, B). -/
def FacetIneq.rhs : FacetIneq n R s → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr p) => s * (#p.1.1 : ℝ) * (n - (#p.1.2 : ℝ))

/-- The left side of every inequality of 𝓛 is linear: its value at x + c·v is its value at x
plus c times its value at v. -/
theorem FacetIneq.lhs_add_smul (ι : FacetIneq n R s) (x v : Forward n R s → ℝ) (c : ℝ) :
    ι.lhs (x + c • v) = ι.lhs x + c * ι.lhs v := by
  rcases ι with e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, _⟩
  · simp only [FacetIneq.lhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [FacetIneq.lhs]
  · simp only [FacetIneq.lhs, cutValue, sinkMargin_add, sourceMargin_add, sinkMargin_smul,
      sourceMargin_smul, sum_add_distrib, ← mul_sum]
    ring

/-! ### Admissible pairs -/

/-- For n ≥ 1 the set of sinks of an admissible pair is nonempty. -/
theorem AdmissibleCut.nonempty {A B : Finset (Fin n)} (hn : n ≠ 0) (h : AdmissibleCut n A B) :
    A.Nonempty := by
  rcases h with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨h, -⟩
  · exact card_pos.mp (by omega)
  · exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
  · exact h

/-- For n ≥ 1 the set of sources of an admissible pair is not the set of all sources. -/
theorem AdmissibleCut.ne_univ {A B : Finset (Fin n)} (hn : n ≠ 0) (h : AdmissibleCut n A B) :
    B ≠ univ := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h⟩ | ⟨-, -, -, h⟩
  · intro h
    have := congrArg (fun S : Finset (Fin n) => #S) h
    simp at this
    omega
  · rintro rfl
    simp at h
  · exact h

/-- For n ≥ 1 an admissible pair is neither (∅, ∅) nor (all sinks, all sources). -/
theorem AdmissibleCut.nontrivial {A B : Finset (Fin n)} (hn : n ≠ 0) (h : AdmissibleCut n A B) :
    ¬(A = ∅ ∧ B = ∅) ∧ ¬(A = univ ∧ B = univ) :=
  ⟨fun h' => (h.nonempty hn).ne_empty h'.1, fun h' => h.ne_univ hn h'.2⟩

/-- Let (A, B) and (A', B') be admissible pairs with n ≥ 2. Suppose every i ∈ A' and j ∉ B'
satisfy i ∈ A and j ∉ B, and every i ∉ A' and j ∈ B' satisfy i ∉ A and j ∈ B. Then
(A', B') = (A, B). In terms of the table `MacdonaldFlow.cutTable` of (A, B), this says that the
table is s on all of A' × B'ᶜ and 0 on all of A'ᶜ × B' only for (A', B') = (A, B). -/
theorem AdmissibleCut.eq_of_forall {A B A' B' : Finset (Fin n)} (hn : 2 ≤ n)
    (h : AdmissibleCut n A B) (h' : AdmissibleCut n A' B')
    (h₁ : ∀ i ∈ A', ∀ j ∉ B', i ∈ A ∧ j ∉ B) (h₂ : ∀ i ∉ A', ∀ j ∈ B', i ∉ A ∧ j ∈ B) :
    A' = A ∧ B' = B := by
  obtain ⟨i₀, hi₀⟩ := h'.nonempty (by omega)
  obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ B' := by
    by_contra! hc
    exact h'.ne_univ (by omega) (eq_univ_of_forall hc)
  have hA'A : A' ⊆ A := fun i hi => (h₁ i hi j₀ hj₀).1
  have hBB' : B ⊆ B' := fun j hj => by
    by_contra hj'
    exact (h₁ i₀ hi₀ j hj').2 hj
  rcases h' with ⟨hc, rfl⟩ | ⟨rfl, hc⟩ | ⟨-, hAu, hBn, -⟩
  · have hB : B = ∅ := subset_empty.mp hBB'
    subst hB
    rcases h with ⟨hc₁, -⟩ | ⟨-, hc₂⟩ | ⟨-, -, hBn, -⟩
    · exact ⟨eq_of_subset_of_card_le hA'A (by omega), rfl⟩
    · simp at hc₂
      omega
    · simp at hBn
  · have hA : A = univ := eq_univ_of_forall fun i => hA'A (mem_univ i)
    subst hA
    rcases h with ⟨hc₁, -⟩ | ⟨-, hc₂⟩ | ⟨-, hAu, -, -⟩
    · simp at hc₁
      omega
    · exact ⟨rfl, (eq_of_subset_of_card_le hBB' (by omega)).symm⟩
    · exact absurd rfl hAu
  · obtain ⟨i₁, hi₁⟩ : ∃ i, i ∉ A' := by
      by_contra! hc
      exact hAu (eq_univ_of_forall hc)
    obtain ⟨j₁, hj₁⟩ := hBn
    have hB'B : B' ⊆ B := fun j hj => (h₂ i₁ hi₁ j hj).2
    have hAA' : A ⊆ A' := fun i hi => by
      by_contra hi'
      exact (h₂ i hi' j₁ hj₁).1 hi
    exact ⟨Subset.antisymm hA'A hAA', Subset.antisymm hB'B hBB'⟩

/-! ### The description of the polytope -/

/-- A real forward vector x lies in the flow polytope 𝒫_{n,R,s} if and only if x is conserved
at the intermediate vertices and satisfies every inequality of 𝓛: x_e ≥ 0 on every forward
edge, x_d ≤ 1 on every direct edge, and the cut inequality of every admissible pair. This holds
for all n, R and s. The proof derives the remaining cut inequalities of
`MacdonaldFlow.mem_polytope_iff_cuts` from the margin bounds r_i(x) ≤ s·n (the cut ({i}, ∅))
and c_j(x) ≤ s·n (the cut (all sinks, all sources but j)). -/
theorem mem_polytope_iff_facetIneq (x : Forward n R s → ℝ) :
    x ∈ polytope n R s ↔ Conserved x ∧ ∀ ι : FacetIneq n R s, ι.lhs x ≤ ι.rhs := by
  rw [mem_polytope_iff_cuts]
  constructor
  · rintro ⟨⟨hnn, hcap, hc⟩, hcut⟩
    refine ⟨hc, ?_⟩
    rintro (e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, _⟩)
    · simpa [FacetIneq.lhs, FacetIneq.rhs] using hnn e
    · simpa [FacetIneq.lhs, FacetIneq.rhs] using hcap j i a
    · simpa [FacetIneq.lhs, FacetIneq.rhs, cutValue] using hcut A B
  · rintro ⟨hc, h⟩
    have hnn : ∀ e, 0 ≤ x e := fun e => by
      simpa [FacetIneq.lhs, FacetIneq.rhs] using h (.inl e)
    have hcap : ∀ j i a, x (direct j i a) ≤ 1 := fun j i a => by
      simpa [FacetIneq.lhs, FacetIneq.rhs] using h (.inr (.inl (j, i, a)))
    have hcut : ∀ A B, AdmissibleCut n A B → cutValue x A B ≤ s * #A * (n - #B) :=
      fun A B hAB => by simpa [FacetIneq.lhs, FacetIneq.rhs] using h (.inr (.inr ⟨(A, B), hAB⟩))
    have hr0 : ∀ i, 0 ≤ sinkMargin x i := sinkMargin_nonneg hnn
    have hc0 : ∀ j, 0 ≤ sourceMargin x j := sourceMargin_nonneg hnn
    have hsum := sum_margins x hc
    have hr : ∀ i, sinkMargin x i ≤ s * n := fun i => by
      have := hcut {i} ∅ (Or.inl ⟨card_singleton i, rfl⟩)
      simpa [cutValue] using this
    have hcol : ∀ j, sourceMargin x j ≤ s * n := fun j => by
      have hcard : #(univ.erase j) + 1 = n := by
        rw [card_erase_add_one (mem_univ j), card_univ, Fintype.card_fin]
      have hcj := hcut univ (univ.erase j) (Or.inr (Or.inl ⟨rfl, hcard⟩))
      have hcard' : (#(univ.erase j) : ℝ) + 1 = n := by exact_mod_cast hcard
      have he := add_sum_erase univ (sourceMargin x) (mem_univ j)
      have h1 : (n : ℝ) - #(univ.erase j) = 1 := by linarith
      simp only [cutValue, card_univ, Fintype.card_fin] at hcj
      rw [hsum, ← he, h1, mul_one] at hcj
      linarith
    refine ⟨⟨hnn, hcap, hc⟩, fun A B => ?_⟩
    rw [Fintype.card_fin]
    change cutValue x A B ≤ _
    have hcB : 0 ≤ ∑ j ∈ B, sourceMargin x j := sum_nonneg fun j _ => hc0 j
    have hcardB : (#B : ℝ) ≤ n := by exact_mod_cast (card_le_univ B).trans (by simp)
    by_cases hA : A = ∅
    · subst hA
      simp only [cutValue, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul]
      linarith
    by_cases hBu : B = univ
    · subst hBu
      have : ∑ i ∈ A, sinkMargin x i ≤ ∑ i, sinkMargin x i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hr0 i
      simp only [cutValue, card_univ, Fintype.card_fin, sub_self, mul_zero]
      linarith
    by_cases hB : B = ∅
    · subst hB
      have : ∑ i ∈ A, sinkMargin x i ≤ ∑ _i ∈ A, (s * n : ℝ) := sum_le_sum fun i _ => hr i
      simp only [cutValue, sum_empty, card_empty, Nat.cast_zero, sub_zero, sum_const,
        nsmul_eq_mul] at this ⊢
      linarith
    by_cases hAu : A = univ
    · subst hAu
      have hsplit := sum_compl_add_sum B (sourceMargin x)
      have : ∑ j ∈ Bᶜ, sourceMargin x j ≤ ∑ _j ∈ Bᶜ, (s * n : ℝ) := sum_le_sum fun j _ => hcol j
      simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin,
        Nat.cast_sub (card_le_univ B |>.trans (by simp) : #B ≤ n)] at this
      simp only [cutValue, card_univ, Fintype.card_fin]
      rw [hsum]
      nlinarith
    exact hcut A B (Or.inr (Or.inr ⟨nonempty_iff_ne_empty.mpr hA, hAu,
      nonempty_iff_ne_empty.mpr hB, hBu⟩))

/-! ### Counting the inequalities -/

/-- For n ≥ 2 there are (2ⁿ − 2)² + 2n admissible pairs: n with |A| = 1 and B = ∅, n with A
the set of all sinks and |B| = n − 1, and (2ⁿ − 2)² with A and B nonempty and proper. -/
theorem card_admissiblePair (hn : 2 ≤ n) :
    Fintype.card (AdmissiblePair n) = (2 ^ n - 2) ^ 2 + 2 * n := by
  rw [Fintype.card_subtype]
  have hfilter : (univ.filter fun p : Finset (Fin n) × Finset (Fin n) => AdmissibleCut n p.1 p.2) =
      (univ ×ˢ univ).filter (fun p : Finset (Fin n) × Finset (Fin n) => #p.1 = 1 ∧ p.2 = ∅) ∪
        ((univ ×ˢ univ).filter (fun p : Finset (Fin n) × Finset (Fin n) =>
            p.1 = univ ∧ #p.2 + 1 = n) ∪
          (univ ×ˢ univ).filter (fun p : Finset (Fin n) × Finset (Fin n) =>
            (p.1.Nonempty ∧ p.1 ≠ univ) ∧ (p.2.Nonempty ∧ p.2 ≠ univ))) := by
    rw [univ_product_univ, ← filter_or, ← filter_or]
    refine filter_congr fun p _ => ?_
    simp only [AdmissibleCut, and_assoc]
  rw [hfilter, card_union_of_disjoint, card_union_of_disjoint,
    filter_product (fun A : Finset (Fin n) => #A = 1) (fun B : Finset (Fin n) => B = ∅),
    filter_product (fun A : Finset (Fin n) => A = univ) (fun B : Finset (Fin n) => #B + 1 = n),
    filter_product (fun A : Finset (Fin n) => A.Nonempty ∧ A ≠ univ)
      (fun B : Finset (Fin n) => B.Nonempty ∧ B ≠ univ),
    card_product, card_product, card_product]
  · have h₁ : #(univ.filter fun A : Finset (Fin n) => #A = 1) = n := by
      have : (univ.filter fun A : Finset (Fin n) => #A = 1) = powersetCard 1 univ := by
        ext A
        simp
      rw [this, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_one_right]
    have h₂ : #(univ.filter fun B : Finset (Fin n) => #B + 1 = n) = n := by
      have : (univ.filter fun B : Finset (Fin n) => #B + 1 = n) = powersetCard (n - 1) univ := by
        ext B
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard_univ]
        omega
      rw [this, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm (by omega),
        Nat.choose_one_right]
    have h₃ : #(univ.filter fun A : Finset (Fin n) => A.Nonempty ∧ A ≠ univ) = 2 ^ n - 2 := by
      have hne : (univ : Finset (Fin n)) ≠ ∅ := (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩).ne_empty
      have : (univ.filter fun A : Finset (Fin n) => A.Nonempty ∧ A ≠ univ) =
          ((univ : Finset (Finset (Fin n))).erase ∅).erase univ := by
        ext A
        simp [nonempty_iff_ne_empty, and_comm]
      rw [this, card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]
      omega
    have h₀ : #(univ.filter fun B : Finset (Fin n) => B = ∅) = 1 := by
      rw [filter_eq' univ ∅]
      simp
    have h₄ : #(univ.filter fun A : Finset (Fin n) => A = univ) = 1 := by
      rw [filter_eq' univ univ]
      simp
    rw [h₀, h₁, h₂, h₃, h₄]
    ring
  · rw [disjoint_filter]
    rintro ⟨A, B⟩ _ ⟨hA, -⟩ ⟨⟨-, hA'⟩, -⟩
    exact hA' hA
  · rw [disjoint_union_right, disjoint_filter, disjoint_filter]
    constructor
    · rintro ⟨A, B⟩ _ ⟨-, hB⟩ ⟨-, hB'⟩
      subst hB
      simp at hB'
      omega
    · rintro ⟨A, B⟩ _ ⟨-, hB⟩ ⟨-, hB', -⟩
      subst hB
      simp at hB'

/-- For n ≥ 2 the family 𝓛 has 2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n inequalities: one for
each of the n·R + R·n boundary edges, the R(R − 1) internal edges and the n²·s direct edges,
one for each of the n²·s direct edges again, and one for each admissible pair. -/
theorem card_facetIneq (hn : 2 ≤ n) :
    Fintype.card (FacetIneq n R s) =
      2 * n * R + R * (R - 1) + 2 * n ^ 2 * s + (2 ^ n - 2) ^ 2 + 2 * n := by
  simp only [FacetIneq, Forward, Fintype.card_sum]
  rw [card_internal, card_admissiblePair hn]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### Margin bounds and strict cuts from positive flows -/

/-- For a nonnegative forward vector, every sink margin is at most the total of the vector over
all forward edges. -/
theorem sinkMargin_le_sum {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) (i : Fin n) :
    sinkMargin x i ≤ ∑ e, x e :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hx e

/-- For a nonnegative forward vector, every source margin is at most the total of the vector over
all forward edges. -/
theorem sourceMargin_le_sum {x : Forward n R s → ℝ} (hx : ∀ e, 0 ≤ x e) (j : Fin n) :
    sourceMargin x j ≤ ∑ e, x e :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hx e

/-- Let n, R, s ≥ 1 and let x be a nonnegative forward vector that is positive on every edge
except possibly e₀. Then every sink margin of x is positive: sink i has the two distinct edges
from the first intermediate vertex and from the first source at level 0, and one of them is not
e₀. -/
theorem sinkMargin_pos_of_pos (hn : n ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) {x : Forward n R s → ℝ}
    (hx : ∀ e, 0 ≤ x e) (e₀ : Forward n R s) (hpos : ∀ e, e ≠ e₀ → 0 < x e) (i : Fin n) :
    0 < sinkMargin x i := by
  have h₁ : x (.inr (.inl (⟨0, Nat.pos_of_ne_zero hR⟩, i))) ≤ sinkMargin x i :=
    le_sinkMargin hx rfl
  have h₂ : x (direct ⟨0, Nat.pos_of_ne_zero hn⟩ i ⟨0, Nat.pos_of_ne_zero hs⟩) ≤
      sinkMargin x i := le_sinkMargin hx rfl
  by_cases h : (.inr (.inl (⟨0, Nat.pos_of_ne_zero hR⟩, i)) : Forward n R s) = e₀
  · have : direct ⟨0, Nat.pos_of_ne_zero hn⟩ i ⟨0, Nat.pos_of_ne_zero hs⟩ ≠ e₀ := by
      rw [← h]
      simp [direct]
    linarith [hpos _ this]
  · linarith [hpos _ h]

/-- Let n, R, s ≥ 1 and let x be a nonnegative forward vector that is positive on every edge
except possibly e₀. Then every source margin of x is positive. -/
theorem sourceMargin_pos_of_pos (hn : n ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) {x : Forward n R s → ℝ}
    (hx : ∀ e, 0 ≤ x e) (e₀ : Forward n R s) (hpos : ∀ e, e ≠ e₀ → 0 < x e) (j : Fin n) :
    0 < sourceMargin x j := by
  have h₁ : x (.inl (j, ⟨0, Nat.pos_of_ne_zero hR⟩)) ≤ sourceMargin x j :=
    le_sourceMargin hx rfl
  have h₂ : x (direct j ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hs⟩) ≤
      sourceMargin x j := le_sourceMargin hx rfl
  by_cases h : (.inl (j, ⟨0, Nat.pos_of_ne_zero hR⟩) : Forward n R s) = e₀
  · have : direct j ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hs⟩ ≠ e₀ := by
      rw [← h]
      simp [direct]
    linarith [hpos _ this]
  · linarith [hpos _ h]

/-- Let n, R, s ≥ 1 and let x be a conserved nonnegative forward vector that is positive on every
edge except possibly e₀, with total less than 1. Then x satisfies every inequality of 𝓛 other
than x_{e₀} ≥ 0 strictly. The margins of x are positive and below 1 ≤ s, so the rank-one table
r_i c_j / ∑_j c_j has entries strictly between 0 and s and makes every admissible cut strict. -/
theorem lhs_lt_of_pos (hn : n ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) {x : Forward n R s → ℝ}
    (hx : Conserved x) (hnn : ∀ e, 0 ≤ x e) (e₀ : Forward n R s)
    (hpos : ∀ e, e ≠ e₀ → 0 < x e) (hsum : ∑ e, x e < 1) (κ : FacetIneq n R s)
    (hκ : κ ≠ .inl e₀) : κ.lhs x < κ.rhs := by
  rcases κ with e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, hAB⟩
  · have he : e ≠ e₀ := fun h => hκ (by rw [h])
    simpa [FacetIneq.lhs, FacetIneq.rhs] using hpos e he
  · simp only [FacetIneq.lhs, FacetIneq.rhs]
    exact (single_le_sum (fun e _ => hnn e) (mem_univ _)).trans_lt hsum
  · simp only [FacetIneq.lhs, FacetIneq.rhs]
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
    obtain ⟨y, hy, hyr, hyc⟩ := Table.exists_mem_Ioo_of_pos
      (sinkMargin_pos_of_pos hn hR hs hnn e₀ hpos) (sourceMargin_pos_of_pos hn hR hs hnn e₀ hpos)
      (sum_margins x hx) (K := s) fun i => by linarith [sinkMargin_le_sum hnn i]
    exact cutValue_lt_of_table hn hy hyr hyc A B (hAB.nontrivial hn).1 (hAB.nontrivial hn).2

/-! ### A positive conserved flow -/

/-- The constant A₀ := R(R − 1) + 1, one more than the number of internal edges. -/
def baseLevel (R : ℕ) : ℝ := Fintype.card (Internal R) + 1

/-- The constant A₀ is positive. -/
theorem baseLevel_pos (R : ℕ) : 0 < baseLevel R := by
  unfold baseLevel
  positivity

/-- A positive conserved forward vector. It is A₀ + d⁺(t)/n on each edge from a source to the
intermediate vertex t and A₀ + d⁻(t)/n on each edge from t to a sink, where d⁺(t) and d⁻(t) are
the numbers of internal edges leaving and entering t and A₀ := R(R − 1) + 1 is
`MacdonaldFlow.baseLevel`. It is 1 on every internal edge and 1/2 on every direct edge. -/
def baseFlow (n R s : ℕ) : Forward n R s → ℝ
  | .inl (_, t) => baseLevel R + (#{p : Internal R | p.1.1.1 = t} : ℝ) / n
  | .inr (.inl (t, _)) => baseLevel R + (#{p : Internal R | p.1.1.2 = t} : ℝ) / n
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1 / 2

/-- The base flow is 1/2 on every direct edge. -/
theorem baseFlow_direct (j i : Fin n) (a : Fin s) : baseFlow n R s (direct j i a) = 1 / 2 := rfl

/-- For n ≥ 1 the vector `MacdonaldFlow.baseFlow` is conserved: at the intermediate vertex t both
the inflow and the outflow equal n·A₀ + d⁺(t) + d⁻(t). -/
theorem conserved_baseFlow (hn : n ≠ 0) : Conserved (baseFlow n R s) := by
  rw [conserved_iff]
  intro t
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [baseFlow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole]
  field_simp
  ring

/-- The base flow is positive on every forward edge. -/
theorem baseFlow_pos (e : Forward n R s) : 0 < baseFlow n R s e := by
  have := baseLevel_pos R
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp only [baseFlow] <;> positivity

/-- The base flow is at least A₀ on every edge from a source to an intermediate vertex. -/
theorem baseLevel_le_baseFlow_inl (j : Fin n) (t : Fin R) :
    baseLevel R ≤ baseFlow n R s (.inl (j, t)) := by
  simp only [baseFlow]
  have : (0 : ℝ) ≤ (#{p : Internal R | p.1.1.1 = t} : ℝ) / n := by positivity
  linarith

/-- The base flow is at least A₀ on every edge from an intermediate vertex to a sink. -/
theorem baseLevel_le_baseFlow_inr (t : Fin R) (i : Fin n) :
    baseLevel R ≤ baseFlow n R s (.inr (.inl (t, i))) := by
  simp only [baseFlow]
  have : (0 : ℝ) ≤ (#{p : Internal R | p.1.1.2 = t} : ℝ) / n := by positivity
  linarith

/-- For n ≥ 1 every value of `MacdonaldFlow.baseFlow` is less than 2·A₀. -/
theorem baseFlow_lt (hn : n ≠ 0) (e : Forward n R s) : baseFlow n R s e < 2 * baseLevel R := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hA := baseLevel_pos R
  have key : ∀ S : Finset (Internal R), (#S : ℝ) / n < baseLevel R := fun S => by
    have h₁ : (#S : ℝ) / n ≤ #S := div_le_self (Nat.cast_nonneg _) hn'
    have h₂ : (#S : ℝ) ≤ Fintype.card (Internal R) := by exact_mod_cast card_le_univ S
    unfold baseLevel
    linarith
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp only [baseFlow]
  · linarith [key {p : Internal R | p.1.1.1 = t}]
  · linarith [key {p : Internal R | p.1.1.2 = t}]
  · unfold baseLevel
    have : (0 : ℝ) ≤ Fintype.card (Internal R) := Nat.cast_nonneg _
    linarith
  · unfold baseLevel
    have : (0 : ℝ) ≤ Fintype.card (Internal R) := Nat.cast_nonneg _
    linarith

/-- The scale 1/(4(M + 1)) used for the witnesses, where M is the total of
`MacdonaldFlow.baseFlow`. -/
def witnessScale (n R s : ℕ) : ℝ := 1 / (4 * (∑ e, baseFlow n R s e + 1))

/-- The total M of the base flow over all forward edges is nonnegative. -/
theorem sum_baseFlow_nonneg : 0 ≤ ∑ e, baseFlow n R s e :=
  sum_nonneg fun e _ => (baseFlow_pos e).le

/-- The witness scale δ := 1/(4(M + 1)) is positive. -/
theorem witnessScale_pos : 0 < witnessScale n R s := by
  have := sum_baseFlow_nonneg (n := n) (R := R) (s := s)
  unfold witnessScale
  positivity

/-- The witness scale δ is at most 1/4. -/
theorem witnessScale_le : witnessScale n R s ≤ 1 / 4 := by
  have := sum_baseFlow_nonneg (n := n) (R := R) (s := s)
  unfold witnessScale
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The witness scale δ times the total M of the base flow is less than 1/4. -/
theorem witnessScale_mul_lt : witnessScale n R s * ∑ e, baseFlow n R s e < 1 / 4 := by
  have := sum_baseFlow_nonneg (n := n) (R := R) (s := s)
  unfold witnessScale
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  linarith

/-! ### Detours -/

/-- The vector that is 1/n on each edge from a source to the intermediate vertex t if v = t, and
0 elsewhere. -/
def inSpread (v : Vertex n R) : Forward n R s → ℝ
  | .inl (_, t) => if v = .inr (.inl t) then 1 / n else 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 0

/-- The vector that is 1/n on each edge from the intermediate vertex t to a sink if v = t, and 0
elsewhere. -/
def outSpread (v : Vertex n R) : Forward n R s → ℝ
  | .inl _ => 0
  | .inr (.inl (t, _)) => if v = .inr (.inl t) then 1 / n else 0
  | .inr (.inr _) => 0

/-- `MacdonaldFlow.inSpread` is nonnegative. -/
theorem inSpread_nonneg (v : Vertex n R) (e : Forward n R s) : 0 ≤ inSpread v e := by
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp only [inSpread] <;> (try split_ifs) <;>
    positivity

/-- `MacdonaldFlow.outSpread` is nonnegative. -/
theorem outSpread_nonneg (v : Vertex n R) (e : Forward n R s) : 0 ≤ outSpread v e := by
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp only [outSpread] <;> (try split_ifs) <;>
    positivity

/-- `MacdonaldFlow.inSpread` sends nothing out of any intermediate vertex. -/
theorem outflow_inSpread (v : Vertex n R) (t : Fin R) :
    outflow (inSpread (s := s) v) (.inr (.inl t)) = 0 := by
  rw [outflow_mid]
  simp [inSpread]

/-- For n ≥ 1, `MacdonaldFlow.inSpread v` brings a total of 1 into the intermediate vertex t
if v = t, and 0 otherwise. -/
theorem inflow_inSpread (hn : n ≠ 0) (v : Vertex n R) (t : Fin R) :
    inflow (inSpread (s := s) v) (.inr (.inl t)) = if v = .inr (.inl t) then 1 else 0 := by
  rw [inflow_mid]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  by_cases h : v = .inr (.inl t) <;> simp [inSpread, h, hn']

/-- For n ≥ 1, `MacdonaldFlow.outSpread v` sends a total of 1 out of the intermediate vertex t
if v = t, and 0 otherwise. -/
theorem outflow_outSpread (hn : n ≠ 0) (v : Vertex n R) (t : Fin R) :
    outflow (outSpread (s := s) v) (.inr (.inl t)) = if v = .inr (.inl t) then 1 else 0 := by
  rw [outflow_mid]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  by_cases h : v = .inr (.inl t) <;> simp [outSpread, h, hn']

/-- `MacdonaldFlow.outSpread` brings nothing into any intermediate vertex. -/
theorem inflow_outSpread (v : Vertex n R) (t : Fin R) :
    inflow (outSpread (s := s) v) (.inr (.inl t)) = 0 := by
  rw [inflow_mid]
  simp [outSpread]

/-- The detour of a forward edge e: the indicator of e, plus 1/n on each edge from a source into
the start of e if e starts at an intermediate vertex, plus 1/n on each edge from the end of e to
a sink if e ends at an intermediate vertex. -/
def detour (e : Forward n R s) : Forward n R s → ℝ :=
  Pi.single e 1 + inSpread ((graph n R s).src (.inl e)) + outSpread ((graph n R s).dst (.inl e))

/-- For n ≥ 1 the detour of every forward edge is conserved. -/
theorem conserved_detour (hn : n ≠ 0) (e : Forward n R s) : Conserved (detour e) := by
  intro t
  simp only [detour, outflow_add, inflow_add, outflow_single, inflow_single, outflow_inSpread,
    inflow_inSpread hn, outflow_outSpread hn, inflow_outSpread]
  ring

/-- The detour of e is 1 on e itself, since the spread parts vanish on e. -/
theorem detour_self (e : Forward n R s) : detour e e = 1 := by
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp [detour, inSpread, outSpread, graph]

/-- Every detour is nonnegative. -/
theorem detour_nonneg (e e' : Forward n R s) : 0 ≤ detour e e' := by
  have h₁ : (0 : ℝ) ≤ (Pi.single e (1 : ℝ) : Forward n R s → ℝ) e' := by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have h₂ := inSpread_nonneg ((graph n R s).src (.inl e)) e'
  have h₃ := outSpread_nonneg ((graph n R s).dst (.inl e)) e'
  simp only [detour, Pi.add_apply]
  linarith

/-- For n ≥ 2 and forward edges e' ≠ e, the base flow on e times the detour of e at e' is less
than the base flow on e'. So subtracting (base flow on e) · (detour of e) from the base flow
leaves every edge other than e positive. -/
theorem detour_bound (hn : 2 ≤ n) {e e' : Forward n R s} (h : e' ≠ e) :
    baseFlow n R s e * detour e e' < baseFlow n R s e' := by
  have hb := baseFlow_pos e
  have hb2 := baseFlow_lt (by omega) e
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA := baseLevel_pos R
  have hhalf : baseFlow n R s e * (1 / n) < baseLevel R := by
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    have : 2 * baseLevel R ≤ n * baseLevel R := mul_le_mul_of_nonneg_right hn' hA.le
    linarith
  simp only [detour, Pi.add_apply, Pi.single_eq_of_ne h, zero_add]
  rcases e' with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩
  · have := baseLevel_le_baseFlow_inl (n := n) (s := s) j t
    simp only [inSpread, outSpread, add_zero]
    split_ifs
    · linarith
    · rw [mul_zero]
      exact baseFlow_pos _
  · have := baseLevel_le_baseFlow_inr (n := n) (s := s) t i
    simp only [inSpread, outSpread, zero_add]
    split_ifs
    · linarith
    · rw [mul_zero]
      exact baseFlow_pos _
  · simp only [inSpread, outSpread, add_zero, mul_zero]
    exact baseFlow_pos _
  · simp only [inSpread, outSpread, add_zero, mul_zero]
    exact baseFlow_pos _

/-! ### Routing through an intermediate vertex -/

/-- The forward vector that sends β_j from each source j to the intermediate vertex v and α_i
from v to each sink i, and is 0 on every other edge. -/
def route (v : Fin R) (α β : Fin n → ℝ) : Forward n R s → ℝ
  | .inl (j, t) => if t = v then β j else 0
  | .inr (.inl (t, i)) => if t = v then α i else 0
  | .inr (.inr _) => 0

/-- The sink margins of the routed vector are α. -/
@[simp] theorem sinkMargin_route (v : Fin R) (α β : Fin n → ℝ) (i : Fin n) :
    sinkMargin (route (s := s) v α β) i = α i := by
  simp [sinkMargin_eq, route, direct]

/-- The source margins of the routed vector are β. -/
@[simp] theorem sourceMargin_route (v : Fin R) (α β : Fin n → ℝ) (j : Fin n) :
    sourceMargin (route (s := s) v α β) j = β j := by
  simp [sourceMargin_eq, route, direct]

/-- The routed vector is conserved when the totals of α and β agree. -/
theorem conserved_route (v : Fin R) {α β : Fin n → ℝ} (h : ∑ i, α i = ∑ j, β j) :
    Conserved (route (s := s) v α β) := by
  rw [conserved_iff]
  intro t
  by_cases ht : t = v <;> simp [route, ht, h]

/-- The routed vector of nonnegative α and β is nonnegative. -/
theorem route_nonneg (v : Fin R) {α β : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (e : Forward n R s) : 0 ≤ route v α β e := by
  rcases e with ⟨j, t⟩ | ⟨t, i⟩ | p | ⟨j, i, a⟩ <;> simp only [route] <;> (try split_ifs) <;>
    simp [hα, hβ]

/-- Let R ≥ 1, let w be a conserved forward vector, and let ρ and σ be vectors with equal totals
that bound the margins of w from above. Adding the route through the first intermediate vertex
of ρ − r(w) and σ − c(w) gives a conserved vector x with margins ρ and σ, with x ≥ w, and with
x = w on every direct edge. -/
theorem exists_route (hR : R ≠ 0) {w : Forward n R s → ℝ} (hw : Conserved w) {ρ σ : Fin n → ℝ}
    (hsum : ∑ i, ρ i = ∑ j, σ j) (hρ : ∀ i, sinkMargin w i ≤ ρ i)
    (hσ : ∀ j, sourceMargin w j ≤ σ j) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ sinkMargin x = ρ ∧ sourceMargin x = σ ∧
      (∀ e, w e ≤ x e) ∧ ∀ j i a, x (direct j i a) = w (direct j i a) := by
  have hroute : ∑ i, (ρ i - sinkMargin w i) = ∑ j, (σ j - sourceMargin w j) := by
    rw [sum_sub_distrib, sum_sub_distrib, hsum, sum_margins w hw]
  set v : Fin R := ⟨0, Nat.pos_of_ne_zero hR⟩
  refine ⟨w + route v (fun i => ρ i - sinkMargin w i) (fun j => σ j - sourceMargin w j),
    hw.add (conserved_route v hroute), ?_, ?_, fun e => ?_, fun j i a => ?_⟩
  · funext i
    simp
  · funext j
    simp
  · have := route_nonneg v (fun i => sub_nonneg.mpr (hρ i)) (fun j => sub_nonneg.mpr (hσ j)) e
    simp only [Pi.add_apply]
    linarith
  · simp [route, direct]

/-! ### Indicators of direct edges -/

/-- The indicator vector of a direct edge is conserved, since it vanishes on every edge at an
intermediate vertex. -/
theorem conserved_single_direct (j i : Fin n) (a : Fin s) :
    Conserved (Pi.single (direct j i a : Forward n R s) (1 : ℝ)) :=
  conserved_of_eq_zero (fun _ _ => Pi.single_eq_of_ne (by simp [direct]) _)
    (fun _ _ => Pi.single_eq_of_ne (by simp [direct]) _)
    (fun _ => Pi.single_eq_of_ne (by simp [direct]) _)

/-- The indicator vector of the direct edge from source j to sink i has sink margin 1 at i and
0 elsewhere. -/
@[simp] theorem sinkMargin_single_direct (j i : Fin n) (a : Fin s) (i' : Fin n) :
    sinkMargin (Pi.single (direct j i a : Forward n R s) (1 : ℝ)) i' = if i = i' then 1 else 0 := by
  rw [sinkMargin, inflow_single]
  simp [graph, direct]

/-- The indicator vector of the direct edge from source j to sink i has source margin 1 at j
and 0 elsewhere. -/
@[simp] theorem sourceMargin_single_direct (j i : Fin n) (a : Fin s) (j' : Fin n) :
    sourceMargin (Pi.single (direct j i a : Forward n R s) (1 : ℝ)) j' =
      if j = j' then 1 else 0 := by
  rw [sourceMargin, outflow_single]
  simp [graph, direct]

/-! ### The table of an admissible cut -/

/-- The n × n table of a pair (A, B): K on A × Bᶜ, 0 on Aᶜ × B, and K/2 elsewhere. -/
def cutTable (K : ℝ) (A B : Finset (Fin n)) (p : Fin n × Fin n) : ℝ :=
  if p.1 ∈ A ∧ p.2 ∉ B then K else if p.1 ∉ A ∧ p.2 ∈ B then 0 else K / 2

/-- For K ≥ 0 every entry of the table of (A, B) lies in [0, K]. -/
theorem cutTable_mem {K : ℝ} (hK : 0 ≤ K) (A B : Finset (Fin n)) (p : Fin n × Fin n) :
    0 ≤ cutTable K A B p ∧ cutTable K A B p ≤ K := by
  unfold cutTable
  split_ifs <;> constructor <;> linarith

/-- For n ≥ 1 and an admissible pair (A, B), every row sum of the table of (A, B) is at least
K/2. -/
theorem row_cutTable_ge (hn : n ≠ 0) {A B : Finset (Fin n)} (h : AdmissibleCut n A B) {K : ℝ}
    (hK : 0 ≤ K) (i : Fin n) : K / 2 ≤ Table.row (cutTable K A B) i := by
  obtain ⟨j, hj⟩ : ∃ j, K / 2 ≤ cutTable K A B (i, j) := by
    by_cases hi : i ∈ A
    · refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩
      simp only [cutTable, hi, true_and, not_true_eq_false, false_and, ite_false]
      split_ifs <;> linarith
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
        by_contra! hc
        exact h.ne_univ hn (eq_univ_of_forall hc)
      exact ⟨j, by simp [cutTable, hi, hj]⟩
  exact hj.trans (single_le_sum (fun j _ => (cutTable_mem hK A B (i, j)).1) (mem_univ j))

/-- For n ≥ 1 and an admissible pair (A, B), every column sum of the table of (A, B) is at
least K/2. -/
theorem col_cutTable_ge (hn : n ≠ 0) {A B : Finset (Fin n)} (h : AdmissibleCut n A B) {K : ℝ}
    (hK : 0 ≤ K) (j : Fin n) : K / 2 ≤ Table.col (cutTable K A B) j := by
  obtain ⟨i, hi⟩ : ∃ i, K / 2 ≤ cutTable K A B (i, j) := by
    by_cases hj : j ∈ B
    · obtain ⟨i, hi⟩ := h.nonempty hn
      exact ⟨i, by simp [cutTable, hi, hj]⟩
    · refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩
      simp only [cutTable, hj, not_false_eq_true, and_true, and_false, ite_false]
      split_ifs <;> linarith
  exact hi.trans (single_le_sum (fun i _ => (cutTable_mem hK A B (i, j)).1) (mem_univ i))

/-- The margins of the table of (A, B) satisfy the cut inequality of (A, B) with equality. -/
theorem cut_cutTable (K : ℝ) (A B : Finset (Fin n)) :
    ∑ i ∈ A, Table.row (cutTable K A B) i - ∑ j ∈ B, Table.col (cutTable K A B) j =
      K * #A * (n - #B) := by
  rw [Table.sum_row_sub_sum_col]
  have h₁ : ∑ i ∈ A, ∑ j ∈ Bᶜ, cutTable K A B (i, j) = ∑ _i ∈ A, ∑ _j ∈ Bᶜ, K :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      simp [cutTable, hi, mem_compl.mp hj]
  have h₂ : ∑ i ∈ Aᶜ, ∑ j ∈ B, cutTable K A B (i, j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [cutTable, mem_compl.mp hi, hj]
  rw [h₁, h₂, Table.sum_rect, Fintype.card_fin, sub_zero]

/-- For n ≥ 2, K > 0 and admissible pairs (A, B) ≠ (A', B'), the margins of the table of (A, B)
satisfy the cut inequality of (A', B') strictly. -/
theorem cut_cutTable_lt (hn : 2 ≤ n) {K : ℝ} (hK : 0 < K) {A B A' B' : Finset (Fin n)}
    (h : AdmissibleCut n A B) (h' : AdmissibleCut n A' B') (hne : ¬(A' = A ∧ B' = B)) :
    ∑ i ∈ A', Table.row (cutTable K A B) i - ∑ j ∈ B', Table.col (cutTable K A B) j <
      K * #A' * (n - #B') := by
  have key := Table.cut_lt_of_exists (fun p => cutTable_mem hK.le A B p) A' B' ?_
  · rwa [Fintype.card_fin] at key
  by_contra hno
  apply hne
  refine h.eq_of_forall hn h' (fun i hi j hj => ?_) (fun i hi j hj => ?_)
  · by_contra hc
    refine hno (Or.inl ⟨i, hi, j, hj, ?_⟩)
    unfold cutTable
    split_ifs with h₁ h₂
    · exact absurd h₁ hc
    · exact hK
    · linarith
  · by_contra hc
    refine hno (Or.inr ⟨i, hi, j, hj, ?_⟩)
    unfold cutTable
    split_ifs <;> linarith

/-! ### Witnesses -/

/-- For n ≥ 2, R ≥ 1 and s ≥ 1 and every forward edge e₀ there is a conserved forward vector x
with x_{e₀} = 0 that satisfies every other inequality of 𝓛 strictly. It is a multiple of the
base flow minus (base flow on e₀) times the detour of e₀. -/
theorem exists_witness_nonneg (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (e₀ : Forward n R s) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ x e₀ = 0 ∧
      ∀ κ : FacetIneq n R s, κ ≠ .inl e₀ → κ.lhs x < κ.rhs := by
  have hb : Conserved (baseFlow n R s) := conserved_baseFlow (by omega)
  have hδ : 0 < witnessScale n R s := witnessScale_pos
  have hδM := witnessScale_mul_lt (n := n) (R := R) (s := s)
  have hxe : ∀ e, (witnessScale n R s • (baseFlow n R s - baseFlow n R s e₀ • detour e₀)) e =
      witnessScale n R s * (baseFlow n R s e - baseFlow n R s e₀ * detour e₀ e) := fun e => rfl
  set x := witnessScale n R s • (baseFlow n R s - baseFlow n R s e₀ • detour e₀) with hx
  have hx0 : x e₀ = 0 := by
    rw [hxe, detour_self]
    ring
  have hpos : ∀ e, e ≠ e₀ → 0 < x e := fun e he => by
    rw [hxe]
    exact mul_pos hδ (by linarith [detour_bound (R := R) (s := s) hn he])
  have hnn : ∀ e, 0 ≤ x e := fun e => by
    by_cases he : e = e₀
    · rw [he, hx0]
    · exact (hpos e he).le
  have hle : ∀ e, x e ≤ witnessScale n R s * baseFlow n R s e := fun e => by
    rw [hxe]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (baseFlow_pos e₀).le (detour_nonneg e₀ e))) hδ.le
  have hsum : ∑ e, x e < 1 := by
    calc ∑ e, x e ≤ ∑ e, witnessScale n R s * baseFlow n R s e := sum_le_sum fun e _ => hle e
      _ = witnessScale n R s * ∑ e, baseFlow n R s e := (mul_sum _ _ _).symm
      _ < 1 := by linarith
  have hxc : Conserved x := (hb.sub ((conserved_detour (by omega) e₀).smul _)).smul _
  exact ⟨x, hxc, hx0, fun κ hκ =>
    lhs_lt_of_pos (by omega) (by omega) (by omega) hxc hnn e₀ hpos hsum κ hκ⟩

/-- For n ≥ 2, R ≥ 1 and s ≥ 1 and every direct edge d₀ there is a conserved forward vector x
with x_{d₀} = 1 that satisfies every other inequality of 𝓛 strictly. Every margin of x equals
3n/4, so the constant table 3/4 makes every admissible cut strict. -/
theorem exists_witness_cap (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (j₀ i₀ : Fin n) (a₀ : Fin s) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ x (direct j₀ i₀ a₀) = 1 ∧
      ∀ κ : FacetIneq n R s, κ ≠ .inr (.inl (j₀, i₀, a₀)) → κ.lhs x < κ.rhs := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hb : Conserved (baseFlow n R s) := conserved_baseFlow hn0
  have hbnn : ∀ e, 0 ≤ baseFlow n R s e := fun e => (baseFlow_pos e).le
  have hδ : 0 < witnessScale n R s := witnessScale_pos
  have hδ4 := witnessScale_le (n := n) (R := R) (s := s)
  have hδM := witnessScale_mul_lt (n := n) (R := R) (s := s)
  have hw : Conserved (witnessScale n R s • baseFlow n R s +
      (1 - witnessScale n R s / 2) • Pi.single (direct j₀ i₀ a₀ : Forward n R s) 1) :=
    (hb.smul _).add ((conserved_single_direct j₀ i₀ a₀).smul _)
  obtain ⟨x, hxc, hxr, hxc', hxge, hxd⟩ := exists_route (by omega) hw
    (ρ := fun _ => 3 * n / 4) (σ := fun _ => 3 * n / 4) rfl
    (fun i => by
      have := (mul_le_mul_of_nonneg_left (sinkMargin_le_sum hbnn i) hδ.le).trans_lt hδM
      simp only [sinkMargin_add, sinkMargin_smul, sinkMargin_single_direct]
      split_ifs <;> linarith)
    (fun j => by
      have := (mul_le_mul_of_nonneg_left (sourceMargin_le_sum hbnn j) hδ.le).trans_lt hδM
      simp only [sourceMargin_add, sourceMargin_smul, sourceMargin_single_direct]
      split_ifs <;> linarith)
  have hxpos : ∀ e, 0 < x e := fun e => by
    have h₁ : (0 : ℝ) ≤ (Pi.single (direct j₀ i₀ a₀) (1 : ℝ) : Forward n R s → ℝ) e := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ 1 - witnessScale n R s / 2 by linarith) h₁
    have h₃ := mul_pos hδ (baseFlow_pos e)
    have := hxge e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  refine ⟨x, hxc, ?_, ?_⟩
  · rw [hxd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baseFlow_direct, Pi.single_eq_same]
    ring
  · rintro (e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, hAB⟩) hκ
    · simpa [FacetIneq.lhs, FacetIneq.rhs] using hxpos e
    · simp only [FacetIneq.lhs, FacetIneq.rhs]
      have hne : (direct j i a : Forward n R s) ≠ direct j₀ i₀ a₀ := by
        intro h
        apply hκ
        simp only [direct, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      rw [hxd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baseFlow_direct,
        Pi.single_eq_of_ne hne, mul_zero, add_zero]
      linarith
    · simp only [FacetIneq.lhs, FacetIneq.rhs]
      refine cutValue_lt_of_table hn0 (y := fun _ => 3 / 4) (fun _ => ⟨by norm_num, by linarith⟩)
        ?_ ?_ A B (hAB.nontrivial hn0).1 (hAB.nontrivial hn0).2
      · rw [hxr]
        funext i
        simp [Table.row]
        ring
      · rw [hxc']
        funext j
        simp [Table.col]
        ring

/-- For n ≥ 2, R ≥ 1 and s ≥ 1 and every admissible pair (A, B) there is a conserved forward
vector x that satisfies the cut inequality of (A, B) with equality and every other inequality of
𝓛 strictly. The margins of x are those of the table `MacdonaldFlow.cutTable` of (A, B). -/
theorem exists_witness_cut (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) {A B : Finset (Fin n)}
    (hAB : AdmissibleCut n A B) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ cutValue x A B = s * #A * (n - #B) ∧
      ∀ κ : FacetIneq n R s, κ ≠ .inr (.inr ⟨(A, B), hAB⟩) → κ.lhs x < κ.rhs := by
  have hn0 : n ≠ 0 := by omega
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hb : Conserved (baseFlow n R s) := conserved_baseFlow hn0
  have hbnn : ∀ e, 0 ≤ baseFlow n R s e := fun e => (baseFlow_pos e).le
  have hδ : 0 < witnessScale n R s := witnessScale_pos
  have hδ4 := witnessScale_le (n := n) (R := R) (s := s)
  have hδM := witnessScale_mul_lt (n := n) (R := R) (s := s)
  obtain ⟨x, hxc, hxr, hxc', hxge, hxd⟩ := exists_route (by omega) (hb.smul (witnessScale n R s))
    (ρ := Table.row (cutTable s A B)) (σ := Table.col (cutTable s A B))
    (by simp only [Table.row, Table.col]; exact sum_comm)
    (fun i => by
      have := (mul_le_mul_of_nonneg_left (sinkMargin_le_sum hbnn i) hδ.le).trans_lt hδM
      have := row_cutTable_ge hn0 hAB (K := s) (by positivity) i
      rw [sinkMargin_smul]
      linarith)
    (fun j => by
      have := (mul_le_mul_of_nonneg_left (sourceMargin_le_sum hbnn j) hδ.le).trans_lt hδM
      have := col_cutTable_ge hn0 hAB (K := s) (by positivity) j
      rw [sourceMargin_smul]
      linarith)
  have hxpos : ∀ e, 0 < x e := fun e =>
    (mul_pos hδ (baseFlow_pos e)).trans_le (hxge e)
  refine ⟨x, hxc, ?_, ?_⟩
  · rw [cutValue, hxr, hxc']
    exact cut_cutTable _ A B
  · rintro (e | ⟨j, i, a⟩ | ⟨⟨A', B'⟩, hAB'⟩) hκ
    · simpa [FacetIneq.lhs, FacetIneq.rhs] using hxpos e
    · simp only [FacetIneq.lhs, FacetIneq.rhs]
      rw [hxd]
      simp only [Pi.smul_apply, smul_eq_mul, baseFlow_direct]
      linarith
    · simp only [FacetIneq.lhs, FacetIneq.rhs, cutValue, hxr, hxc']
      refine cut_cutTable_lt hn (by positivity) hAB hAB' fun h => hκ ?_
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-! ### Main results -/

/-- **Witnesses for 𝓛.** For n ≥ 2, R ≥ 1 and s ≥ 1, every inequality ι of 𝓛 is an equality at
some point x of the flow polytope 𝒫_{n,R,s} at which every other inequality of 𝓛 is strict.

*Ours, 18 December 2026*, from the facet counts recorded at commit `07f28f4` of the branch
`copilot/flow-polytope-ehrhart`; see `notes/flow_polytope/facets_and_codegree.md`. -/
theorem exists_facet_witness (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (ι : FacetIneq n R s) :
    ∃ x ∈ polytope n R s, ι.lhs x = ι.rhs ∧ ∀ κ, κ ≠ ι → κ.lhs x < κ.rhs := by
  suffices h : ∃ x, Conserved x ∧ ι.lhs x = ι.rhs ∧ ∀ κ, κ ≠ ι → κ.lhs x < κ.rhs by
    obtain ⟨x, hc, h₁, h₂⟩ := h
    refine ⟨x, (mem_polytope_iff_facetIneq x).mpr ⟨hc, fun κ => ?_⟩, h₁, h₂⟩
    by_cases hκ : κ = ι
    · rw [hκ, h₁]
    · exact (h₂ κ hκ).le
  rcases ι with e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, hAB⟩
  · obtain ⟨x, hc, h₀, h⟩ := exists_witness_nonneg hn hR hs e
    exact ⟨x, hc, by simp [FacetIneq.lhs, FacetIneq.rhs, h₀], h⟩
  · obtain ⟨x, hc, h₁, h⟩ := exists_witness_cap hn hR hs j i a
    exact ⟨x, hc, by simp [FacetIneq.lhs, FacetIneq.rhs, h₁], h⟩
  · obtain ⟨x, hc, h₁, h⟩ := exists_witness_cut hn hR hs hAB
    exact ⟨x, hc, by simpa [FacetIneq.lhs, FacetIneq.rhs] using h₁, h⟩

/-- **Irredundancy of 𝓛.** For n ≥ 2, R ≥ 1 and s ≥ 1 and every inequality ι of 𝓛 there is a
conserved forward vector that violates ι and satisfies every other inequality of 𝓛. By
`MacdonaldFlow.mem_polytope_iff_facetIneq` this vector is not in 𝒫_{n,R,s}, so omitting ι from
𝓛 enlarges the solution set. The vector is the witness of `MacdonaldFlow.exists_facet_witness`
moved a small distance along a conserved direction that increases the left side of ι.

*Ours, 18 December 2026*; see `MacdonaldFlow.exists_facet_witness`. -/
theorem exists_violating (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (ι : FacetIneq n R s) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ ι.rhs < ι.lhs x ∧ ∀ κ, κ ≠ ι → κ.lhs x ≤ κ.rhs := by
  obtain ⟨x₀, hx₀, hι, hκ⟩ := exists_facet_witness hn hR hs ι
  have hc₀ := ((mem_polytope_iff_facetIneq x₀).mp hx₀).1
  obtain ⟨v, hv, hιv⟩ : ∃ v : Forward n R s → ℝ, Conserved v ∧ 0 < ι.lhs v := by
    rcases ι with e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, hAB⟩
    · refine ⟨-detour e, ?_, ?_⟩
      · simpa using (conserved_detour (by omega) e).smul (-1)
      · simp [FacetIneq.lhs, detour_self]
    · exact ⟨Pi.single (direct j i a) 1, conserved_single_direct j i a, by simp [FacetIneq.lhs]⟩
    · obtain ⟨i, hi⟩ := hAB.nonempty (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j ∉ B := by
        by_contra! hc
        exact hAB.ne_univ (by omega) (eq_univ_of_forall hc)
      refine ⟨Pi.single (direct j i ⟨0, by omega⟩) 1, conserved_single_direct _ _ _, ?_⟩
      simp only [FacetIneq.lhs, cutValue, sinkMargin_single_direct, sourceMargin_single_direct]
      rw [sum_ite_eq, sum_ite_eq]
      simp [hi, hj]
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ∀ κ : FacetIneq n R s, κ ≠ ι →
      κ.lhs x₀ + ε * κ.lhs v < κ.rhs := by
    rw [Filter.eventually_all]
    intro κ
    by_cases h : κ = ι
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · have hf : ContinuousAt (fun ε : ℝ => κ.lhs x₀ + ε * κ.lhs v) 0 := by fun_prop
      have hg : ContinuousAt (fun _ : ℝ => κ.rhs) 0 := continuousAt_const
      exact (hf.eventually_lt hg (by simpa using hκ κ h)).mono fun ε hε _ => hε
  have h0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hεκ⟩ := (h0.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x₀ + ε • v, hc₀.add (hv.smul ε), ?_, fun κ h => ?_⟩
  · rw [FacetIneq.lhs_add_smul, hι]
    have : 0 < ε * ι.lhs v := mul_pos hε hιv
    linarith
  · rw [FacetIneq.lhs_add_smul]
    exact (hεκ κ h).le

/-- **The faces of 𝓛 are distinct.** For n ≥ 2, R ≥ 1 and s ≥ 1, the faces
{x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} for the inequalities ι of 𝓛 are pairwise distinct: the
witness of ι lies on the face of ι and on no other.

*Ours, 18 December 2026*; see `MacdonaldFlow.exists_facet_witness`. -/
theorem face_injective (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    Function.Injective fun ι : FacetIneq n R s => {x ∈ polytope n R s | ι.lhs x = ι.rhs} := by
  intro ι κ h
  by_contra hne
  have h' : {x ∈ polytope n R s | ι.lhs x = ι.rhs} = {x ∈ polytope n R s | κ.lhs x = κ.rhs} := h
  obtain ⟨x, hx, hι, hκ⟩ := exists_facet_witness hn hR hs ι
  have hmem : x ∈ {x ∈ polytope n R s | ι.lhs x = ι.rhs} := ⟨hx, hι⟩
  rw [h'] at hmem
  exact (hκ κ (Ne.symm hne)).ne hmem.2

/-- **The number of faces of 𝓛.** For n ≥ 2, R ≥ 1 and s ≥ 1, the inequalities of 𝓛 cut out
2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n distinct faces {x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} of
𝒫_{n,R,s}. Each contains a point at which every other inequality of 𝓛 is strict
(`MacdonaldFlow.exists_facet_witness`); that each is a facet, and that 𝒫_{n,R,s} has no other
facets, follows by the dimension theory of polyhedra, which is not formalized here.

*Ours, 18 December 2026*, from the facet counts recorded at commit `07f28f4` of the branch
`copilot/flow-polytope-ehrhart`; see `notes/flow_polytope/facets_and_codegree.md`. -/
theorem ncard_faces (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (Set.range fun ι : FacetIneq n R s => {x ∈ polytope n R s | ι.lhs x = ι.rhs}).ncard =
      2 * n * R + R * (R - 1) + 2 * n ^ 2 * s + (2 ^ n - 2) ^ 2 + 2 * n := by
  rw [Set.ncard_range_of_injective (face_injective hn hR hs), Nat.card_eq_fintype_card,
    card_facetIneq hn]

/-- For n, R, s ≥ 1 the flow polytope 𝒫_{n,R,s} has a point at which every inequality of 𝓛 is
strict: a small multiple of the base flow. -/
theorem exists_mem_polytope_forall_lt (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    ∃ x ∈ polytope n R s, ∀ κ : FacetIneq n R s, κ.lhs x < κ.rhs := by
  have hb : Conserved (baseFlow n R s) := conserved_baseFlow (by omega)
  have hδ : 0 < witnessScale n R s := witnessScale_pos
  have hδM := witnessScale_mul_lt (n := n) (R := R) (s := s)
  set x := witnessScale n R s • baseFlow n R s with hx
  have hpos : ∀ e, 0 < x e := fun e => mul_pos hδ (baseFlow_pos e)
  have hsum : ∑ e, x e < 1 := by
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    linarith
  have hxc : Conserved x := hb.smul _
  set e₀ : Forward n R s := .inl (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hlt : ∀ κ : FacetIneq n R s, κ.lhs x < κ.rhs := fun κ => by
    by_cases hκ : κ = .inl e₀
    · rw [hκ]
      simpa [FacetIneq.lhs, FacetIneq.rhs] using hpos e₀
    · exact lhs_lt_of_pos (by omega) (by omega) (by omega) hxc (fun e => (hpos e).le) e₀
        (fun e _ => hpos e) hsum κ hκ
  exact ⟨x, (mem_polytope_iff_facetIneq x).mpr ⟨hxc, fun κ => (hlt κ).le⟩, hlt⟩

end MacdonaldFlow
