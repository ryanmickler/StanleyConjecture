import StanleyConj.GenKTTRegrouping
import StanleyConj.GenKTTSpecialization

/-!
# From disjoint tangent directions to the lower bound

Section 2 of `notes/geometric_ktt/horn_separation.md`, inequality (3). A triple is supported if its
Littlewood–Richardson coefficient is positive, and e(U) is the Zariski tangent dimension of the
reduced union correspondence of U at its monomial point (`Triple.tangentDim`). Let `T` be the row
union of two supported triples `A` and `B`: in each of the three diagrams the rows of `T` are the
rows of `A` and of `B` together. Then e(A) + e(B) ≤ e(T).

This module reduces (3) to a construction at one point of the chart of `T` where the supports of `A`
and `B` are disjoint. The construction is stated as `DisjointTangentLift` and proved in
`GenKTTDisjointLift`. The tangent dimension at such a point is at most e(T), by
`finrank_fixed_le_origin` in `GenKTTSpecialization`. We also extend (3) to any finite list of
supported summands.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA YoungDiagram StanleySmooth StanleySmooth.Horn

/-- The Zariski tangent space of the reduced union correspondence of `T` at the monomial point, in
chart coordinates. The monomial point is the origin of the chart. -/
abbrev Triple.tangent (T : Triple) := tanAt (unionIdeal T.1 T.2.1 T.2.2) 0

/-- The construction at disjoint supports that gives (3). Let `T` be the row union of two supported
triples `A` and `B`. Let `x` be the monomial point of `A` moved up by one vertical unit, keep `B` at
its monomial point, and let `q` be the disjoint union of the two on each of the three diagrams. The
claim is that `q` is fixed by horizontal scaling and lies on the union correspondence of `T`, and
that there is an injective linear map from the product of the tangent spaces of `A` and `B` at their
monomial points to the tangent space at `q`. It is proved as `disjointTangentLift_holds` in
`GenKTTDisjointLift`. -/
def DisjointTangentLift : Prop :=
  ∀ (T A B : Triple), RowUnion T [A,B] → 0 < A.multiplicity → 0 < B.multiplicity →
    ∃ (q : T.V → ℂ) (x : A.V → ℂ), XFixedTriple q ∧
      Move.triple ![0,1] x = 0 ∧
      Sum.elim (comp1 x) (Sum.elim 0 (comp1 q)) ∈ unionSet A.1 B.1 T.1 ∧
      Sum.elim (comp2 x) (Sum.elim 0 (comp2 q)) ∈ unionSet A.2.1 B.2.1 T.2.1 ∧
      Sum.elim (comp3 x) (Sum.elim 0 (comp3 q)) ∈ unionSet A.2.2 B.2.2 T.2.2 ∧
      q ∈ zeroLocus ℂ (unionIdeal T.1 T.2.1 T.2.2) ∧
      ∃ f : (A.tangent × B.tangent) →ₗ[ℂ] tanAt (unionIdeal T.1 T.2.1 T.2.2) q,
        Function.Injective f

/-- **Inequality (3) for two summands**, given the disjoint lifts. If `T` is the row union of two
supported triples `A` and `B`, then e(A) + e(B) ≤ e(T). The left side is at most the tangent
dimension at the disjoint point, and vertical contraction to the monomial point does not decrease
the tangent dimension. -/
theorem DisjointTangentLift.pair (lift : DisjointTangentLift) {T A B : Triple}
    (h : RowUnion T [A,B]) (ha : 0 < A.multiplicity) (hb : 0 < B.multiplicity) :
    A.tangentDim + B.tangentDim ≤ T.tangentDim := by
  obtain ⟨q, _, hq, _, _, _, _, _, f, hf⟩ := lift T A B h ha hb
  have hd := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod] at hd
  exact hd.trans (finrank_fixed_le_origin hq)

/-- For any two diagrams there is a diagram `τ` whose column heights are the sums of the column
heights of `ρ` and `σ`. The rows of `τ` are the rows of `ρ` and of `σ` together, with
multiplicity. -/
theorem merge_rows (ρ σ : YoungDiagram) :
    ∃ τ : YoungDiagram, ∀ j, τ.colLen j = ρ.colLen j + σ.colLen j := by
  let n := ρ.transpose.length + σ.transpose.length
  let f := fun i : Fin n => ρ.transpose.rowLen i + σ.transpose.rowLen i
  have hf : Antitone f := fun i j hij =>
    Nat.add_le_add (ρ.transpose.rowLen_anti _ _ hij) (σ.transpose.rowLen_anti _ _ hij)
  refine ⟨(ofAntitone f hf).transpose, fun j => ?_⟩
  rw [colLen_transpose, ← rowLen_transpose ρ, ← rowLen_transpose σ]
  by_cases hj : j < n
  · exact rowLen_ofAntitone f hf ⟨j, hj⟩
  · have h := Nat.le_of_not_lt hj
    rw [rowLen_eq_zero_of_length_le ((length_ofAntitone_le f hf).trans h),
      rowLen_eq_zero_of_length_le (show ρ.transpose.length ≤ j by unfold n at h; omega),
      rowLen_eq_zero_of_length_le (show σ.transpose.length ≤ j by unfold n at h; omega), add_zero]

/-- Two supported triples `A` and `B` have a supported row union `U`. The coefficient of `U` is at
least that of `A`, by Gutschwager's inequality for row unions
(`gutschwager2011_lem_3_1_row_union`). -/
theorem exists_supported_row_union {A B : Triple} (ha : 0 < A.multiplicity)
    (hb : 0 < B.multiplicity) : ∃ U : Triple, RowUnion U [A,B] ∧ 0 < U.multiplicity := by
  obtain ⟨μ, hμ⟩ := merge_rows A.1 B.1
  obtain ⟨ν, hν⟩ := merge_rows A.2.1 B.2.1
  obtain ⟨lam, hl⟩ := merge_rows A.2.2 B.2.2
  refine ⟨(μ, ν, lam), ?_, ha.trans_le (gutschwager2011_lem_3_1_row_union ha.ne' hb.ne' hμ hν hl)⟩
  simp only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨hμ,hν,hl⟩

/-- Iterate a binary row-union construction, preserving a given support
condition and the lower bound. -/
private theorem merge_supported {P : Triple → Prop}
    (step : ∀ A B, P A → P B → ∃ U, RowUnion U [A,B] ∧ P U ∧
      A.tangentDim + B.tangentDim ≤ U.tangentDim) (l : List Triple)
    (hl : l ≠ []) (hp : ∀ A ∈ l, P A) :
    ∃ T : Triple, RowUnion T l ∧ P T ∧
      (l.map Triple.tangentDim).sum ≤ T.tangentDim := by
  induction l with
  | nil => contradiction
  | cons A l ih =>
    rw [List.forall_mem_cons] at hp
    by_cases he : l = []
    · subst l
      exact ⟨A, by simp [RowUnion], hp.1, by simp⟩
    obtain ⟨B, ⟨hm, hn, ho⟩, hb, hd⟩ := ih he hp.2
    obtain ⟨T, hT, ht, he⟩ := step A B hp.1 hb
    refine ⟨T, ?_, ht, ?_⟩
    · simpa only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hm, hn, ho] using hT
    · rw [List.map_cons, List.sum_cons]
      exact (Nat.add_le_add_left hd _).trans he

/-- The bound for a list follows from the bound for pairs. Let `P` be a property of triples. Suppose
that any two triples `A` and `B` with property `P` have a row union `U` with property `P` and
e(A) + e(B) ≤ e(U). If `T` is the row union of a list of triples with property `P`, then the sum of
their tangent dimensions is at most e(T). The list can be empty. -/
theorem RowUnion.bound_by_pairs {T : Triple} {l : List Triple} (h : RowUnion T l)
    {P : Triple → Prop} (hp : ∀ A ∈ l, P A)
    (step : ∀ A B, P A → P B → ∃ U, RowUnion U [A,B] ∧ P U ∧
      A.tangentDim + B.tangentDim ≤ U.tangentDim) :
    (l.map Triple.tangentDim).sum ≤ T.tangentDim := by
  by_cases hl : l = []
  · simp [hl]
  obtain ⟨U, hu, _, hd⟩ := merge_supported step l hl hp
  have ext {ρ σ : YoungDiagram} (he : ∀ j, ρ.colLen j = σ.colLen j) : ρ = σ := by
    apply YoungDiagram.ext
    ext ⟨i,j⟩
    simp only [mem_cells, mem_iff_lt_colLen, he]
  have he : T = U :=
    Prod.ext (ext fun j => (h.1 j).trans (hu.1 j).symm)
      (Prod.ext (ext fun j => (h.2.1 j).trans (hu.2.1 j).symm)
        (ext fun j => (h.2.2 j).trans (hu.2.2 j).symm))
  exact he.symm ▸ hd

/-- **Inequality (3) for a finite list**, given the disjoint lifts. If `T` is the row union of a
list of supported triples, then the sum of their tangent dimensions is at most e(T). The list can be
empty. -/
theorem DisjointTangentLift.lower (lift : DisjointTangentLift) : TangentLowerBound := by
  intro T l h hp
  apply h.bound_by_pairs (P := fun A => 0 < A.multiplicity) hp
  intro A B ha hb
  obtain ⟨U, hU, hu⟩ := exists_supported_row_union ha hb
  exact ⟨U,hU,hu,lift.pair hU ha hb⟩

end UnionCorr.KTT
