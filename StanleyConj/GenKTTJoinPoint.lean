import StanleyConj.HoneycombJoin
import StanleyConj.GenKTTCollision
import StanleyConj.GenKTTTranslateOut

/-!
# Lifting tangent vectors to a specified disjoint point

Let `x` and `y` be points on the union correspondences of two child triples `A` and `B`. A
`JoinPoint` is a point `z` in the chart of the parent triple `T` which is the disjoint union of
`x` and `y` in each of the three diagrams. `JoinPoint.lift` proves that `z` lies on the union
correspondence of `T` and that each pair of tangent vectors at `x` and `y` has a joint lift to a
tangent vector at `z`. This is used for the lower bound (3) in §2 of
`notes/geometric_ktt/horn_separation.md`.

`Honeycomb.join_tangents_of_size` gives the joint lift over the dual numbers. The coordinates of
a chart point are determined by its ideal, so all lifts have the same residue point `z`.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn ChartBasis

/-- The three diagrams of `T`, in the same order, as the record type used in
`HoneycombJoin.lean`. -/
abbrev Triple.honey (T : Triple) : Honeycomb.Triple := ⟨T.1,T.2.1,T.2.2⟩

/-- The Zariski tangent space of the reduced union correspondence of `T` at the chart point `q`. -/
abbrev Triple.tangentAt (T : Triple) (q : T.V → ℂ) :=
  tanAt (unionIdeal T.1 T.2.1 T.2.2) q

/-- The chart point `q` lies on the reduced union correspondence of `T`. The point need not be
monomial. Examples are the separated points of (2) in §2 of
`notes/geometric_ktt/horn_separation.md`. -/
def Triple.onUnionAt (T : Triple) (q : T.V → ℂ) : Prop :=
  q ∈ zeroLocus ℂ (unionIdeal T.1 T.2.1 T.2.2)

/-- The chart point `z` of `T` is the disjoint union of the chart points `x` of `A` and `y` of
`B` in each of the three diagrams. In each diagram the ideals of `x` and `y` are comaximal and
the ideal of `z` is their intersection. All three points are complex. The structure does not
require `x` and `y` to lie on the union correspondences of `A` and `B`. -/
structure JoinPoint (T A B : Triple) (x : A.V → ℂ) (y : B.V → ℂ) (z : T.V → ℂ) : Prop where
  /-- The sizes of the first input diagrams add. -/
  hm : T.1.size = A.1.size + B.1.size
  /-- The sizes of the second input diagrams add. -/
  hn : T.2.1.size = A.2.1.size + B.2.1.size
  /-- The sizes of the output diagrams add. -/
  hl : T.2.2.size = A.2.2.size + B.2.2.size
  /-- The disjoint union in the first input diagram. -/
  mu : Etale.triple (comp1 x) (comp1 y) (comp1 z) ∈ unionSet A.1 B.1 T.1
  /-- The disjoint union in the second input diagram. -/
  nu : Etale.triple (comp2 x) (comp2 y) (comp2 z) ∈ unionSet A.2.1 B.2.1 T.2.1
  /-- The disjoint union in the output diagram. -/
  lam : Etale.triple (comp3 x) (comp3 y) (comp3 z) ∈ unionSet A.2.2 B.2.2 T.2.2

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}

/-- If `q` is the disjoint union of `l` and `r` in the chart of `ρ`, then the ideals of `l` and
`r` are comaximal and the monomials of `ρ` form a basis of the quotient by their intersection.
This is the condition `Honeycomb.Compatible`. -/
theorem compatible_of_graph {α β ρ : YoungDiagram}
    {l : ChartVar α → ℂ} {r : ChartVar β → ℂ} {q : ChartVar ρ → ℂ}
    (h : Etale.triple l r q ∈ unionSet α β ρ) : Honeycomb.Compatible ρ l r := by
  have he : pointIdeal ρ q = pointIdeal α l ⊓ pointIdeal β r := h.2.2.2.2
  refine ⟨Ideal.isCoprime_iff_sup_eq.mpr h.2.2.2.1, ?_⟩
  rw [← he]
  exact (chart_monomialBasis ρ q h.2.2.1).1

/-- Two complex points of the chart of `ρ` that are both the disjoint union of `l` and `r` are
equal. They have the same ideal, and the ideal determines the chart coordinates. -/
theorem chart_eq_of_joined {α β ρ : YoungDiagram}
    {l : ChartVar α → ℂ} {r : ChartVar β → ℂ} {q q' : ChartVar ρ → ℂ}
    (h : Etale.triple l r q ∈ unionSet α β ρ) (hj : Honeycomb.Joined l r q') :
    q' = q := by
  have he : pointIdeal ρ q = pointIdeal α l ⊓ pointIdeal β r := h.2.2.2.2
  have hq : IsChartPoint ρ q := h.2.2.1
  exact (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ q hq).1).unique
    ⟨hj.output, hj.ideal.trans he.symm⟩ ⟨hq,rfl⟩

/-- Let `x` and `y` lie on the union correspondences of `A` and `B`, where the output size of
each child is the sum of its input sizes. Then `z` lies on the union correspondence of `T`. For
tangent vectors `v` at `x` and `w` at `y` there is a tangent vector `t` at `z` such that `z + εt`
is the disjoint union of `x + εv` and `y + εw` in each of the three diagrams. These are
equalities of ideals over the dual numbers. The children need not be smooth at `x` and `y`, and
either may be empty. -/
theorem JoinPoint.lift (J : JoinPoint T A B x y z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size)
    (hx : A.onUnionAt x) (hy : B.onUnionAt y)
    {v : A.V → ℂ} {w : B.V → ℂ} (hv : v ∈ A.tangentAt x) (hw : w ∈ B.tangentAt y) :
    T.onUnionAt z ∧ ∃ t ∈ T.tangentAt z,
      Honeycomb.JoinedTriple A.honey B.honey T.honey
        (Honeycomb.infinitesimal x v) (Honeycomb.infinitesimal y w)
        (Honeycomb.infinitesimal z t) := by
  have hc : Honeycomb.CompatibleTriple A.honey B.honey T.honey x y :=
    ⟨compatible_of_graph J.mu, compatible_of_graph J.nu, compatible_of_graph J.lam⟩
  obtain ⟨q,hq,t,ht,hj⟩ := Honeycomb.join_tangents_of_size
    (A := A.honey) (B := B.honey) (T := T.honey) (x := x) (y := y) (v := v) (w := w)
    ha hb J.hm J.hn J.hl hx hy hv hw hc
  have hres : Honeycomb.JoinedTriple A.honey B.honey T.honey x y q := by
    simpa [Function.comp_def, Etale.residue, Honeycomb.infinitesimal] using hj.map Etale.residue
  have he : q = z := Etale.triple_ext (chart_eq_of_joined J.mu hres.h₁)
    (chart_eq_of_joined J.nu hres.h₂) (chart_eq_of_joined J.lam hres.h₃)
  subst q
  exact ⟨hq,t,ht,hj⟩

/-- If the column heights of `τ` are the sums of those of `ρ` and `σ`, then `|τ| = |ρ| + |σ|`.
The hypothesis holds when the rows of `τ` are the rows of `ρ` and `σ` together. -/
theorem size_of_column_sum {ρ σ τ : YoungDiagram}
    (h : ∀ j, τ.colLen j = ρ.colLen j + σ.colLen j) : τ.size = ρ.size + σ.size := by
  let n := τ.rowLen 0 + ρ.rowLen 0 + σ.rowLen 0
  have he (δ : YoungDiagram) (hd : δ.rowLen 0 ≤ n) :
      δ.size = ∑ j ∈ Finset.range n, δ.colLen j := by
    simpa only [YoungDiagram.size_transpose, YoungDiagram.rowLen_transpose] using
      δ.transpose.size_eq_sum_range (n := n) (by rwa [YoungDiagram.colLen_transpose])
  rw [he τ (by unfold n; omega), he ρ (by unfold n; omega), he σ (by unfold n; omega)]
  simp only [h, Finset.sum_add_distrib]

end UnionCorr.KTT
