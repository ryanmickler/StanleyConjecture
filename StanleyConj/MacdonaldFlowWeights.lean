import StanleyConj.MacdonaldFlowInput
import StanleyConj.MacdonaldFlowCuts

/-!
# Edge and block weights of the flow polytope and the endpoint factor

This module defines the terms of the signed lattice sum for the integral
Macdonald pairing G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} of a triple T = (μ, ν; λ):
the signed weight W_μ(f) of an integral forward flow f
(`MacdonaldFlow.signedWeight`), the monomial Z^r X^c of its margins
(`MacdonaldFlow.marginMonomial`, `MacdonaldFlow.margins`), the values of the node
variables X_j and Z_i at the diagram (`MacdonaldFlow.Xnode`,
`MacdonaldFlow.Znode`), and the endpoint factor E_s := (B/A) C_{h,s}
(`MacdonaldFlow.endpointFactor`). With these, (2) and (3) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, read

  𝒩_s(T) = Σ_f W_μ(f) Z^{r(f)} X^{c(f)},   G_T = E_s 𝒩_s(T),

where the sum runs over the integral points f of the projected flow polytope.
The cleared numerator 𝒩_s(T) is `MacdonaldFlow.clearedNumerator` in
`MacdonaldFlowCone`. The second equation is
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` in
`MacdonaldFlowLatticeFormula`, for a Macdonald family P, nonempty μ, ν ⊆ λ and
|μ| + |ν| = |λ|.

This module proves two regroupings of the sum.
`MacdonaldFlow.sum_by_margins` groups the flows by their margins, and
`MacdonaldFlow.endpointSum_eq_sum_words` writes the sum with E_s restored
as a combination of the sums for single words.

## Notation

* Partitions are in row notation and diagrams in French notation. Lean
  numbers rows and columns from zero. Write k := |μ|.
* A *growing column* is a column of λ that contains a cell of λ/ν; n is
  their number (`MacdonaldFlow.growingColumns`). Further R := |μ| − μ′₁ is
  the number of cells of μ outside its first column, and s := μ′₂ is the
  length of its second column (Lean `μ.colLen 1`).
* The graph of the polytope 𝒫_{n,R,s} (`MacdonaldFlow.polytope`, with
  integral points `MacdonaldFlow.flows`) has n sources X_j, n sinks Z_i and
  R intermediate vertices in a fixed order, called *positions*. Its forward
  edges are the *boundary edges* (source to position and position to sink),
  two *internal edges* from each position to each later one, of type A
  (Boolean label `false`) and of type B (label `true`), and s *direct edges*
  from each source to each sink, one at each *level* 0 ≤ p < s. An integral
  point is an integer value on each forward edge that is nonnegative, at most
  one on each direct edge, and completed to a balanced circulation by a
  *return table*, an integer table with entries between 0 and s indexed by
  sinks and sources. Each integral forward vector is counted once, whatever
  the number of its return tables.
* A *word* is a partition κ with |κ| ≤ R and at most s rows
  (`MacdonaldFlow.words`). Row i of κ, of length κ_i, labels a *block* of κ_i
  consecutive positions.
* The plane characters are q and u := t⁻¹. Write z := t/q, β := q/t = qu
  and η := 1 − z. All weights lie in ℚ(q,t) (Lean `QQt`) with q and t
  independent.
* The *throughput* of a position is the total value of a flow on the forward
  edges leaving it, and a position is *active* if its throughput is
  positive. For a word κ, ε_κ(e, b) is the weight of a forward edge e with
  value b (`MacdonaldFlow.edgeWeight`), and L_{n,d,h} is the weight of a
  block of d positions of which h are active (`MacdonaldFlow.blockWeight`).
  The blocks of κ occupy the first |κ| positions. The *word weight* ω_κ(f)
  (`MacdonaldFlow.wordWeight`) is zero if any later position is active.
  Otherwise it is the product of the edge weights ε_κ(e, f(e)) and the
  block weights of κ. Thus the empty word allows only direct edges.
* w_{μ,κ} (`MacdonaldFlow.inputCoeff`) is the coefficient of
  e_{|μ|−|κ|} g_κ in the first-column expansion of (−1)^{|μ|} J_μ of
  `MacdonaldFlowInput`, and the signed weight is W_μ(f) := Σ_κ w_{μ,κ} ω_κ(f).
* The margins (r, c) of f are its totals r_i at the sinks and c_j at the
  sources, and Z^r X^c := ∏_i Z_i^{r_i} ∏_j X_j^{c_j}.

The signed edge weight and the node monomial are separate definitions, so
the edge calculation can also be used with independent node variables.

## Sources

The edge weights, the block weight and the pairing formula are §1, the edge
table, (1) and (2), of the note `bdd_kernel_flows.md`, *Flow polytopes for
arbitrary inputs and a positive formula for two shifts*. The nodes, the
reversed hook product B, the interaction A and the correction C_{h,s} are
§§1–2, (2)–(4), of the note `bdd_triple_kernel.md`, *A lattice sum for
every integral Macdonald pairing*. These two notes are on the unpushed
branch `codex/bdd-circular-lattice`, at commits `fd31fdf` and `f8eca6e`
respectively, and are not in this branch. The graph and the sum are also
described in `notes/inprogress/macdonald_flow_polytope/three_computations.md`,
§2.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

/-- The parameter u := t⁻¹ in ℚ(q,t), the value of the second plane character. -/
def u : QQt := macT⁻¹

/-- The parameter z := t/q in ℚ(q,t), used in the boundary, internal and block weights. -/
def z : QQt := macT / macQ

/-- The parameter β := q/t = qu in ℚ(q,t), used in the endpoint factor. -/
def beta : QQt := macQ / macT

/-- The weight η := 1 − z of a boundary edge with nonzero flow. -/
def eta : QQt := 1 - z

/-- The product φ_d := (1 − z)(1 − z²)⋯(1 − z^d), used in the block weight L_{n,d,h}. -/
def phi (d : ℕ) : QQt := ∏ i ∈ range d, (1 - z ^ (i + 1))

/-- The weight L_{n,d,h} of a block of d positions of which h have positive
throughput, for n growing columns. For d ≤ n it is

  z^{−(nd − C(d+1,2))} / C(d,h) · Σ_{h ≤ k ≤ d} C(k,h) (−1)^{d−k} z^{(n−k)(d−k) − C(d−k,2)} / (φ_k φ_{d−k}),

with C(a,b) the binomial coefficient. This is (1) in §1 of the note
`bdd_kernel_flows.md` on the unpushed branch `codex/bdd-circular-lattice`
(commit `fd31fdf`). For d > n the weight is zero, since the elementary
symmetric function of degree d in n variables is zero. In the word weight the
number h of active positions of a block is at most its size d.
Averaging over the active positions with this weight gives one elementary
shift of degree d (`MacdonaldFlow.Kernel.marked_shift`). -/
def blockWeight (n d h : ℕ) : QQt :=
  if d ≤ n then
    (z ^ (n * d - (d + 1).choose 2))⁻¹ / (d.choose h : QQt) *
      ∑ k ∈ Icc h d, (k.choose h : QQt) *
        ((-1) ^ (d - k) * z ^ ((n - k) * (d - k) - (d - k).choose 2)) /
          (phi k * phi (d - k))
  else 0

/-- The positions in the block of row i of κ (rows counted from zero): the
interval from a to a + κ_i − 1, where a := κ_0 + ⋯ + κ_{i−1}. -/
def block (κ : YoungDiagram) (i : ℕ) : Finset ℕ :=
  let a := ∑ j ∈ range i, κ.rowLen j
  Ico a (a + κ.rowLen i)

/-- Positions a and b lie in a common block of κ. A type B internal edge
between two such positions with nonzero value has edge weight zero. -/
def sameBlock (κ : YoungDiagram) (a b : ℕ) : Prop :=
  ∃ i ∈ range κ.length, a ∈ block κ i ∧ b ∈ block κ i

variable {n R s : ℕ}

/-- An integer value on each forward edge of the graph of 𝒫_{n,R,s}. Being an
integral point of 𝒫_{n,R,s} imposes nonnegativity, the bound one on each
direct edge and the existence of a return table. The weights below are
defined for every such function. -/
abbrev Flow (n R s : ℕ) := Forward n R s → ℤ

/-- The throughput of position a: the total value of f on the forward
edges leaving a. For an integral point f of 𝒫_{n,R,s} it equals the total
value on the edges entering a, by conservation. -/
def throughput (f : Flow n R s) (a : Fin R) : ℤ :=
  ∑ e with (graph n R s).src (.inl e) = .inr (.inl a), f e

/-- The number of active positions in block i of κ, the number h in the block
weight L_{n,κ_i,h}. -/
def activeCount (κ : YoungDiagram) (i : ℕ) (f : Flow n R s) : ℕ :=
  #{a : Fin R | a.val ∈ block κ i ∧ 0 < throughput f a}

open Classical in
/-- The weight ε_κ(e, b) of a forward edge e with value b, for the word κ. The
value b = 0 has weight 1. For b ≠ 0 (at an integral point of 𝒫_{n,R,s},
b > 0): a boundary edge has weight η; a type A internal edge (label `false`)
has weight −η z^{b−1}; a type B internal edge (label `true`) has weight η u^b
unless the two positions share a block of κ, in which case it has weight 0.
The word weight separately excludes active positions outside the blocks. A
direct edge at level p has weight −u^p. The node factor Z_i X_j of a direct
edge from source j to sink i is part of the margin monomial Z^r X^c, so at
the diagram an occupied direct edge contributes −u^p Z_i X_j in total. -/
def edgeWeight (κ : YoungDiagram) (e : Forward n R s) (b : ℤ) : QQt :=
  if b = 0 then 1 else
    match e with
    | .inl _ | .inr (.inl _) => eta
    | .inr (.inr (.inl (_, false))) => -eta * z ^ (b.toNat - 1)
    | .inr (.inr (.inl (p, true))) =>
        if sameBlock κ p.val.1 p.val.2 then 0 else eta * u ^ b.toNat
    | .inr (.inr (.inr (_, _, a))) => -(u ^ a.val)

/-- The word weight ω_κ(f): the product of the edge weights ε_κ(e, f(e)) over
all forward edges e and of the block weights L_{n,κ_i,h_i} over the rows i of
κ, where h_i is the number of active positions in block i
(`MacdonaldFlow.activeCount`). It is zero unless every position with index
at least |κ| has zero throughput. With this convention one graph with
R positions serves every word of size at most R. The coefficient of κ in
the input and the monomial of the margins are not included. -/
def wordWeight (κ : YoungDiagram) (f : Flow n R s) : QQt :=
  if ∀ a : Fin R, κ.size ≤ a.val → throughput f a = 0 then
    (∏ e, edgeWeight κ e (f e)) *
      ∏ i ∈ range κ.length, blockWeight n (κ.rowLen i) (activeCount κ i f)
  else 0

/-- The signed weight W_μ(f) := Σ_κ w_{μ,κ} ω_κ(f) of a forward flow f,
without the monomial of its margins. The sum runs over the words κ with
|κ| ≤ R and at most s rows, and w_{μ,κ} is the coefficient of
e_{|μ|−|κ|} g_κ in the first-column expansion of (−1)^{|μ|} J_μ for the
family P. The diagrams ν and λ enter only through the number n of growing
columns. Their column positions and heights enter through the physical nodes
X_j and Z_i. -/
def signedWeight (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (f : Flow n R s) : QQt :=
  ∑ κ ∈ words R s, inputCoeff P μ κ * wordWeight κ f

/-- A pair of integer vectors (r, c), indexed by the sinks and by the
sources, in this order. -/
abbrev Margins (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

/-- The margins (r, c) of f: r_i is the total value on the forward edges
entering sink i, and c_j the total value on those leaving source j. A
direct edge from j to i contributes to r_i and to c_j, a boundary edge to
one of them and an internal edge to neither. For an integral point f of
𝒫_{n,R,s}, r and c are the row and column sums of every return table that
completes f. -/
def margins (f : Flow n R s) : Margins n :=
  (fun i => ∑ e with (graph n R s).dst (.inl e) = .inr (.inr i), f e,
   fun j => ∑ e with (graph n R s).src (.inl e) = .inl j, f e)

/-- The monomial Z^r X^c = ∏_i Z_i^{r_i} ∏_j X_j^{c_j} of margins m = (r, c).
Negative entries are replaced by zero. The margins of an integral point of
𝒫_{n,R,s} are nonnegative, so the replacement does not occur there. -/
def marginMonomial (X Z : Fin n → QQt) (m : Margins n) : QQt :=
  (∏ i, Z i ^ (m.1 i).toNat) * ∏ j, X j ^ (m.2 j).toNat

/-- The sum of the weight w over the integral points of 𝒫_{n,R,s} with
margins m. Each forward flow is counted once, with no sum over its return
tables. -/
def fibreWeight (w : Flow n R s → QQt) (m : Margins n) : QQt :=
  ∑ f ∈ flows n R s with margins f = m, w f

/-- Grouping by margins: for every weight w, the lattice sum of
w(f) Z^{r(f)} X^{c(f)} equals the sum, over the margins m = (r, c) that
occur for integral points, of the sum of w over the integral points with
margins m (`MacdonaldFlow.fibreWeight`) times Z^r X^c. -/
theorem sum_by_margins (w : Flow n R s → QQt) (X Z : Fin n → QQt) :
    latticeSum (fun f => w f * marginMonomial X Z (margins f)) =
      ∑ m ∈ (flows n R s).image margins, fibreWeight w m * marginMonomial X Z m := by
  unfold latticeSum
  rw [← sum_fiberwise_of_maps_to (g := margins) (t := (flows n R s).image margins)
    (fun f hf => mem_image_of_mem _ hf)]
  refine sum_congr rfl fun m _ => ?_
  rw [fibreWeight, sum_mul]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

/-- The growing columns in increasing order, as an order embedding of
{0, …, n − 1} into the column indices. The value is the column index
counted from zero, so it is one less than the one-based index b_j used
in `bdd_triple_kernel.md`. -/
def column (ν lam : YoungDiagram) : Fin (growingColumns ν lam) ↪o ℕ :=
  (colsOf (skew ν lam)).orderEmbOfFin rfl

/-- The added height h_i of the i-th growing column: the number of cells of
λ/ν in it, the difference of the lengths of that column in λ and in ν. -/
def height (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) : ℕ :=
  lam.colLen (column ν lam i) - ν.colLen (column ν lam i)

/-- The value of the source node X_j at the diagram. If the j-th growing
column is column b (counted from zero) and has length L in λ, then
X_j := t^L q^{−b} = q^{−b} u^{−L}. The index b counts every column,
including those between growing columns, so the rank j cannot replace b. -/
def Xnode (ν lam : YoungDiagram) (j : Fin (growingColumns ν lam)) : QQt :=
  macT ^ lam.colLen (column ν lam j) / macQ ^ column ν lam j

/-- The value of the sink node Z_i at the diagram. If the i-th growing column
is column b (counted from zero) and has length V in ν, then
Z_i := q^{b+1} t^{−V−1} = q^{b+1} u^{V+1}. With the source nodes X_j,
u^p Z_i X_j is the value of the plane weight of the direct slot with source
j, sink i and level p (`MacdonaldFlow.Cone.directWeight`). -/
def Znode (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) : QQt :=
  macQ ^ (column ν lam i + 1) / macT ^ (ν.colLen (column ν lam i) + 1)

/-- The reversed hook product B of §2 of the note `bdd_triple_kernel.md` on
the unpushed branch `codex/bdd-circular-lattice` (commit `f8eca6e`). For a
cell with arm a and leg l, the reversed upper and lower hooks are
q^{a+1} t^l − 1 and q^a t^{l+1} − 1, the negatives of the upper and lower
hooks 1 − q^{a+1} t^l and 1 − q^a t^{l+1} (`SymFun.macUpper`,
`SymFun.macLower`). A cell of ν contributes its reversed upper hook in ν if
it lies in a growing column and its reversed lower hook in ν otherwise. A
cell of λ contributes its reversed lower hook in λ if it lies in a growing
column and its reversed upper hook in λ otherwise. -/
def endpointB (ν lam : YoungDiagram) : QQt :=
  let S := colsOf (skew ν lam)
  (∏ c ∈ ν.cells, if c.2 ∈ S then -macUpper macQ macT ν c else -macLower macQ macT ν c) *
    ∏ c ∈ lam.cells, if c.2 ∈ S then -macLower macQ macT lam c else -macUpper macQ macT lam c

/-- The factor F_b(d) := ∏_{1 ≤ p ≤ d} g(q^b t^p)/β, where g(v) := (1 − βv)/(1 − v),
for a difference b of column indices and a difference d of heights. -/
def endpointF (b d : ℕ) : QQt :=
  ∏ p ∈ range d,
    let v := macQ ^ b * macT ^ (p + 1)
    (1 - beta * v) / (1 - v) / beta

/-- The interaction A := ∏_{i < j} β^{h_i} F_{b_j − b_i}(L_i − L_j) / F_{b_j − b_i}(V_i − V_j)
over the pairs i < j of growing columns, where b_i is the column index,
h_i the added height, and L_i and V_i the lengths of the column in λ and
in ν. The endpoint ratio is B/A. -/
def endpointA (ν lam : YoungDiagram) : QQt :=
  ∏ i : Fin (growingColumns ν lam), ∏ j with i < j,
    let a := column ν lam i
    let b := column ν lam j
    beta ^ height ν lam i * endpointF (b - a) (lam.colLen a - lam.colLen b) /
      endpointF (b - a) (ν.colLen a - ν.colLen b)

/-- The correction C(h, s, v) for a source column of added height h, s levels
and node product v = Z_i X_j:

  ∏_{s ≤ p < h} (1 − u^p v) / ( ∏_{0 ≤ p < h} (1 − u^p v/β) · ∏_{h ≤ p < s} (1 − u^p v) ).

At most one of the ranges s ≤ p < h and h ≤ p < s is nonempty. This is the
factor of one pair (i, j) in (3) of `bdd_triple_kernel.md`, §2 (branch
`codex/bdd-circular-lattice`, commit `f8eca6e`).
For a shift a ≤ min(h, s), and assuming 1 − u^p v/β ≠ 0 for p < h and
1 − u^p v ≠ 0 for p ≥ h, `MacdonaldFlow.correction_mul_box` proves that
C(h, s, v) times the cleared box factor
∏_{p < a} (1 − u^p v/β) · ∏_{a ≤ p < s} (1 − u^p v) (`MacdonaldFlow.clearedBox`)
is the strip box factor ∏_{a ≤ p < h} (1 − u^p v)/(1 − u^p v/β)
(`MacdonaldFlow.stripBox`). -/
def correction (h s : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ Ico s h, (1 - u ^ p * v)) /
    ((∏ p ∈ range h, (1 - u ^ p * v / beta)) * ∏ p ∈ Ico h s, (1 - u ^ p * v))

/-- The endpoint factor E_s := (B/A) C_{h,s} in (3) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1: the ratio
B/A times, for every sink i and source j, the correction with the added
height h_j of the source column and node product Z_i X_j. The factor can be
zero. `MacdonaldFlow.endpointFactor_eq_zero_iff` proves that E_s = 0 exactly when
the cells of λ/ν in two consecutive columns have more than s rows in common
(`MacdonaldFlow.ExcessOverlap`). -/
def endpointFactor (ν lam : YoungDiagram) (s : ℕ) : QQt :=
  endpointB ν lam / endpointA ν lam *
    ∏ i, ∏ j, correction (height ν lam j) s (Znode ν lam i * Xnode ν lam j)

/-- The cleared numerator of one word κ at the diagram: the sum of
ω_κ(f) Z^{r(f)} X^{c(f)} over the integral points f of 𝒫_{n,R,s}, with the
node variables at the physical nodes. -/
def wordSum (ν lam : YoungDiagram) (R s : ℕ) (κ : YoungDiagram) : QQt :=
  latticeSum fun f : Flow (growingColumns ν lam) R s =>
    wordWeight κ f * marginMonomial (Xnode ν lam) (Znode ν lam) (margins f)

/-- The product of E_s and the sum of W_μ(f) Z^{r(f)} X^{c(f)} at the physical
nodes, over the integral points f of 𝒫_{n,R,s} for the triple. For a
Macdonald family P, nonempty μ, ν ⊆ λ and |μ| + |ν| = |λ| it equals the
integral Macdonald pairing G_T, by
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` and
`MacdonaldFlow.endpointSum_eq_endpointFactor_mul`. The flow pairing
(`MacdonaldFlow.flowPairing`) extends the formula to empty μ and to triples
for which the size or containment condition fails. The cleared numerator
𝒩_s(T) (`MacdonaldFlow.clearedNumerator`) is the lattice sum without E_s. -/
def endpointSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  endpointFactor ν lam (μ.colLen 1) *
    latticeSum fun f : TripleForward μ ν lam → ℤ =>
      signedWeight P μ f * marginMonomial (Xnode ν lam) (Znode ν lam) (margins f)

/-- E_s times the sum of W_μ(f) Z^{r(f)} X^{c(f)} over the integral points
(`MacdonaldFlow.endpointSum`) equals the sum, over the words κ with
|κ| ≤ R := |μ| − μ′₁ and at most s := μ′₂ rows, of w_{μ,κ} times E_s times the
cleared numerator of the word κ (`MacdonaldFlow.wordSum`). -/
theorem endpointSum_eq_sum_words (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    endpointSum P μ ν lam =
      ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
        (endpointFactor ν lam (μ.colLen 1) * wordSum ν lam (μ.size - μ.length) (μ.colLen 1) κ) := by
  unfold endpointSum latticeSum signedWeight wordSum
  simp only [latticeSum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun f _ => by ring

end MacdonaldFlow
