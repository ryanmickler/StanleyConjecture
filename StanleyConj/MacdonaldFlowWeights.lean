import StanleyConj.MacdonaldFlowInput
import StanleyConj.MacdonaldFlowCuts

/-!
# Signed weights and endpoint evaluation

**Sources.** *Flow polytopes for arbitrary inputs and a positive formula for two shifts*,
`fd31fdf:notes/bdd_kernel_flows.md`, §1, edge table and (1)–(2),
and *A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §§1–2, (2)–(4).
We use the original row convention with q and t independent. Edge labels
belong to the lattice diagram. The two hook products use physical cells.

To compute one summand, `wordWeight` combines local edge factors with
one factor per block. `signedWeight` sums over the first-column expansion
of μ. The two boundary margins give the exponents of `kernel`. Substituting
`Xnode` and `Znode` gives `MacdonaldFlow.physicalSummand`. The endpoint
factor is common to the entire sum and first enters in `endpointSum`.

The plane characters are q and u = t⁻¹. Thus β = qu, z = β⁻¹ and η = 1 − z.
The signed edge weight and the node monomial are kept separate so the
same edge calculation can be used on a wall before specialization.
-/

noncomputable section

open Finset YoungDiagram SymFun UnionCorr.Windowing

namespace MacdonaldFlow

/-- The shift parameter u in the cleared kernel. -/
def u : QQt := macT⁻¹

/-- The parameter z in the boundary and internal factors. -/
def z : QQt := macT / macQ

/-- The parameter β in the endpoint correction. -/
def beta : QQt := macQ / macT

/-- The positive-throughput boundary weight η. -/
def eta : QQt := 1 - z

/-- The finite product φ in the block inversion. -/
def phi (d : ℕ) : QQt := ∏ i ∈ range d, (1 - z ^ (i + 1))

/-- The scalar for a block of d positions with h positive throughputs,
on an alphabet of size n. In equation (1) of
`fd31fdf:notes/bdd_kernel_flows.md`, §1, the binomial ratio averages over
retained sets containing all h active positions. The alternating sum
inverts this choice. When d exceeds n the elementary operator vanishes,
so the block has weight zero. Feasible active counts always satisfy h ≤ d. -/
def blockWeight (n d h : ℕ) : QQt :=
  if d ≤ n then
    (z ^ (n * d - (d + 1).choose 2))⁻¹ / (d.choose h : QQt) *
      ∑ k ∈ Icc h d, (k.choose h : QQt) *
        ((-1) ^ (d - k) * z ^ ((n - k) * (d - k) - (d - k).choose 2)) /
          (phi k * phi (d - k))
  else 0

/-- The positions of the block corresponding to row i of the word index. -/
def block (κ : YoungDiagram) (i : ℕ) : Finset ℕ :=
  let a := ∑ j ∈ range i, κ.rowLen j
  Ico a (a + κ.rowLen i)

/-- The type B factor is forbidden for two positions of the same block. -/
def sameBlock (κ : YoungDiagram) (a b : ℕ) : Prop :=
  ∃ i ∈ range κ.length, a ∈ block κ i ∧ b ∈ block κ i

variable {n R s : ℕ}

/-- An integer assignment to the forward edges of the graph. Membership
in `flows n R s` imposes the balance, nonnegativity and capacity tests.
Keeping the type unrestricted lets the formulas extend by definition
to assignments before those tests. -/
abbrev Flow (n R s : ℕ) := Forward n R s → ℤ

/-- Outgoing forward throughput at an intermediate vertex. For lattice
points this equals incoming throughput by conservation. -/
def throughput (f : Flow n R s) (a : Fin R) : ℤ :=
  ∑ e with (graph n R s).src (.inl e) = .inr (.inl a), f e

/-- Only vertices with positive throughput count towards h in (1). -/
def activeCount (κ : YoungDiagram) (i : ℕ) (f : Flow n R s) : ℕ :=
  #{a : Fin R | a.val ∈ block κ i ∧ 0 < throughput f a}

open Classical in
/-- Weight of a forward edge with integer value b in the word κ.
For a feasible flow an unused edge has weight one. A positive boundary
edge contributes η. The two internal labels give −η z^(b−1) and η u^b,
with the latter forbidden inside a block. A selected direct edge at level
a contributes −u^a. Its source and sink factors enter later through
`kernel`, giving −u^a Zᵢ Xⱼ at the physical nodes. -/
def edgeWeight (κ : YoungDiagram) (e : Forward n R s) (b : ℤ) : QQt :=
  if b = 0 then 1 else
    match e with
    | .inl _ | .inr (.inl _) => eta
    | .inr (.inr (.inl (_, false))) => -eta * z ^ (b.toNat - 1)
    | .inr (.inr (.inl (p, true))) =>
        if sameBlock κ p.val.1 p.val.2 then 0 else eta * u ^ b.toNat
    | .inr (.inr (.inr (_, _, a))) => -(u ^ a.val)

/-- For a fixed word κ, multiply the edge factors and one `blockWeight`
for each row of κ. Positions past the first |κ| slots must be idle.
This convention permits a single graph of R positions for all words
of size at most R. The first-column coefficient and the boundary
monomial are both external to this weight. -/
def wordWeight (κ : YoungDiagram) (f : Flow n R s) : QQt :=
  if ∀ a : Fin R, κ.size ≤ a.val → throughput f a = 0 then
    (∏ e, edgeWeight κ e (f e)) *
      ∏ i ∈ range κ.length, blockWeight n (κ.rowLen i) (activeCount κ i f)
  else 0

/-- The coefficient W_μ(f) of a forward flow f, before evaluation of
the boundary monomial. Sum `wordWeight` over the fitting words with
coefficients `inputCoeff P μ κ`. The endpoints ν and λ influence the
graph through the number n of growing columns. Their actual column
indices and heights enter through `Xnode` and `Znode`. -/
def signedWeight (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (f : Flow n R s) : QQt :=
  ∑ κ ∈ words R s, inputCoeff P μ κ * wordWeight κ f

/-- The pair of integral margins in sink, source order. -/
abbrev Margins (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

/-- The pair (r,c) of sink inflows and source outflows. A direct edge
from j to i contributes to rᵢ and cⱼ, whereas an internal edge contributes
to neither. On a feasible flow these are exactly the row and column sums
of any completing return table, in sink-by-source order. -/
def margins (f : Flow n R s) : Margins n :=
  (fun i => ∑ e with (graph n R s).dst (.inl e) = .inr (.inr i), f e,
   fun j => ∑ e with (graph n R s).src (.inl e) = .inl j, f e)

/-- The monomial Zʳ Xᶜ for integral margins. The exponents of a feasible
flow are nonnegative, so conversion to naturals is exact there. -/
def kernel (X Z : Fin n → QQt) (m : Margins n) : QQt :=
  (∏ i, Z i ^ (m.1 i).toNat) * ∏ j, X j ^ (m.2 j).toNat

/-- The coefficient of a prescribed margin is the sum in its forward fibre.
There is no sum over completions of the flow. -/
def fibreWeight (w : Flow n R s → QQt) (m : Margins n) : QQt :=
  ∑ f ∈ flows n R s with margins f = m, w f

/-- Grouping by the two margins gives the finite kernel expansion with
one coefficient per margin, even for signed weights. -/
theorem sum_by_margins (w : Flow n R s → QQt) (X Z : Fin n → QQt) :
    latticeSum (fun f => w f * kernel X Z (margins f)) =
      ∑ m ∈ (flows n R s).image margins, fibreWeight w m * kernel X Z m := by
  unfold latticeSum
  rw [← sum_fiberwise_of_maps_to (g := margins) (t := (flows n R s).image margins)
    (fun f hf => mem_image_of_mem _ hf)]
  refine sum_congr rfl fun m _ => ?_
  rw [fibreWeight, sum_mul]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

/-- Sorted column labels. These are zero-based in Lean, so the one-based
index b in the note is one more than this label. -/
def column (ν lam : YoungDiagram) : Fin (growingColumns ν lam) ↪o ℕ :=
  (colsOf (skew ν lam)).orderEmbOfFin rfl

/-- The number of new cells in a growing column. -/
def height (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) : ℕ :=
  lam.colLen (column ν lam i) - ν.colLen (column ν lam i)

/-- The source character at the final boundary. If j indexes physical
column b, counted from zero, with output height L = λ.colLen b, then
Xⱼ = t^L q^(−b). Gaps between growing columns affect b. The rank j
in the ordered list of growing columns cannot replace b in this formula. -/
def Xnode (ν lam : YoungDiagram) (j : Fin (growingColumns ν lam)) : QQt :=
  macT ^ lam.colLen (column ν lam j) / macQ ^ column ν lam j

/-- The sink character at the initial boundary. For zero-based physical
column b of height V = ν.colLen b, this is Zᵢ = q^(b+1) t^(−V−1).
Together with `Xnode` it makes u^a Zᵢ Xⱼ the plane character of the
direct slot labelled by source j, sink i and level a. -/
def Znode (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) : QQt :=
  macQ ^ (column ν lam i + 1) / macT ^ (ν.colLen (column ν lam i) + 1)

/-- The reversed hook product B of `f8eca6e:notes/bdd_triple_kernel.md`,
§2. In every growing column use the upper hook of ν and the lower
hook of λ. In the other columns interchange these choices. Every
physical cell contributes the negative of the library hook. -/
def endpointB (ν lam : YoungDiagram) : QQt :=
  let S := colsOf (skew ν lam)
  (∏ c ∈ ν.cells, if c.2 ∈ S then -macUpper macQ macT ν c else -macLower macQ macT ν c) *
    ∏ c ∈ lam.cells, if c.2 ∈ S then -macLower macQ macT lam c else -macUpper macQ macT lam c

/-- The factor F at a difference b of column indices and height difference d. -/
def endpointF (b d : ℕ) : QQt :=
  ∏ p ∈ range d,
    let v := macQ ^ b * macT ^ (p + 1)
    (1 - beta * v) / (1 - v) / beta

/-- The interaction A over ordered pairs of growing columns with i < j.
Each factor uses the physical column gap and the differences of the
two heights before and after adding the skew shape. The power of β
uses the growth of the left column. The endpoint ratio is B/A. -/
def endpointA (ν lam : YoungDiagram) : QQt :=
  ∏ i : Fin (growingColumns ν lam), ∏ j with i < j,
    let a := column ν lam i
    let b := column ν lam j
    beta ^ height ν lam i * endpointF (b - a) (lam.colLen a - lam.colLen b) /
      endpointF (b - a) (ν.colLen a - ν.colLen b)

/-- Correction for a source column of added height h, uniform capacity s
and node product v = Zᵢ Xⱼ. It converts a terminal product truncated
at s into the strip product truncated at h. The extra levels from s
to h contribute numerator factors when h > s. The reverse discrepancy
gives denominator factors when h < s. See `MacdonaldFlow.correction_mul_box`. -/
def correction (h s : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ Ico s h, (1 - u ^ p * v)) /
    ((∏ p ∈ range h, (1 - u ^ p * v / beta)) * ∏ p ∈ Ico h s, (1 - u ^ p * v))

/-- The common endpoint factor Eₛ = (B/A) C_{h,s} in (3) of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §1. Multiply the
reversed-hook to interaction ratio by the correction at each ordered
sink-source pair, using the source height. This factor can vanish.
`MacdonaldFlow.prefactor_eq_zero_iff` identifies its zero set with
excess overlap. -/
def prefactor (ν lam : YoungDiagram) (s : ℕ) : QQt :=
  endpointB ν lam / endpointA ν lam *
    ∏ i, ∏ j, correction (height ν lam j) s (Znode ν lam i * Xnode ν lam j)

/-- The cleared numerator for a single word evaluated at the physical nodes. -/
def wordSum (ν lam : YoungDiagram) (R s : ℕ) (κ : YoungDiagram) : QQt :=
  latticeSum fun f : Flow (growingColumns ν lam) R s =>
    wordWeight κ f * kernel (Xnode ν lam) (Znode ν lam) (margins f)

/-- The physical edge and block sum with the common endpoint factor restored.
For a nonempty μ and ν ⊆ λ of matching sizes this is the integral
Macdonald pairing by `MacdonaldFlow.macPair_eq_prefactor_mul_latticeSum`.
For the version handling empty inputs and incompatible sizes see
`MacdonaldFlow.flowPairing`. For the sum before multiplying by Eₛ
see `MacdonaldFlow.clearedNumerator`. -/
def endpointSum (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  prefactor ν lam (μ.colLen 1) *
    latticeSum fun f : TripleForward μ ν lam → ℤ =>
      signedWeight P μ f * kernel (Xnode ν lam) (Znode ν lam) (margins f)

/-- The universal graph realizes the finite linear combination of all the
word sums with their first-column coefficients. -/
theorem endpointSum_eq_sum_words (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    endpointSum P μ ν lam =
      ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
        (prefactor ν lam (μ.colLen 1) * wordSum ν lam (μ.size - μ.length) (μ.colLen 1) κ) := by
  unfold endpointSum latticeSum signedWeight wordSum
  simp only [latticeSum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun f _ => by ring

end MacdonaldFlow
