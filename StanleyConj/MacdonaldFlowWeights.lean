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

/-- Equation (1) of the flow note. The ratio of binomial coefficients
averages over placements of k retained positions containing h active ones.
An elementary function with index above n is zero in n variables. -/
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

/-- Integral forward coordinates on the universal graph. -/
abbrev Flow (n R s : ℕ) := Forward n R s → ℤ

/-- Outgoing forward throughput at an intermediate vertex. For lattice
points this equals incoming throughput by conservation. -/
def throughput (f : Flow n R s) (a : Fin R) : ℤ :=
  ∑ e with (graph n R s).src (.inl e) = .inr (.inl a), f e

/-- Only vertices with positive throughput count towards h in (1). -/
def activeCount (κ : YoungDiagram) (i : ℕ) (f : Flow n R s) : ℕ :=
  #{a : Fin R | a.val ∈ block κ i ∧ 0 < throughput f a}

open Classical in
/-- Edge table in §1. Boolean false labels type A and true labels type B.
A direct edge is used at most once and contributes its signed clearing level.
The value on a zero edge is one even when that edge is forbidden. -/
def edgeWeight (κ : YoungDiagram) (e : Forward n R s) (b : ℤ) : QQt :=
  if b = 0 then 1 else
    match e with
    | .inl _ | .inr (.inl _) => eta
    | .inr (.inr (.inl (_, false))) => -eta * z ^ (b.toNat - 1)
    | .inr (.inr (.inl (p, true))) =>
        if sameBlock κ p.val.1 p.val.2 then 0 else eta * u ^ b.toNat
    | .inr (.inr (.inr (_, _, a))) => -(u ^ a.val)

/-- The weight for one elementary word on the universal graph. Positions
after its last block must be unused. -/
def wordWeight (κ : YoungDiagram) (f : Flow n R s) : QQt :=
  if ∀ a : Fin R, κ.size ≤ a.val → throughput f a = 0 then
    (∏ e, edgeWeight κ e (f e)) *
      ∏ i ∈ range κ.length, blockWeight n (κ.rowLen i) (activeCount κ i f)
  else 0

/-- The signed weight W for a fixed first input and number of growing
columns. All word coefficients are computed from the first input alone. -/
def signedWeight (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (f : Flow n R s) : QQt :=
  ∑ κ ∈ words R s, inputCoeff P μ κ * wordWeight κ f

/-- The pair of integral margins in sink, source order. -/
abbrev Margins (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

/-- Each edge incident to an endpoint contributes to the corresponding
margin. A direct edge contributes at both ends. -/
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

/-- The source node on the final boundary. -/
def Xnode (ν lam : YoungDiagram) (j : Fin (growingColumns ν lam)) : QQt :=
  macT ^ lam.colLen (column ν lam j) / macQ ^ column ν lam j

/-- The sink node on the initial boundary. -/
def Znode (ν lam : YoungDiagram) (i : Fin (growingColumns ν lam)) : QQt :=
  macQ ^ (column ν lam i + 1) / macT ^ (ν.colLen (column ν lam i) + 1)

/-- The hook product B. The initial diagram uses the upper reversed hook
on growing columns and the final diagram uses the lower one there. -/
def endpointB (ν lam : YoungDiagram) : QQt :=
  let S := colsOf (skew ν lam)
  (∏ c ∈ ν.cells, if c.2 ∈ S then -macUpper macQ macT ν c else -macLower macQ macT ν c) *
    ∏ c ∈ lam.cells, if c.2 ∈ S then -macLower macQ macT lam c else -macUpper macQ macT lam c

/-- The factor F at a difference b of column indices and height difference d. -/
def endpointF (b d : ℕ) : QQt :=
  ∏ p ∈ range d,
    let v := macQ ^ b * macT ^ (p + 1)
    (1 - beta * v) / (1 - v) / beta

/-- The interaction factor A for ordered pairs of distinct growing columns. -/
def endpointA (ν lam : YoungDiagram) : QQt :=
  ∏ i : Fin (growingColumns ν lam), ∏ j with i < j,
    let a := column ν lam i
    let b := column ν lam j
    beta ^ height ν lam i * endpointF (b - a) (lam.colLen a - lam.colLen b) /
      endpointF (b - a) (ν.colLen a - ν.colLen b)

/-- Correction (3) for one lattice box. The shared levels in L_h and L_s
have already been cancelled, including at overlapping physical columns. -/
def correction (h s : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ Ico s h, (1 - u ^ p * v)) /
    ((∏ p ∈ range h, (1 - u ^ p * v / beta)) * ∏ p ∈ Ico h s, (1 - u ^ p * v))

/-- The scalar B/A times the endpoint correction in (4). -/
def prefactor (ν lam : YoungDiagram) (s : ℕ) : QQt :=
  endpointB ν lam / endpointA ν lam *
    ∏ i, ∏ j, correction (height ν lam j) s (Znode ν lam i * Xnode ν lam j)

/-- The cleared numerator for a single word evaluated at the physical nodes. -/
def wordSum (ν lam : YoungDiagram) (R s : ℕ) (κ : YoungDiagram) : QQt :=
  latticeSum fun f : Flow (growingColumns ν lam) R s =>
    wordWeight κ f * kernel (Xnode ν lam) (Znode ν lam) (margins f)

/-- The right side of the projected lattice formula on a nonempty input
with matched sizes and containment. -/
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
