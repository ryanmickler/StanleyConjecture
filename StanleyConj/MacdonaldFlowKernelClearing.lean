import StanleyConj.MacdonaldFlowKernelSinkDemands
import StanleyConj.MacdonaldFlowPairing

/-!
# The cleared word identity

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module completes step 4. It sums the sink
coefficients over all sink demand vectors, which gives the cleared box
factors at every shift vector that the word reaches. It then
interchanges this finite sum with the shift sum of the word, which is
linear in its terminal function. The result is the cleared word
identity: for a word κ, the lattice-point sum of the word weight of κ
times the node monomial equals the shift sum of κ applied to the
cleared product.

## Notation

Work in ℚ(q,t) with u := t⁻¹ and β := q/t. Let x be the source letters,
Z the sink letters and s the number of levels of the direct edges. The
cleared box factor (`MacdonaldFlow.clearedBox`) of one lattice box is

    Γ_s(a, v) := ∏_{p<a} (1 − u^p v/β) · ∏_{a≤p<s} (1 − u^p v),

and the cleared product at a shift vector a is ∏ᵢ ∏ⱼ Γ_s(aⱼ, Zᵢ xⱼ),
over all pairs of a sink i and a source j. At the physical nodes
(`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`) it is
`MacdonaldFlow.clearedProduct`. The shift sum 𝒟_w F(a) for the
alphabet x is that of `MacdonaldFlowKernelWord`, and 𝒟_κ := 𝒟_w for
the list w of the row lengths of κ. The lattice points 𝒫_{n,R,s} ∩ ℤ^ℰ,
the monomial Z^{r(f)} x^{c(f)} of the margins of f and the set
{0, …, ns}^n of sink demand vectors (`demands`) are those of
`MacdonaldFlowKernelSinkDemands`. The word weight ω_κ(f)
(`MacdonaldFlow.wordWeight`) is that of `MacdonaldFlowKernelSlice`, and
the terminal function Π_{s,r}(x; a) (`sinkProduct`) is that of
`MacdonaldFlowKernelSourceScaling`. The cleared numerator of κ
(`MacdonaldFlow.wordSum`) is the lattice-point sum of ω_κ(f) times the
monomial of the margins of f at the physical nodes. The cleared word
identity for κ (`MacdonaldFlow.ClearedWordIdentity`) is the statement
that the cleared numerator of κ equals 𝒟_κ applied to the cleared
product at the zero shift vector, at the physical nodes.

## Main results

* `MacdonaldFlow.Kernel.lattice_word`: for a regular source alphabet x,
  any sink alphabet Z, |κ| ≤ R and ℓ(κ) ≤ s,

      ∑_{f ∈ 𝒫_{n,R,s} ∩ ℤ^ℰ} ω_κ(f) Z^{r(f)} x^{c(f)} = 𝒟_κ G(0),
      G(a) := ∏ᵢ ∏ⱼ Γ_s(aⱼ, Zᵢ xⱼ).

* `MacdonaldFlow.clearedWordIdentity`: the cleared word identity holds
  at the physical nodes for all diagrams ν and λ and every word κ with
  |κ| ≤ R and ℓ(κ) ≤ s.

## Sources

The cleared kernel is (6) in the note `bdd_triple_kernel.md`, §3,
subsection “Proof of the support bound”, on the unpushed branch
`codex/bdd-circular-lattice` (commit `f8eca6e`). The Lean outline is
step 4 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n R s : ℕ} {κ : YoungDiagram} {x : Fin n → QQt}

/-- Summing the sink coefficients over all sink demand vectors. For a shift
vector with aᵢ ≤ s for all i,

    ∑_{r ∈ {0, …, ns}^n} ∏ᵢ Zᵢ^(rᵢ) · Π_{s,r}(x; a) = ∏ᵢ ∏ⱼ Γ_s(aⱼ, Zᵢ xⱼ).

The coefficient of T^d in each sink series vanishes for d > ns, so the
finite set {0, …, ns}^n includes every nonzero term. -/
theorem demands_eval (x Z : Fin n → QQt) {a : Fin n → ℕ} (ha : ∀ i, a i ≤ s) :
    ∑ r ∈ demands n s, (∏ i, Z i ^ r i) * sinkProduct s r x a =
      ∏ i, ∏ j, clearedBox s (a j) (Z i * x j) := by
  simp_rw [← sink_evaluation ha x]
  rw [prod_univ_sum]
  exact sum_congr rfl fun r _ => by rw [prod_mul_distrib,mul_comm]; rfl

/-- The lattice-point sum of one word at a general alphabet. Let x be a
regular source alphabet and Z any sink alphabet, and let κ be a word
with |κ| ≤ R and ℓ(κ) ≤ s. Then the sum over the lattice points f of
the flow polytope of ω_κ(f) times the monomial Z^{r(f)} x^{c(f)} of the
margins of f equals 𝒟_κ G(0), where G(a) := ∏ᵢ ∏ⱼ Γ_s(aⱼ, Zᵢ xⱼ) is the
product over all pairs of a sink i and a source j.

The proof groups the lattice points by sink demand (`lattice_by_sink`),
evaluates each group by `restricted_sum`, and interchanges the finite
sum with the shift sum, which is linear in its terminal function. Every
shift vector reached by κ has coordinates at most ℓ(κ) ≤ s, so
`demands_eval` applies there. The statement includes the empty word. -/
theorem lattice_word (hx : Regular x) (Z : Fin n → QQt)
    (hr : κ.size ≤ R) (hs : κ.length ≤ s) :
    (latticeSum fun f : Flow n R s => wordWeight κ f * marginMonomial x Z (margins f)) =
      shiftSum x (fun a => ∏ i, ∏ j, clearedBox s (a j) (Z i * x j)) κ.rowLens 0 := by
  let F := ∑ r ∈ demands n s, (∏ i, Z i ^ r i) • sinkProduct s r x
  rw [lattice_by_sink]
  trans pathMap x κ.rowLens 0 F
  · unfold F
    rw [map_sum]
    refine sum_congr rfl fun r hr' => ?_
    rw [restricted_sum hx hr hs (total_le hr'),map_smul,smul_eq_mul]
    rfl
  · have he (a : Fin n → ℕ) (ha : ∀ i, a i ≤ s) :
        1 * F a = 1 * ∏ i, ∏ j, clearedBox s (a j) (Z i * x j) := by
      simpa only [one_mul,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using demands_eval x Z ha
    change shiftSum x F κ.rowLens 0 = _
    simpa only [one_mul] using shiftSum_congr x F
      (fun a => ∏ i, ∏ j, clearedBox s (a j) (Z i * x j)) 1 1 s he κ.rowLens 0
      (by simpa [YoungDiagram.length] using fun _ : Fin n => hs)

end MacdonaldFlow.Kernel

namespace MacdonaldFlow

/-- The cleared word identity (`MacdonaldFlow.ClearedWordIdentity`) for all
diagrams ν and λ and every word κ with |κ| ≤ R and ℓ(κ) ≤ s. The cleared
numerator of κ (`MacdonaldFlow.wordSum`), the lattice-point sum at the
physical nodes, equals the shift sum of κ, starting at the zero shift
vector, applied to the cleared product (`MacdonaldFlow.clearedProduct`).
No containment ν ⊆ λ is assumed. The cleared product is the cleared
kernel (6) of the note `bdd_triple_kernel.md`, §3, at the physical
nodes. The physical source letters are regular by
`MacdonaldFlow.Kernel.regular_Xnode`, and the identity follows from
`MacdonaldFlow.Kernel.lattice_word`. The identity does not involve the
endpoint factor E_s (`MacdonaldFlow.endpointFactor`). Hence it needs no
exception for excess overlap (`MacdonaldFlow.ExcessOverlap`), where
E_s = 0 (`MacdonaldFlow.endpointFactor_overlap`). -/
theorem clearedWordIdentity (ν lam : YoungDiagram) {R s : ℕ} {κ : YoungDiagram}
    (hr : κ.size ≤ R) (hs : κ.length ≤ s) : ClearedWordIdentity ν lam R s κ :=
  Kernel.lattice_word (Kernel.regular_Xnode ν lam) (Znode ν lam) hr hs

end MacdonaldFlow
