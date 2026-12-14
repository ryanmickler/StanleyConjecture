import StanleyConj.MacdonaldFlowKernelVertex

/-!
# Eliminating a vertex inside a linear combination of states

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module completes the elimination of one
vertex in step 2. After some vertices have been eliminated, the
constrained edge sum is a linear map applied to the coefficients of a
family of target series, one family for each state r. When the next
vertex v is added, it is either idle or active. The two cases use two
linear maps L₀ and L₁, so the block weight changes only when v is
active.

## Notation

Work in ℚ(q,t) with z := t/q and η := 1 − z, and use the notation of
`MacdonaldFlowKernelPrefix` and `MacdonaldFlowKernelVertex`: the set
{0, …, m}^A of bounded assignments on A (`box`), the incoming total
in(a) (`incoming`), the coefficient [T^d] P of a family of target
series (`extract`), the earlier demand vector d ⊖_v b (`earlier`) and
the constrained sum Σ(A, w, d) (`prefixSum`). For each state r in an
index type α, P_r is a family of target series, x_r an alphabet and
S_r a finite set of available letters. Write θ_r(b) and 𝔢_r(y) for the
term θ(b) (`rowValue`) and the coefficient 𝔢(y) (`emit`) of
`MacdonaldFlowKernelVertex` with the target series P_r. The maps L₀,
L₁ and L_k are ℚ(q,t)-linear maps from functions on α to ℚ(q,t).

## Main results

* `MacdonaldFlow.Kernel.prefixSum_linear`: if the constrained sum on the
  earlier edges is L_k applied to r ↦ [T^(d ⊖_v b)] P_r, where k is
  the throughput of v, then the sum with the outgoing edges of v added
  is ∑_b L_{∑_e b(e)}(r ↦ θ_r(b)).
* `MacdonaldFlow.Kernel.prefixSum_transfer`: with L₀ for the zero
  assignment and L₁ for the positive ones, and with the series at v a
  source product, the constrained sum is
  L₀(r ↦ [T^d] P_r) plus L₁ applied to the active terms of
  `rowValue_active`.

## Sources

These are the constant terms of the note `bdd_kernel_flows.md`, §2, on
the unpushed branch `codex/bdd-circular-lattice` (commit `fd31fdf`),
evaluated on finite edge assignments. The Lean outline is step 2 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E ι α : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq ι] {v : V} {m : ℕ} {d : V → ℕ} {A B : Finset E}
    {p : E → Option V} {t : E → V} {Q : E → PowerSeries QQt}

/-- Pull the sum over the outgoing assignments of v through a linear
combination of earlier states. Let A and B be disjoint, let every edge
of B start at v, and suppose that no edge of A ∪ B starts at the target
of an edge of B. Let (𝔴_n)_{n ∈ ℕ} be a sequence of weights (`W`) with
w(a + b) = 𝔴_{∑_e b(e)}(a) for all a ∈ {0, …, m}^A and b ∈ {0, …, m}^B.
Suppose that for every b ∈ {0, …, m}^B with in(b) ≤ d,

    Σ(A, 𝔴_{∑_e b(e)}, d ⊖_v b) = L_{∑_e b(e)}(r ↦ [T^(d ⊖_v b)] P_r).

Then Σ(A ∪ B, w, d) = ∑_{b ∈ {0, …, m}^B} L_{∑_e b(e)}(r ↦ θ_r(b)). -/
theorem prefixSum_linear (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a)
    (P : α → V → PowerSeries QQt) (L : ℕ → (α → QQt) →ₗ[QQt] QQt)
    (hprev : ∀ b ∈ box B m, incoming t b ≤ d →
      prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) =
        L (∑ e, b e) (fun r => extract (P r) (earlier t v d b))) :
    prefixSum p t Q (A ∪ B) m w d =
      ∑ b ∈ box B m, L (∑ e, b e) (fun r => rowValue t Q (P r) v d b B) := by
  rw [prefixSum_split Q hd hp ht w W hw]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : incoming t b ≤ d
  · rw [ite_eq_left h, hprev b hb h, ← smul_eq_mul, ← map_smul]
    congr 1
    funext r
    simp only [rowValue, h, ite_true, Pi.smul_apply, smul_eq_mul]
  · simp only [rowValue, h, ite_false, mul_zero]
    exact (map_zero _).symm

/-- Elimination of the next vertex v in a graph whose earlier part is a
linear combination of target-series coefficients. Assume the
hypotheses of `prefixSum_linear` with L_k = L₀ for k = 0 and L_k = L₁
for k > 0. Assume moreover that, for every state r, the letters x_r are
pairwise distinct and nonzero and the series of P_r at v is the source
product over S_r, that every outgoing series has constant term 1, that
d_v = 0 and that every demand is at most m. Then Σ(A ∪ B, w, d) equals

    L₀(r ↦ [T^d] P_r)
      + L₁(r ↦ (z^|S_r| − 1) [T^d] P_r + ∑_{i ∈ S_r} η ρ_{S_r}(i) 𝔢_r(x_{r,i})).

The zero assignment, in which v is idle, uses L₀. The positive
assignments use L₁ and are evaluated by `rowValue_active`. -/
theorem prefixSum_transfer (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a)
    (P : α → V → PowerSeries QQt) (L₀ L₁ : (α → QQt) →ₗ[QQt] QQt)
    (hprev : ∀ b ∈ box B m, incoming t b ≤ d →
      prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) =
        (if (∑ e, b e) = 0 then L₀ else L₁) (fun r => extract (P r) (earlier t v d b)))
    (x : α → ι → QQt) (hx : ∀ r, Function.Injective (x r)) (hn : ∀ r i, x r i ≠ 0)
    (S : α → Finset ι) (hP : ∀ r, P r v = source z (x r) (S r))
    (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (hv : d v = 0) (hm : ∀ j, d j ≤ m) :
    prefixSum p t Q (A ∪ B) m w d =
      L₀ (fun r => extract (P r) d) +
      L₁ (fun r => (z ^ (S r).card - 1) * extract (P r) d +
        ∑ i ∈ S r, eta * residue z (x r) (S r) i * emit t B Q (P r) d (x r i)) := by
  have hz : (0 : E → ℕ) ∈ box B m := mem_box.mpr (by simp)
  rw [prefixSum_linear hd hp ht w W hw P (fun k => if k = 0 then L₀ else L₁) hprev,
    ← add_sum_erase _ _ hz]
  congr 1
  · simp only [Pi.zero_apply, sum_const_zero, ite_true, rowValue_zero hQ]
  · have he : (fun r => (z ^ (S r).card - 1) * extract (P r) d +
        ∑ i ∈ S r, eta * residue z (x r) (S r) i * emit t B Q (P r) d (x r i)) =
        ∑ b ∈ (box B m).erase 0, fun r => rowValue t Q (P r) v d b B := by
      funext r
      rw [Finset.sum_apply]
      exact (rowValue_active (hx r) (hn r) (S r) (hP r) hQ
        (fun e h he => ht e h e (mem_union_right _ h) ((hp e h).trans (by rw [he]))) hv hm).symm
    rw [he, map_sum]
    refine sum_congr rfl fun b hb => ?_
    have hh : (∑ e, b e) ≠ 0 := by
      intro h
      exact (mem_erase.mp hb).1 (funext fun e => (sum_eq_zero_iff_of_nonneg
        (fun j _ => Nat.zero_le (b j))).mp h e (mem_univ _))
    rw [ite_eq_right hh]
end MacdonaldFlow.Kernel
