import StanleyConj.MacdonaldFlowKernelReceive

/-!
# Splitting the constrained edge sum at an intermediate vertex

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices one
at a time at fixed demands. This module defines the weighted sum over
edge assignments that satisfy conservation on a set of processed edges
and splits it at the last processed vertex. It is the finite-sum form
of one constant-term extraction.

## Notation

Use the notation of `MacdonaldFlowKernelBox` and
`MacdonaldFlowKernelReceive`: the set {0, …, m}^A of assignments
bounded by m and supported on A (`box`), the incoming total in(a)
(`incoming`), the coefficient [T^d] P := ∏_v [T^(d_v)] P_v of a family
of target series (`extract`), the weight [T^a] Q_A := ∏_{e ∈ A} [T^(a(e))] Q_e
of an assignment (`weight`) and the family 𝔯_A P, in which the series
of the edges of A are multiplied into the series at their targets
(`receive`). Each edge e has a target e⁺ ∈ V (the argument `t`) and an origin e⁻
(the argument `p`), with e⁻ = none if e leaves an original source.
Sources have no conservation equation. The outgoing total of a at v
is out(a)(v) := ∑_{e : e⁻ = v} a(e) (`outgoing`).
For a set A of processed edges, a weight w on assignments and a demand
vector d : V → ℕ, the constrained sum (`prefixSum`) is

    Σ(A, w, d) := ∑_{a ∈ {0, …, m}^A} [in(a) = out(a) + d] [T^a] Q_A · w(a).

The condition says that at every target the incoming total equals the
outgoing total plus the demand still required there. If B is the set
of outgoing edges of a vertex v and b is an assignment on B, the demand
vector before B is processed is

    d ⊖_v b := (d − in(b)) + (∑_e b(e)) 1_v   (`earlier`),

where 1_v is the indicator vector of v.

## Main results

* `MacdonaldFlow.Kernel.prefixSum_split`: if the edges of B start at v,
  B is disjoint from A, no processed edge starts at a target of B and
  w(a + b) = 𝔴_{∑_e b(e)}(a) for a sequence (𝔴_n)_{n ∈ ℕ} of weights (`W`),
  then Σ(A ∪ B, w, d) is the sum over b ∈ {0, …, m}^B with in(b) ≤ d of
  [T^b] Q_B · Σ(A, 𝔴_{∑_e b(e)}, d ⊖_v b).
* `MacdonaldFlow.Kernel.prefixSum_sources`: if every edge of A leaves an
  original source, Σ(A, 1, d) = [T^d] (𝔯_A 1), the coefficient at d of
  the products of the edge series at their targets.

## Sources

This is the finite form of the constant-term extraction in the note
`bdd_kernel_flows.md`, §2, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline is
step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The outgoing total out(a)(v) := ∑_{e : e⁻ = v} a(e) of the
assignment a at the vertex v. Here p(e) is the origin of e, or none if
e leaves an original source. Sources have no conservation equation, and
a sink has no outgoing edges. -/
def outgoing (p : E → Option V) (a : E → ℕ) (v : V) := incoming p a (some v)

/-- The constrained sum

    Σ(A, w, d) := ∑_{a ∈ {0, …, m}^A} [in(a) = out(a) + d] [T^a] Q_A · w(a)

over the assignments on the edge set A. At every target v the incoming
total must equal the outgoing total plus the demand d_v still required
at v. The weight w may include factors from completed blocks. -/
def prefixSum (p : E → Option V) (t : E → V) (Q : E → PowerSeries QQt)
    (A : Finset E) (m : ℕ) (w : (E → ℕ) → QQt) (d : V → ℕ) : QQt :=
  ∑ a ∈ box A m, if incoming t a = outgoing p a + d then weight Q A a * w a else 0

omit [DecidableEq E] [Fintype V] in
/-- Outgoing totals are additive: out(a + b) = out(a) + out(b). -/
theorem outgoing_add (p : E → Option V) (a b : E → ℕ) :
    outgoing p (a+b) = outgoing p a + outgoing p b := by
  funext i
  rw [outgoing, incoming_add]
  rfl

variable {A B : Finset E} {m : ℕ} {p : E → Option V} {t : E → V}
    {a b : E → ℕ} {v : V}

omit [Fintype V] in
/-- If no edge of A starts at v, every a ∈ {0, …, m}^A has outgoing total 0
at v. -/
theorem outgoing_zero (ha : a ∈ box A m) (hn : ∀ e ∈ A, p e ≠ some v) :
    outgoing p a v = 0 := by
  exact sum_eq_zero fun e he => (mem_box.mp ha).2 e (fun h => hn e h (mem_filter.mp he).2)

omit [Fintype V] in
/-- If every edge of B starts at v, every b ∈ {0, …, m}^B has outgoing total
∑_e b(e) at v and 0 at every other vertex. -/
theorem outgoing_row (hb : b ∈ box B m) (hp : ∀ e ∈ B, p e = some v) :
    outgoing p b = Pi.single v (∑ e, b e) := by
  funext j
  by_cases hj : j = v
  · subst j
    rw [Pi.single_eq_same, outgoing, incoming]
    exact sum_subset (filter_subset _ _) fun e he hh =>
      (mem_box.mp hb).2 e (fun h => hh (mem_filter.mpr ⟨he, hp e h⟩))
  · rw [Pi.single_eq_of_ne hj]
    exact outgoing_zero hb fun e he => by rw [hp e he]; exact mt Option.some.inj (Ne.symm hj)

omit [Fintype V] in
/-- If no edge of B ends at v, every b ∈ {0, …, m}^B has incoming total 0 at
v. -/
theorem incoming_zero (hb : b ∈ box B m) (ht : ∀ e ∈ B, t e ≠ v) :
    incoming t b v = 0 := by
  exact sum_eq_zero fun e he => (mem_box.mp hb).2 e (fun h => ht e h (mem_filter.mp he).2)

omit [Fintype V] in
/-- Let a ∈ {0, …, m}^A and b ∈ {0, …, m}^B, and suppose that no edge of A ∪ B
starts at the target of an edge of B. If a + b satisfies
in(a + b) = out(a + b) + d, then in(b) ≤ d. At a target of an edge
of B the outgoing total of a + b is 0, so the incoming total of b there
is at most the demand. At every other vertex b has incoming total 0. -/
theorem incoming_le (ha : a ∈ box A m) (hb : b ∈ box B m)
    (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e)) {d : V → ℕ}
    (he : incoming t (a+b) = outgoing p (a+b) + d) : incoming t b ≤ d := by
  intro i
  by_cases h : ∃ e ∈ B, t e = i
  · obtain ⟨e, he', rfl⟩ := h
    have hz : outgoing p (a+b) (t e) = 0 := by
      rw [outgoing_add, Pi.add_apply, outgoing_zero ha
        (fun j h => ht e he' j (mem_union_left _ h)), outgoing_zero hb
        (fun j h => ht e he' j (mem_union_right _ h)), add_zero]
    have hh := congrFun he (t e)
    rw [incoming_add, Pi.add_apply, Pi.add_apply, hz, zero_add] at hh
    exact (Nat.le_add_left _ _).trans hh.le
  · rw [incoming_zero hb (fun e he hi => h ⟨e,he,hi⟩)]
    exact Nat.zero_le _

/-- The demand vector d ⊖_v b := (d − in(b)) + (∑_e b(e)) 1_v before
the assignment b on the outgoing edges of v is processed, with
truncated subtraction in each coordinate. The amounts
delivered by b are removed from the demands at their targets, and the
throughput of v becomes a demand at v. -/
def earlier (t : E → V) (v : V) (d : V → ℕ) (b : E → ℕ) : V → ℕ :=
  (d - incoming t b) + Pi.single v (∑ e, b e)

omit [DecidableEq E] in
/-- If in(b) ≤ d, then d ⊖_v b has the same total as d. -/
theorem sum_earlier {d : V → ℕ} (v : V) (h : incoming t b ≤ d) :
    ∑ j, earlier t v d b j = ∑ j, d j := by
  have hh : ∑ j, (d j - incoming t b j) + ∑ j, incoming t b j = ∑ j, d j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (h j)
  simp only [earlier, Pi.add_apply, Pi.sub_apply, sum_add_distrib, Pi.single_apply]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), ← sum_incoming t b]
  exact hh

omit [Fintype V] in
/-- Let every edge of B start at v, b ∈ {0, …, m}^B and in(b) ≤ d. Then
a + b satisfies the balance condition with demand d if and only if a
satisfies it with demand d ⊖_v b. -/
theorem balance_iff {d : V → ℕ} (hb : b ∈ box B m) (hp : ∀ e ∈ B, p e = some v)
    (h : incoming t b ≤ d) :
    incoming t (a+b) = outgoing p (a+b) + d ↔
      incoming t a = outgoing p a + earlier t v d b := by
  rw [incoming_add, outgoing_add, outgoing_row hb hp]
  have he : outgoing p a + Pi.single v (∑ e, b e) + d =
      outgoing p a + earlier t v d b + incoming t b := by
    rw [earlier, add_comm (d - incoming t b), ← add_assoc, add_assoc _ (d - incoming t b),
      tsub_add_cancel_of_le h]
  rw [he, add_left_inj]

/-- Splitting the constrained sum at a vertex v. Let A and B be disjoint,
let every edge of B start at v, and suppose that no edge of A ∪ B starts
at the target of an edge of B. Let (𝔴_n)_{n ∈ ℕ} be a sequence of weights
(`W`) with w(a + b) = 𝔴_{∑_e b(e)}(a) for all a ∈ {0, …, m}^A and
b ∈ {0, …, m}^B. Then

    Σ(A ∪ B, w, d) = ∑_{b ∈ {0, …, m}^B} [T^b] Q_B ·
                       [in(b) ≤ d] Σ(A, 𝔴_{∑_e b(e)}, d ⊖_v b).

The weight on the earlier edges may depend on the throughput of v. This
is used to count the active positions of a block. -/
theorem prefixSum_split (Q : E → PowerSeries QQt) (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a) (d : V → ℕ) :
    prefixSum p t Q (A ∪ B) m w d = ∑ b ∈ box B m, weight Q B b *
      if incoming t b ≤ d then prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) else 0 := by
  rw [prefixSum, sum_box_union hd, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : incoming t b ≤ d
  · rw [ite_eq_left h, prefixSum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    simp only [balance_iff hb hp h, weight_add Q hd ha hb, hw a ha b hb]
    split
    · ring
    · rw [mul_zero]
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun a ha => ite_eq_right (mt (incoming_le ha hb ht) h)

omit [DecidableEq V] in
/-- For the constant series 1 at every target, [T^d] 1 is 1 if d = 0 and 0
otherwise. -/
theorem extract_one (d : V → ℕ) :
    extract (fun _ => 1) d = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · subst d; simp [extract]
  · rw [ite_eq_right h]
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ v) (by simp [show d v ≠ 0 from hv])

/-- Initial case of the elimination. If every edge of A leaves an original
source and every demand satisfies d_i ≤ m, then
Σ(A, 1, d) = [T^d] (𝔯_A 1), the coefficient at d of the products of the
series of the edges of A at their targets. -/
theorem prefixSum_sources (Q : E → PowerSeries QQt) (t : E → V)
    (hp : ∀ e ∈ A, p e = none) {d : V → ℕ} (hm : ∀ i, d i ≤ m) :
    prefixSum p t Q A m (fun _ => 1) d =
      extract (receive t Q A (fun _ => 1)) d := by
  rw [prefixSum, extract_receive _ _ _ _ hm]
  refine sum_congr rfl fun a ha => ?_
  have he : outgoing p a = 0 := funext fun i =>
    outgoing_zero ha (fun e he => by rw [hp _ he]; simp)
  rw [he, zero_add, mul_one, debit]
  by_cases h : incoming t a = d
  · simp [h, extract_one]
  rw [ite_eq_right h]
  split
  · next hl =>
    have hn : d - incoming t a ≠ 0 := fun hz => h (le_antisymm hl (tsub_eq_zero_iff_le.mp hz))
    rw [extract_one, ite_eq_right hn, mul_zero]
  · rw [mul_zero]
end MacdonaldFlow.Kernel
