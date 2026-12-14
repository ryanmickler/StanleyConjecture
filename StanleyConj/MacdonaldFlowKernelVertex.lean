import StanleyConj.MacdonaldFlowKernelPrefix

/-!
# Eliminating one intermediate vertex by partial fractions

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices one
at a time at fixed demands. This module eliminates a single vertex v.
The series arriving at v is a source product, and the partial fraction
expansion of `MacdonaldFlowKernelSource` either uses the zero node or
selects one letter. A selected letter is substituted into all outgoing
edge series of v. Conservation at v forces the exponent of the selected
letter to equal the total on the outgoing edges.

## Notation

Work in ℚ(q,t) with z := t/q and η := 1 − z. Use the notation of
`MacdonaldFlowKernelPrefix`: the set {0, …, m}^A of bounded
assignments on A (`box`), the incoming total in(a) (`incoming`), the
coefficient [T^d] P of a family of target series (`extract`), the
weight [T^a] Q_A := ∏_{e ∈ A} [T^(a(e))] Q_e (`weight`), the debit
(𝔡_k g)(d) := g(d − k) if k ≤ d and 0 otherwise (`debit`), and the
earlier demand vector d ⊖_v b (`earlier`). Let v be the vertex to be
eliminated, B its set of outgoing edges with series Q_e, P the family
of target series and d the demand vector. Let x be an alphabet, S a
finite set of available letters and ρ_S(i) the residue of
`MacdonaldFlowKernelSource`.
For an assignment b on B, the term of b before the block weight is
applied is

    θ(b) := [T^b] Q_B · [T^(d ⊖_v b)] P if in(b) ≤ d, else 0   (`rowValue`).

For y in ℚ(q,t), put 𝔢(y) := [T^d] P′ (`emit`), where
P′_j := (∏_{e ∈ B, e⁺ = j} Q_e(yT)) P_j is obtained from P by
substituting T ↦ yT in the series of the edges of B and multiplying
them into the target series.

## Main results

* `MacdonaldFlow.Kernel.rowValue_sum`: if the letters are pairwise
  distinct and nonzero, the series at v is the source
  product over S, every outgoing series has constant term 1, no
  outgoing edge ends at v, d_v = 0 and every demand is at most m, then
  ∑_{b ∈ {0, …, m}^B} θ(b) = z^|S| [T^d] P + ∑_{i ∈ S} η ρ_S(i) 𝔢(xᵢ).
* `MacdonaldFlow.Kernel.rowValue_active`: the sum over nonzero b, that
  is over assignments in which v is active, is
  (z^|S| − 1) [T^d] P + ∑_{i ∈ S} η ρ_S(i) 𝔢(xᵢ).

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

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq ι] {v : V} {m : ℕ} {d : V → ℕ} {B : Finset E} {t : E → V}
    {Q : E → PowerSeries QQt} {P : V → PowerSeries QQt}

omit [DecidableEq E] in
/-- If d_v = 0, the series P_v has constant term 1 and b delivers nothing to
v, then

    [T^(d ⊖_v b)] P = [T^(∑_e b(e))] P_v · [T^(d − in(b))] P.

The demand at v created by the throughput of b is read from P_v alone. -/
theorem extract_earlier (hd : d v = 0) (hP : coeff 0 (P v) = 1)
    {b : E → ℕ} (ht : incoming t b v = 0) :
    extract P (earlier t v d b) = coeff (∑ e, b e) (P v) * extract P (d - incoming t b) := by
  unfold extract
  rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun j =>
    coeff ((d - incoming t b : V → ℕ) j) (P j)) (mem_univ v)]
  simp only [earlier, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, hd, ht, Nat.sub_zero,
    zero_add, hP, one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

/-- Substituting T ↦ yT in every edge series multiplies the weight
[T^b] Q_B of b ∈ {0, …, m}^B by y^(∑_e b(e)). -/
theorem weight_rescale (Q : E → PowerSeries QQt) {b : E → ℕ} (hb : b ∈ box B m) (y : QQt) :
    weight (fun e => rescale y (Q e)) B b = weight Q B b * y ^ (∑ e, b e) := by
  have he : ∑ e ∈ B, b e = ∑ e, b e :=
    sum_subset (subset_univ _) fun e _ hn => (mem_box.mp hb).2 e hn
  simp only [weight, coeff_rescale, prod_mul_distrib, prod_pow_eq_pow_sum, he, mul_comm]

/-- The coefficient 𝔢(y) := [T^d] P′, where P′ is obtained from the
target series P by substituting T ↦ yT in the series of the edges of B
and multiplying them in. With y a selected letter xᵢ, this evaluates
the outgoing edges of a vertex at the node xᵢ. -/
def emit (t : E → V) (B : Finset E) (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (d : V → ℕ) (y : QQt) := extract (receive t (fun e => rescale y (Q e)) B P) d

/-- If every demand is at most m, then

    𝔢(y) = ∑_{b ∈ {0, …, m}^B} [T^b] Q_B · y^(∑_e b(e)) · (𝔡_{in(b)} [T^•] P)(d). -/
theorem emit_eq (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (t : E → V) (B : Finset E) (hm : ∀ j, d j ≤ m) (y : QQt) :
    emit t B Q P d y =
      ∑ b ∈ box B m, weight Q B b * y ^ (∑ e, b e) * debit (incoming t b) (extract P) d := by
  rw [emit, extract_receive _ _ _ _ hm]
  exact sum_congr rfl fun b hb => by rw [weight_rescale Q hb]

omit [Fintype E] [DecidableEq E] in
/-- If every series Q_e with e ∈ B has constant term 1, then 𝔢(0) = [T^d] P.
The zero node adds no factor. -/
theorem emit_zero (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (P : V → PowerSeries QQt)
    (t : E → V) (d : V → ℕ) : emit t B Q P d 0 = extract P d := by
  have he (e) (he : e ∈ B) : rescale (0:QQt) (Q e) = 1 := by
    ext k
    rw [coeff_rescale, coeff_one]
    cases k <;> simp [hQ e he]
  apply congrArg (fun R => extract R d)
  funext j
  rw [receive, prod_eq_one (fun e h => he e (mem_filter.mp h).1), one_mul]

/-- The term θ(b) of the outgoing assignment b at v before the block weight
is applied. It is [T^b] Q_B · [T^(d ⊖_v b)] P if in(b) ≤ d, and 0
otherwise. -/
def rowValue (t : E → V) (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (v : V) (d : V → ℕ) (b : E → ℕ) (B : Finset E) : QQt :=
  weight Q B b * if incoming t b ≤ d then extract P (earlier t v d b) else 0

/-- Elimination of one intermediate vertex v. Let x be an alphabet of
pairwise distinct nonzero letters. Assume that the series at v is the
source product over a finite set S, that every outgoing series has
constant term 1 and that no
outgoing edge ends at v. Assume d_v = 0 and d_j ≤ m for all j. Then

    ∑_{b ∈ {0, …, m}^B} θ(b) = z^|S| [T^d] P + ∑_{i ∈ S} η ρ_S(i) 𝔢(xᵢ).

The proof applies `source_coeff` at the throughput ∑_e b(e). The zero
node gives z^|S| times the previous coefficient. The letter xᵢ gives
the outgoing product evaluated at xᵢ with factor η ρ_S(i). The sum
includes both the idle and the active assignments. -/
theorem rowValue_sum {x : ι → QQt} (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (S : Finset ι) (hP : P v = source z x S) (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1)
    (ht : ∀ e ∈ B, t e ≠ v) (hd : d v = 0) (hm : ∀ j, d j ≤ m) :
    (∑ b ∈ box B m, rowValue t Q P v d b B) =
      z ^ S.card * extract P d + ∑ i ∈ S, eta * residue z x S i * emit t B Q P d (x i) := by
  have h0 : coeff 0 (P v) = 1 := by
    rw [hP, coeff_zero_eq_constantCoeff_apply, source, map_prod]
    exact prod_eq_one fun i _ => by rw [← coeff_zero_eq_constantCoeff_apply, omega_coeff]; simp
  conv_rhs => lhs; rhs; rw [← emit_zero hQ P t d]
  simp only [emit_eq Q P t B hm, mul_sum]
  rw [sum_comm (s := S), ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have he : rowValue t Q P v d b B = weight Q B b *
      (coeff (∑ e, b e) (P v) * debit (incoming t b) (extract P) d) := by
    unfold rowValue debit
    split
    · rw [extract_earlier hd h0 (incoming_zero hb ht)]
    · simp only [mul_zero]
  rw [he, hP, source_coeff z hx hn, add_mul, mul_add, sum_mul, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by rw [eta]; ring

omit [DecidableEq E] in
/-- If every outgoing series has constant term 1, the zero assignment has
θ(0) = [T^d] P. This is the term removed when the vertex is
required to be active. -/
theorem rowValue_zero (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (P : V → PowerSeries QQt)
    (v : V) (d : V → ℕ) (t : E → V) : rowValue t Q P v d 0 B = extract P d := by
  have he : incoming t 0 = 0 := by ext; simp [incoming]
  have hd : (0 : V → ℕ) ≤ d := fun i => Nat.zero_le _
  have hw : weight Q B 0 = 1 := prod_eq_one fun e h => hQ e h
  simp [rowValue, he, hd, earlier, hw]

/-- Elimination of an active vertex. Under the hypotheses of
`rowValue_sum`, the sum of θ(b) over the nonzero assignments b
is

    (z^|S| − 1) [T^d] P + ∑_{i ∈ S} η ρ_S(i) 𝔢(xᵢ).

The subtracted term is the full previous coefficient, including the
contributions of the other vertices. -/
theorem rowValue_active {x : ι → QQt} (hx : Function.Injective x) (hn : ∀ i, x i ≠ 0)
    (S : Finset ι) (hP : P v = source z x S) (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1)
    (ht : ∀ e ∈ B, t e ≠ v) (hd : d v = 0) (hm : ∀ j, d j ≤ m) :
    (∑ b ∈ (box B m).erase 0, rowValue t Q P v d b B) =
      (z ^ S.card - 1) * extract P d + ∑ i ∈ S, eta * residue z x S i * emit t B Q P d (x i) := by
  have hz : (0 : E → ℕ) ∈ box B m := mem_box.mpr (by simp)
  have hh := rowValue_sum hx hn S hP hQ ht hd hm
  rw [← add_sum_erase _ _ hz, rowValue_zero hQ] at hh
  linear_combination hh
end MacdonaldFlow.Kernel
