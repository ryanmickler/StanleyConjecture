import StanleyConj.MacdonaldFlowKernelPrefix

/-!
# Eliminating an intermediate vertex

The one-letter partial fractions on the incoming alphabet act on
all outgoing series by simultaneous rescaling. Conservation forces
the selected exponent to be the sum of the outgoing coordinates.
For an active vertex the assignment with all coordinates zero must
be subtracted once. These operations implement the constant terms of
`fd31fdf:notes/bdd_kernel_flows.md`, §2, on finite assignments.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq ι] {v : V} {m : ℕ} {d : V → ℕ} {B : Finset E} {t : E → V}
    {Q : E → PowerSeries QQt} {P : V → PowerSeries QQt}

omit [DecidableEq E] in
/-- Earlier demands separate out the coefficient at v when no final
demand is specified there and no new edge targets v. -/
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

/-- A rescaling at an intermediate node contributes the rescaling
parameter to the power of its total throughput. -/
theorem weight_rescale (Q : E → PowerSeries QQt) {b : E → ℕ} (hb : b ∈ box B m) (y : QQt) :
    weight (fun e => rescale y (Q e)) B b = weight Q B b * y ^ (∑ e, b e) := by
  have he : ∑ e ∈ B, b e = ∑ e, b e :=
    sum_subset (subset_univ _) fun e _ hn => (mem_box.mp hb).2 e hn
  simp only [weight, coeff_rescale, prod_mul_distrib, prod_pow_eq_pow_sum, he, mul_comm]

/-- The outgoing series after substituting a node value y. -/
def emit (t : E → V) (B : Finset E) (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (d : V → ℕ) (y : QQt) := extract (receive t (fun e => rescale y (Q e)) B P) d

/-- The moment of the outgoing row is the coefficient of the
rescaled product of all the series at its targets. -/
theorem emit_eq (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (t : E → V) (B : Finset E) (hm : ∀ j, d j ≤ m) (y : QQt) :
    emit t B Q P d y =
      ∑ b ∈ box B m, weight Q B b * y ^ (∑ e, b e) * debit (incoming t b) (extract P) d := by
  rw [emit, extract_receive _ _ _ _ hm]
  exact sum_congr rfl fun b hb => by rw [weight_rescale Q hb]

omit [Fintype E] [DecidableEq E] in
/-- The zero node inserts no new factors, since every unused edge
has constant coefficient one. -/
theorem emit_zero (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (P : V → PowerSeries QQt)
    (t : E → V) (d : V → ℕ) : emit t B Q P d 0 = extract P d := by
  have he (e) (he : e ∈ B) : rescale (0:QQt) (Q e) = 1 := by
    ext k
    rw [coeff_rescale, coeff_one]
    cases k <;> simp [hQ e he]
  apply congrArg (fun R => extract R d)
  funext j
  rw [receive, prod_eq_one (fun e h => he e (mem_filter.mp h).1), one_mul]

/-- The terms for one vertex prior to weighting its active count. -/
def rowValue (t : E → V) (Q : E → PowerSeries QQt) (P : V → PowerSeries QQt)
    (v : V) (d : V → ℕ) (b : E → ℕ) (B : Finset E) : QQt :=
  weight Q B b * if incoming t b ≤ d then extract P (earlier t v d b) else 0

/-- Eliminate one intermediate vertex v with no prescribed terminal
demand at v. The incoming product uses a set S of distinct nonzero
letters. Each outgoing series has constant term one and targets a
different vertex from v. When m bounds each requested exponent,
coefficient extraction only needs the finite box of outgoing degrees.

Apply `source_coeff` at the total throughput. The zero node gives
z^|S| times the old coefficient. Each i in S gives the outgoing
product evaluated at xᵢ, multiplied by η and its residue.
This sums idle and active choices together. -/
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
/-- If all outgoing coordinates vanish the vertex uses no incident
edge. This is the term subtracted when requiring positive throughput. -/
theorem rowValue_zero (hQ : ∀ e ∈ B, coeff 0 (Q e) = 1) (P : V → PowerSeries QQt)
    (v : V) (d : V → ℕ) (t : E → V) : rowValue t Q P v d 0 B = extract P d := by
  have he : incoming t 0 = 0 := by ext; simp [incoming]
  have hd : (0 : V → ℕ) ≤ d := fun i => Nat.zero_le _
  have hw : weight Q B 0 = 1 := prod_eq_one fun e h => hQ e h
  simp [rowValue, he, hd, earlier, hw]

/-- To require positive throughput, subtract the unique outgoing assignment
of total degree zero from the full row sum. Every outgoing edge has
constant coefficient one. The subtracted term is therefore the old
coefficient, including any contributions of the other vertices. -/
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
