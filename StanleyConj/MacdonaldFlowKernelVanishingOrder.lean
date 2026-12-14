import StanleyConj.MacdonaldFlowKernelSink

/-!
# Order of vanishing along the samples u^m

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 3 imposes the return-table cuts on the
edge sum without changing its value. To test one cut, the letters of a
set of sources are multiplied by a common parameter, and the order of
vanishing of the shift sum at zero is bounded from below. This module
defines that order using only the sample points u^m, m ∈ ℕ, at which
the scaled alphabets stay regular. It proves that the terms of a
finite monomial sum below the order cancel in each degree.

## Notation

Work in ℚ(q,t) with u := t⁻¹. A function f : ℕ → ℚ(q,t) is regarded as
the values f(m) of an expression at the points u^m. It has order at
least d (`HasOrderAtLeast`) if there are polynomials P and Q over
ℚ(q,t) with Q(0) ≠ 0 and

    Q(u^m) f(m) = (u^m)^d P(u^m)   for every m ∈ ℕ.

## Main results

* `MacdonaldFlow.Kernel.HasOrderAtLeast.vanishing`: if the samples of a
  polynomial p have order at least d, its coefficients in degrees below
  d vanish.
* `MacdonaldFlow.Kernel.HasOrderAtLeast.restrict`: if
  m ↦ ∑_{i ∈ S} (u^m)^(rᵢ) cᵢ has order at least d, then
  ∑_{i ∈ S, d ≤ rᵢ} cᵢ = ∑_{i ∈ S} cᵢ. Terms of exponent below d may be
  nonzero individually, but their sum in each degree is zero.

## Sources

The scaling argument in Lean is step 3 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. A written proof of the corresponding support
bound, which scales by a variable tending to infinity, is in the note
`bdd_triple_kernel.md`, §3, subsection “Proof of the support bound”, on
the unpushed branch `codex/bdd-circular-lattice` (commit `f8eca6e`).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Polynomial

/-- The sampled function f has order at least d at zero. There must be
polynomials P and Q over ℚ(q,t) with Q(0) ≠ 0 such that
Q(u^m) f(m) = (u^m)^d P(u^m) for every m ∈ ℕ. The definition uses only
these cleared equalities. It requires no analytic convergence and holds
for the zero function for every d. -/
def HasOrderAtLeast (d : ℕ) (f : ℕ → QQt) : Prop :=
  ∃ p q : Polynomial QQt, q.eval 0 ≠ 0 ∧
    ∀ m, q.eval (u^m) * f m = (u^m)^d * p.eval (u^m)

namespace HasOrderAtLeast

variable {d k : ℕ} {f g : ℕ → QQt}

/-- The zero function has order at least d for every d. -/
theorem zero (d : ℕ) : HasOrderAtLeast d (fun _ => 0) :=
  ⟨0,1,by simp,by simp⟩

/-- The function m ↦ (u^m)^d x has order at least d. -/
theorem monomial (d : ℕ) (x : QQt) : HasOrderAtLeast d (fun m => (u^m)^d * x) :=
  ⟨C x,1,by simp,by simp⟩

/-- A constant function has order at least 0. -/
theorem const (x : QQt) : HasOrderAtLeast 0 (fun _ => x) := by
  simpa only [pow_zero, one_mul] using monomial 0 x

/-- Order at least d implies order at least k for every k ≤ d. -/
theorem mono (hf : HasOrderAtLeast d f) (hk : k ≤ d) : HasOrderAtLeast k f := by
  obtain ⟨p,q,hq,he⟩ := hf
  refine ⟨X^(d-k)*p,q,hq, fun m => ?_⟩
  rw [he, eval_mul, eval_pow, eval_X, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

/-- Orders add under multiplication. If f has order at least d and g has
order at least k, then m ↦ f(m) g(m) has order at least d + k. -/
theorem mul (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast k g) :
    HasOrderAtLeast (d+k) (fun m => f m * g m) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨a,b,hb,hg⟩ := hg
  refine ⟨p*a,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,fun m => ?_⟩
  rw [eval_mul, mul_mul_mul_comm, hf, hg, pow_add, eval_mul, mul_mul_mul_comm]

/-- If f and g both have order at least d, so does m ↦ f(m) + g(m). -/
theorem add (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast d g) :
    HasOrderAtLeast d (fun m => f m + g m) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨a,b,hb,hg⟩ := hg
  refine ⟨p*b + a*q,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,fun m => ?_⟩
  simp only [eval_mul, eval_add]
  linear_combination b.eval (u^m) * hf m + q.eval (u^m) * hg m

/-- A finite sum of functions of order at least d has order at least d. -/
theorem sum {α : Type*} (A : Finset α) (f : α → ℕ → QQt)
    (h : ∀ i ∈ A, HasOrderAtLeast d (f i)) : HasOrderAtLeast d (fun m => ∑ i ∈ A, f i m) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero d
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A finite product of functions fᵢ of orders at least kᵢ has order at
least ∑ kᵢ. -/
theorem prod {α : Type*} (A : Finset α) (k : α → ℕ) (f : α → ℕ → QQt)
    (h : ∀ i ∈ A, HasOrderAtLeast (k i) (f i)) :
    HasOrderAtLeast (∑ i ∈ A, k i) (fun m => ∏ i ∈ A, f i m) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact const 1
  | @insert a A ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- If the samples m ↦ p(u^m) of a polynomial p have order at least d, then
the coefficient of p in every degree k < d is zero. The infinitely many
distinct points u^m turn the cleared equalities into a polynomial
identity Q p = X^d P with Q(0) ≠ 0, where X is the polynomial variable.
Then Q is coprime to X^d, so X^d divides p. -/
theorem vanishing {p : Polynomial QQt} (hf : HasOrderAtLeast d (fun m => p.eval (u^m)))
    (hk : k < d) : p.coeff k = 0 := by
  obtain ⟨a,q,hq,he⟩ := hf
  have hh : q*p = X^d*a := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective u_pow_injective).mono
    rintro _ ⟨m,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_X,he]
  have hn : ¬ X ∣ q := by
    rintro ⟨r,rfl⟩
    simp at hq
  have hd : X^d ∣ q*p := ⟨a,hh⟩
  have hc : IsCoprime (X^d) q := (irreducible_X.coprime_pow_of_not_dvd d hn).symm
  exact X_pow_dvd_iff.mp (hc.dvd_of_dvd_mul_left hd) k hk

/-- Let cᵢ ∈ ℚ(q,t) and rᵢ ∈ ℕ for i in a finite set S. If the sum
m ↦ ∑_{i ∈ S} (u^m)^(rᵢ) cᵢ has order at least d, then for every k < d
the coefficients cᵢ with rᵢ = k sum to zero. The individual
coefficients of exponent k need not vanish. -/
theorem fibre {α : Type*} (S : Finset α) (r : α → ℕ) (c : α → QQt)
    (h : HasOrderAtLeast d (fun m => ∑ i ∈ S, (u^m)^(r i) * c i)) (hk : k < d) :
    ∑ i ∈ S with r i = k, c i = 0 := by
  let p : Polynomial QQt := ∑ i ∈ S, C (c i) * X ^ r i
  have hh : HasOrderAtLeast d (fun m => p.eval (u^m)) := by
    simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_comm] using h
  have hz := vanishing hh hk
  simpa only [p, finsetSum_coeff, coeff_C_mul_X_pow, sum_filter, eq_comm] using hz

/-- Under the hypothesis of `fibre`, discarding the terms with rᵢ < d does
not change the sum: ∑_{i ∈ S, d ≤ rᵢ} cᵢ = ∑_{i ∈ S} cᵢ. -/
theorem restrict {α : Type*} (S : Finset α) (r : α → ℕ) (c : α → QQt)
    (h : HasOrderAtLeast d (fun m => ∑ i ∈ S, (u^m)^(r i) * c i)) :
    ∑ i ∈ S with d ≤ r i, c i = ∑ i ∈ S, c i := by
  have hz : ∑ i ∈ S with ¬ d ≤ r i, c i = 0 := by
    rw [← sum_fiberwise_of_maps_to (g := r) (t := range d)
      (fun i hi => mem_range.mpr (not_le.mp (mem_filter.mp hi).2))]
    refine sum_eq_zero fun k hk => ?_
    rw [filter_filter]
    have he : ∀ i, (¬ d ≤ r i) ∧ r i = k ↔ r i = k := by
      intro i
      have := mem_range.mp hk
      omega
    simp only [he]
    exact fibre S r c h (mem_range.mp hk)
  simpa only [hz, add_zero] using sum_filter_add_sum_filter_not S (fun i => d ≤ r i) c

end HasOrderAtLeast
end MacdonaldFlow.Kernel
