import StanleyConj.MacdonaldFlowKernelSink

/-!
# An algebraic test for the return-table inequalities

Scale a subset of the source variables by one parameter. We test
only at the distinct powers of u, where the shifted nodes are regular.
A denominator nonzero at the origin bounds the lowest power occurring
in a finite sum. This proves the needed cancellation without imposing
any analytic notion of convergence. See `f8eca6e:notes/bdd_triple_kernel.md`,
§3, proof of the support bound.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Polynomial

/-- A lower bound d on the order at zero of a sampled rational expression.
There must be polynomials p and q with q(0) ≠ 0 such that multiplying
f(m) by q(u^m) gives (u^m)^d p(u^m) for every m. The definition uses
cleared equalities. It requires no analytic convergence and applies
also to an identically zero expression. -/
def AtLeast (d : ℕ) (f : ℕ → QQt) : Prop :=
  ∃ p q : Polynomial QQt, q.eval 0 ≠ 0 ∧
    ∀ m, q.eval (u^m) * f m = (u^m)^d * p.eval (u^m)

namespace AtLeast

variable {d k : ℕ} {f g : ℕ → QQt}

/-- The zero function satisfies every lower bound. -/
theorem zero (d : ℕ) : AtLeast d (fun _ => 0) :=
  ⟨0,1,by simp,by simp⟩

/-- The d-th power of the parameter times a scalar has bound d. -/
theorem monomial (d : ℕ) (x : QQt) : AtLeast d (fun m => (u^m)^d * x) :=
  ⟨C x,1,by simp,by simp⟩

/-- Constant coefficients have bound zero. -/
theorem const (x : QQt) : AtLeast 0 (fun _ => x) := by
  simpa only [pow_zero, one_mul] using monomial 0 x

/-- Lowering the bound preserves the property. -/
theorem mono (hf : AtLeast d f) (hk : k ≤ d) : AtLeast k f := by
  obtain ⟨p,q,hq,he⟩ := hf
  refine ⟨X^(d-k)*p,q,hq, fun m => ?_⟩
  rw [he, eval_mul, eval_pow, eval_X, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

/-- Lower bounds add under multiplication. -/
theorem mul (hf : AtLeast d f) (hg : AtLeast k g) :
    AtLeast (d+k) (fun m => f m * g m) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨a,b,hb,hg⟩ := hg
  refine ⟨p*a,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,fun m => ?_⟩
  rw [eval_mul, mul_mul_mul_comm, hf, hg, pow_add, eval_mul, mul_mul_mul_comm]

/-- A shared lower bound is preserved by addition. -/
theorem add (hf : AtLeast d f) (hg : AtLeast d g) :
    AtLeast d (fun m => f m + g m) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨a,b,hb,hg⟩ := hg
  refine ⟨p*b + a*q,q*b,by rw [eval_mul]; exact mul_ne_zero hq hb,fun m => ?_⟩
  simp only [eval_mul, eval_add]
  linear_combination b.eval (u^m) * hf m + q.eval (u^m) * hg m

/-- A finite sum inherits any common bound on its summands. -/
theorem sum {α : Type*} (A : Finset α) (f : α → ℕ → QQt)
    (h : ∀ i ∈ A, AtLeast d (f i)) : AtLeast d (fun m => ∑ i ∈ A, f i m) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero d
  | @insert a A ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Add the bounds of all factors in a finite product. -/
theorem prod {α : Type*} (A : Finset α) (k : α → ℕ) (f : α → ℕ → QQt)
    (h : ∀ i ∈ A, AtLeast (k i) (f i)) :
    AtLeast (∑ i ∈ A, k i) (fun m => ∏ i ∈ A, f i m) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact const 1
  | @insert a A ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- If the sampled values of p have order at least d, every coefficient
of p in degree k < d vanishes. The infinitely many distinct powers
u^m promote the cleared equalities to a polynomial identity. Since
the clearing denominator has nonzero constant term it is coprime to
X^d, so X^d divides p. -/
theorem vanishing {p : Polynomial QQt} (hf : AtLeast d (fun m => p.eval (u^m)))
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

/-- In a finite sum of monomials satisfying the order bound d, the
coefficients with common exponent k < d sum to zero. This is a
cancellation within a degree. It allows individual summands of
that degree to be nonzero. -/
theorem fibre {α : Type*} (S : Finset α) (r : α → ℕ) (c : α → QQt)
    (h : AtLeast d (fun m => ∑ i ∈ S, (u^m)^(r i) * c i)) (hk : k < d) :
    ∑ i ∈ S with r i = k, c i = 0 := by
  let p : Polynomial QQt := ∑ i ∈ S, C (c i) * X ^ r i
  have hh : AtLeast d (fun m => p.eval (u^m)) := by
    simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_comm] using h
  have hz := vanishing hh hk
  simpa only [p, finsetSum_coeff, coeff_C_mul_X_pow, sum_filter, eq_comm] using hz

/-- Imposing a lower cut on a finite sum preserves its value. -/
theorem restrict {α : Type*} (S : Finset α) (r : α → ℕ) (c : α → QQt)
    (h : AtLeast d (fun m => ∑ i ∈ S, (u^m)^(r i) * c i)) :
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

end AtLeast
end MacdonaldFlow.Kernel
