import StanleyConj.GenKTT
import StanleyConj.GenKTTSpecialization
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Eventual vanishing of iterated derivatives on finite jets

Let `H` be a polynomial field on the chart of `T` that preserves horizontal weight and lowers
vertical weight by one, as the field of `GenKTTSeparatingField` does. We prove that the sufficiently
high iterated derivatives of a polynomial along `H` lie in any given power of the ideal of every
horizontally fixed point. This is the hypothesis under which `GenKTTJetExp` defines the exponential
of the field on jets ("Transport of the scheme cone" in `notes/geometric_ktt/geometric_ktt.md`).

The proof uses weights only. A chart coordinate of negative vertical weight has nonzero horizontal
weight, so it vanishes at every horizontally fixed point. A monomial of sufficiently negative
vertical weight has many such factors. No analytic flow is used.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T : Triple} {H : T.V → MvPolynomial T.V ℂ}

/-- Suppose that each component of the field has the weight of its coordinate minus one vertical
unit. Then differentiation along the field lowers the weight of a homogeneous polynomial by one
vertical unit. -/
theorem along_weight (hH : ∀ i, (H i).IsWeightedHomogeneous T.w
    (T.w i - Finsupp.single .e2 1)) {f : MvPolynomial T.V ℂ} {u : TBasis →₀ ℤ}
    (hf : f.IsWeightedHomogeneous T.w u) :
    (Flow.along H f).IsWeightedHomogeneous T.w (u - Finsupp.single .e2 1) := by
  unfold Flow.along
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  have hd := hf.pderiv (i := i) (sub_add_cancel u (T.w i))
  have he : u - T.w i + (T.w i - Finsupp.single .e2 1) = u - Finsupp.single .e2 1 := by
    abel
  exact he ▸ hd.mul (hH i)

/-- Under the same hypothesis on the field, the `n`-th iterated derivative of a homogeneous
polynomial has the same horizontal weight, and its vertical weight is lower by `n`. -/
theorem along_iterate_weight (hH : ∀ i, (H i).IsWeightedHomogeneous T.w
    (T.w i - Finsupp.single .e2 1)) {f : MvPolynomial T.V ℂ} {u : TBasis →₀ ℤ}
    (hf : f.IsWeightedHomogeneous T.w u) (n : ℕ) :
    ((Flow.along H)^[n] f).IsWeightedHomogeneous T.w (u - n • Finsupp.single .e2 1) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← sub_sub]
    exact along_weight hH ih

/-- A uniform upper bound for the increase of vertical weight when removing
one variable from any monomial of the chart. -/
private def verticalBound (T : Triple) : ℤ :=
  ∑ i : T.V, |T.w i .e2|

/-- Negative vertical weight forces a factor of negative vertical weight. -/
private theorem negative_factor {d : T.V →₀ ℕ}
    (hd : Finsupp.weight T.w d .e2 < 0) :
    ∃ i, d i ≠ 0 ∧ T.w i .e2 < 0 := by
  by_contra! h
  apply hd.not_ge
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [Finsupp.nsmul_apply, nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (h i (Finsupp.mem_support_iff.mp hi))

/-- Each negative vertical variable has nonzero horizontal weight, so it
vanishes at every horizontally fixed triple. -/
private theorem negative_mem {i : T.V} (hi : T.w i .e2 < 0)
    {z : T.V → ℂ} (hz : XFixedTriple z) :
    X i ∈ WGA.ptIdeal z := by
  rw [WGA.mem_ptIdeal, eval_X]
  apply hz
  intro h
  apply hi.not_ge
  rcases i with i | i | i <;> exact (chart_vertical_positive i h).le

/-- A monomial of sufficiently negative vertical weight vanishes to order
at least `m` at all horizontally fixed points. Removing a factor reduces the
required order by one and increases the weight by at most `verticalBound T`. -/
private theorem monomial_mem_jet (m : ℕ) (d : T.V →₀ ℕ) (a : ℂ)
    (hd : Finsupp.weight T.w d .e2 < -((m : ℤ) * verticalBound T))
    {z : T.V → ℂ} (hz : XFixedTriple z) :
    monomial d a ∈ (WGA.ptIdeal z) ^ m := by
  induction m generalizing d with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih =>
    have hb : 0 ≤ verticalBound T := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨i, hi, hv⟩ := negative_factor
      (hd.trans_le (neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) hb)))
    have hbound : -(T.w i .e2) ≤ verticalBound T :=
      (neg_le_abs _).trans (Finset.single_le_sum (f := fun j => |T.w j .e2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have he := DFunLike.congr_fun (Finsupp.weight_sub_single_add (w := T.w) hi) .e2
    rw [Finsupp.add_apply] at he
    rw [Nat.cast_succ, add_mul, one_mul] at hd
    rw [← Finsupp.sub_add_single_one_cancel hi, monomial_add_single, pow_one, pow_succ]
    exact Ideal.mul_mem_mul (ih _ (by omega)) (negative_mem hv hz)

/-- A homogeneous polynomial whose vertical weight is below the monomial
bound represents zero modulo the `m`-th power of every fixed point ideal. -/
private theorem homogeneous_mem_jet {f : MvPolynomial T.V ℂ} {u : TBasis →₀ ℤ}
    (hf : f.IsWeightedHomogeneous T.w u) {m : ℕ}
    (hu : u .e2 < -((m : ℤ) * verticalBound T)) {z : T.V → ℂ} (hz : XFixedTriple z) :
    f ∈ (WGA.ptIdeal z) ^ m := by
  rw [f.as_sum]
  refine Ideal.sum_mem _ fun d hd => monomial_mem_jet m d _ ?_ hz
  rwa [hf (mem_support_iff.mp hd)]

/-- After enough iterations on a fixed homogeneous polynomial, all later
derivatives vanish to the prescribed order uniformly on the fixed locus. -/
private theorem homogeneous_jet_nilpotent (hH : ∀ i, (H i).IsWeightedHomogeneous T.w
    (T.w i - Finsupp.single .e2 1)) {f : MvPolynomial T.V ℂ} {u : TBasis →₀ ℤ}
    (hf : f.IsWeightedHomogeneous T.w u) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : T.V → ℂ, XFixedTriple z →
      (Flow.along H)^[n] f ∈ (WGA.ptIdeal z) ^ m := by
  refine ⟨(u .e2 + (m : ℤ) * verticalBound T).toNat + 1, fun n hn z hz => ?_⟩
  refine homogeneous_mem_jet (along_iterate_weight hH hf n) ?_ hz
  rw [Finsupp.sub_apply, Finsupp.nsmul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one]
  omega

/-- Iterated differentiation along the polynomial field is additive. -/
private theorem iterate_along_add (H : T.V → MvPolynomial T.V ℂ)
    (f g : MvPolynomial T.V ℂ) (n : ℕ) :
    (Flow.along H)^[n] (f + g) = (Flow.along H)^[n] f + (Flow.along H)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Flow.along_add]

/-- **Vanishing of high derivatives on jets.** Suppose that the field preserves horizontal weight
and lowers vertical weight by one. For every polynomial `f` and every order `m` there is a cutoff
`N` such that every iterated derivative of `f` of order at least `N` lies in the `m`-th power of the
ideal of every horizontally fixed point `z`. The cutoff does not depend on `z`, and `z` need not lie
on the union. -/
theorem along_jet_nilpotent (hH : ∀ i, (H i).IsWeightedHomogeneous T.w
    (T.w i - Finsupp.single .e2 1)) (f : MvPolynomial T.V ℂ) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : T.V → ℂ, XFixedTriple z →
      (Flow.along H)^[n] f ∈ (WGA.ptIdeal z) ^ m := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    exact homogeneous_jet_nilpotent hH (isWeightedHomogeneous_monomial T.w d a rfl) m
  | add f g hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨M, hM⟩ := hg
    refine ⟨max N M, fun n hn z hz => ?_⟩
    rw [iterate_along_add]
    exact Ideal.add_mem _ (hN n (le_of_max_le_left hn) z hz) (hM n (le_of_max_le_right hn) z hz)

end UnionCorr.KTT
