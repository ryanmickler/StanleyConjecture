import StanleyConj.MacdonaldFlowKernelGraph

/-!
# The finite clearing product at each sink

The physical alphabet is regular under arbitrary shifts. At each sink
the boundary series cancel the consumed levels of the direct product.
The resulting coefficient is a finite sum over binary labels in one
row of the lattice diagram. See `f8eca6e:notes/bdd_triple_kernel.md`,
§§2–3, (6), and `fd31fdf:notes/bdd_kernel_flows.md`, §1.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n s : ℕ}

/-- Inversion of t gives a nonzero shift parameter. -/
theorem u_ne : u ≠ 0 := inv_ne_zero macT_ne_zero

/-- Distinct powers of the shift parameter give distinct points. -/
theorem u_pow_injective : Function.Injective (fun k : ℕ => u ^ k) := by
  intro k l h
  change macT⁻¹ ^ k = macT⁻¹ ^ l at h
  rw [inv_pow, inv_pow, inv_inj] at h
  by_contra he
  apply MacPieri.qt_zpow_ne_one (A := 0) (B := (k:ℤ) - l) (by omega)
  rw [zpow_zero, one_mul, zpow_sub₀ macT_ne_zero, zpow_natCast, zpow_natCast,
    h, div_self (pow_ne_zero _ macT_ne_zero)]

/-- The column exponent of q distinguishes the physical nodes after
any shifts in the t-coordinate. -/
theorem regular_Xnode (ν lam : YoungDiagram) : Regular (Xnode ν lam) := by
  constructor
  · intro a i j he
    have hn (l) : nodes (Xnode ν lam) a l =
        macT ^ ((lam.colLen (column ν lam l) : ℤ) - a l) / macQ ^ column ν lam l := by
      rw [nodes, Xnode, u, inv_pow, zpow_sub₀ macT_ne_zero, zpow_natCast, zpow_natCast]
      ring
    rw [hn,hn] at he
    by_contra h
    have hg : column ν lam i ≠ column ν lam j := (column ν lam).injective.ne h
    apply MacPieri.qt_zpow_ne_one (A := (column ν lam j:ℤ) - column ν lam i)
      (B := ((lam.colLen (column ν lam i):ℤ) - a i) - ((lam.colLen (column ν lam j):ℤ) - a j))
      (Or.inl (by omega))
    rw [zpow_sub₀ macQ_ne_zero,zpow_natCast,zpow_natCast,zpow_sub₀ macT_ne_zero]
    rw [div_eq_div_iff (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macQ_ne_zero)] at he
    rw [div_mul_div_comm, mul_comm, he, mul_comm, div_self]
    exact mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (zpow_ne_zero _ macT_ne_zero)
  · intro a i
    exact mul_ne_zero (pow_ne_zero _ u_ne)
      (div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero))

/-- The linear coefficient at a direct level after all requested
shifts. A level below the shift changes its parameter by 1/β. -/
def slot (x : Fin n → QQt) (a : Fin n → ℕ) (e : Fin n × Fin s) : QQt :=
  if e.2.val < a e.1 then z * (u ^ e.2.val * x e.1) else u ^ e.2.val * x e.1

/-- Split a column product at its current shift. -/
theorem split_slot {a : Fin n → ℕ} {i : Fin n} (hi : a i ≤ s) (x : Fin n → QQt)
    {M : Type*} [CommMonoid M] (F : QQt → M) :
    (∏ p : Fin s, F (slot x a (i,p))) =
      (∏ p ∈ range (a i), F (z * (u^p * x i))) *
        ∏ p ∈ Ico (a i) s, F (u^p * x i) := by
  let g (p : ℕ) := F (if p < a i then z*(u^p*x i) else u^p*x i)
  change (∏ p : Fin s, g p.val) = _
  rw [Fin.prod_univ_eq_prod_range g, ← prod_range_mul_prod_Ico g hi]
  congr 1
  · exact prod_congr rfl fun p hp => by simp only [g, ite_eq_left (mem_range.mp hp)]
  · exact prod_congr rfl fun p hp => by simp only [g, ite_eq_right (not_lt.mpr (mem_Ico.mp hp).1)]

/-- Each selected level cancels its own linear denominator. No
singular physical evaluation or division is used. -/
theorem sink_eq {a : Fin n → ℕ} (ha : ∀ i, a i ≤ s) (x : Fin n → QQt) :
    sink x s a = ∏ p : Fin n × Fin s, binomSeries (slot x a p) := by
  rw [sink, ← prod_mul_distrib, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [split_slot (ha i), Fin.prod_univ_eq_prod_range (fun p => binomSeries (u^p * x i)),
    ← prod_range_mul_prod_Ico _ (ha i), mul_right_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  rw [mul_comm, binomSeries, omega_mul]
  rfl

/-- The binary subset expansion at fixed sink demand d. -/
theorem sink_coeff {a : Fin n → ℕ} (ha : ∀ i, a i ≤ s) (x : Fin n → QQt) (d : ℕ) :
    coeff d (sink x s a) =
      ∑ I ∈ (univ : Finset (Fin n × Fin s)).powersetCard d, ∏ e ∈ I, -(slot x a e) := by
  have h : ∀ y : QQt, binomSeries y = 1 + C (-y) * X := by
    intro y
    rw [binomSeries, map_neg, neg_mul, sub_eq_add_neg]
  rw [sink_eq ha]
  simp only [h]
  rw [prod_one_add,map_sum,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Substituting the sink variable in a fully cleared column gives
the two intervals in the polynomial formula (6). -/
theorem slot_evaluation {a : Fin n → ℕ} {i : Fin n} (hi : a i ≤ s) (x : Fin n → QQt) (y : QQt) :
    (∏ p : Fin s, (1 - slot x a (i,p)*y)) = clearedBox s (a i) (y*x i) := by
  rw [split_slot hi x (fun v => 1 - v*y), clearedBox]
  have hz : z = beta⁻¹ := by rw [beta,inv_div,z]
  congr 1
  · exact prod_congr rfl fun p _ => by rw [hz, div_eq_mul_inv]; ring
  · exact prod_congr rfl fun p _ => by ring

/-- All degrees in one cleared sink product occur between 0 and ns.
Summing its coefficients recovers the product of cleared boxes. -/
theorem sink_evaluation {a : Fin n → ℕ} (ha : ∀ i, a i ≤ s) (x : Fin n → QQt) (y : QQt) :
    (∑ d ∈ range (n*s+1), coeff d (sink x s a) * y ^ d) =
      ∏ j, clearedBox s (a j) (y*x j) := by
  let E := (univ : Finset (Fin n × Fin s))
  calc
    _ = ∑ I ∈ E.powerset, ∏ e ∈ I, -(slot x a e)*y := by
      have hc : E.card = n*s := by simp [E]
      rw [← hc, sum_powerset]
      refine sum_congr rfl fun d _ => ?_
      rw [sink_coeff ha, sum_mul]
      refine sum_congr rfl fun I hI => ?_
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hI).2]
    _ = ∏ e ∈ E, (1 + -(slot x a e)*y) := (prod_one_add E).symm
    _ = _ := by
      unfold E
      rw [Fintype.prod_prod_type]
      simp only [neg_mul, ← sub_eq_add_neg]
      exact prod_congr rfl fun j _ => slot_evaluation (ha j) x y
end MacdonaldFlow.Kernel
