import StanleyConj.MacdonaldFlowKernelElimination

/-!
# The cleared sink series and the physical source letters

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module supplies two inputs. It shows that
the physical source letters form a regular alphabet, so steps 1 and 2
apply at the physical nodes. It also computes the series at a sink
after a shift vector a: each selected level cancels the linear factor
of its direct edge, and the coefficients are sums over sets of
occupied direct levels. Evaluated at a sink letter, the series gives
the factors of the cleared kernel (6) of the source note. Step 3 uses
the coefficients and step 4 the evaluation.

## Notation

Work in ℚ(q,t) with z := t/q, u := t⁻¹ and β := q/t = z⁻¹. For a
growing column of λ/ν with zero-based physical column index b and
height L in λ, the physical source letter is X := t^L q^(−b)
(`MacdonaldFlow.Xnode`). Let x be an alphabet of n source letters. The
series 𝔰_a at a sink after the shift vector a (`sink`) is that of
`MacdonaldFlowKernelState`, and a ≤ s means aᵢ ≤ s for every i. The
linear coefficient of the direct level p of source j after the shift a
is

    ξ_{j,p} := z u^p xⱼ if p < aⱼ,   u^p xⱼ if p ≥ aⱼ   (`slot`).

The cleared box factor (`MacdonaldFlow.clearedBox`), the factor of the
cleared kernel at one lattice box, is

    Γ_s(a, v) := ∏_{p<a} (1 − u^p v/β) · ∏_{a≤p<s} (1 − u^p v).

## Main results

* `MacdonaldFlow.Kernel.regular_Xnode`: the physical source letters are
  regular for every pair of diagrams ν, λ.
* `MacdonaldFlow.Kernel.sink_coeff`: for a shift vector a ≤ s, the
  coefficient of T^d in 𝔰_a is the sum over d-element sets I of
  pairs (j, p) of ∏_{(j,p) ∈ I} (−ξ_{j,p}).
* `MacdonaldFlow.Kernel.sink_evaluation`: for a ≤ s and every y,
  ∑_{d=0}^{ns} [T^d] 𝔰_a y^d = ∏ⱼ Γ_s(aⱼ, y xⱼ).

## Sources

The direct edges and the clearing factor ∏_{i,j} ∏_{p<s} (1 − u^p Zᵢ Xⱼ)
are described in
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §3,
and the physical nodes in §2 of the same note. The cleared kernel (6)
is in the note `bdd_triple_kernel.md`, §3, subsection “Proof of the
support bound”, on the unpushed branch `codex/bdd-circular-lattice`
(commit `f8eca6e`). The direct edges implementing the clearing are in
the note `bdd_kernel_flows.md`, §1, subsection “Clearing and the
pairing”, on the same branch (commit `fd31fdf`).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {n s : ℕ}

/-- The parameter u = t⁻¹ is nonzero. -/
theorem u_ne : u ≠ 0 := inv_ne_zero macT_ne_zero

/-- The powers u^k for k ∈ ℕ are pairwise distinct. -/
theorem u_pow_injective : Function.Injective (fun k : ℕ => u ^ k) := by
  intro k l h
  change macT⁻¹ ^ k = macT⁻¹ ^ l at h
  rw [inv_pow, inv_pow, inv_inj] at h
  by_contra he
  apply MacPieri.qt_zpow_ne_one (A := 0) (B := (k:ℤ) - l) (by omega)
  rw [zpow_zero, one_mul, zpow_sub₀ macT_ne_zero, zpow_natCast, zpow_natCast,
    h, div_self (pow_ne_zero _ macT_ne_zero)]

/-- The physical source letters are regular for all diagrams ν and λ. After
any shift vector a, the letter of column j is t^(Lⱼ − aⱼ) q^(−bⱼ), where
bⱼ is its zero-based physical column index and Lⱼ its height in λ.
Distinct growing columns have distinct q-exponents, so the shifted
letters are pairwise distinct, and none of them is zero. -/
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

/-- The linear coefficient ξ_{j,p} of the direct level p of source j after
the shift vector a: z u^p xⱼ if p < aⱼ, and u^p xⱼ otherwise. A level below
the shift has its coefficient multiplied by z = 1/β. -/
def slot (x : Fin n → QQt) (a : Fin n → ℕ) (e : Fin n × Fin s) : QQt :=
  if e.2.val < a e.1 then z * (u ^ e.2.val * x e.1) else u ^ e.2.val * x e.1

/-- For aᵢ ≤ s, a product over the s levels of source i splits at the shift:
∏_{p<s} F(ξ_{i,p}) = ∏_{p<aᵢ} F(z u^p xᵢ) · ∏_{aᵢ≤p<s} F(u^p xᵢ). -/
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

/-- For a shift vector with aᵢ ≤ s for all i, the sink series is

    𝔰_a = ∏_{(j, p)} (1 − ξ_{j,p} T).

Each selected level cancels the linear factor of its direct edge, since
(1 − u^p xⱼ T) Ω_z(u^p xⱼ T) = 1 − z u^p xⱼ T. No division and no
evaluation at a singular point is used. -/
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

/-- Binary expansion of the sink series. For a shift vector with aᵢ ≤ s for
all i, the coefficient of T^d in 𝔰_a is

    ∑_{I ⊆ {0, …, n−1} × {0, …, s−1}, |I| = d} ∏_{(j,p) ∈ I} (−ξ_{j,p}).

Each term is a set of occupied direct levels at the sink. -/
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

/-- For aᵢ ≤ s, substituting y for the sink variable in the product over the
levels of source i gives the factor of one lattice box:
∏_{p<s} (1 − ξ_{i,p} y) = Γ_s(aᵢ, y xᵢ). -/
theorem slot_evaluation {a : Fin n → ℕ} {i : Fin n} (hi : a i ≤ s) (x : Fin n → QQt) (y : QQt) :
    (∏ p : Fin s, (1 - slot x a (i,p)*y)) = clearedBox s (a i) (y*x i) := by
  rw [split_slot hi x (fun v => 1 - v*y), clearedBox]
  have hz : z = beta⁻¹ := by rw [beta,inv_div,z]
  congr 1
  · exact prod_congr rfl fun p _ => by rw [hz, div_eq_mul_inv]; ring
  · exact prod_congr rfl fun p _ => by ring

/-- Evaluation of a sink series. For a shift vector with aᵢ ≤ s for all i
and every y,

    ∑_{d=0}^{ns} [T^d] 𝔰_a y^d = ∏ⱼ Γ_s(aⱼ, y xⱼ).

By `sink_eq` the sink series is a product of ns linear factors, so the
sum includes all its nonzero coefficients.

With y a sink letter Zᵢ, the right side is the product of the factors
of the cleared kernel (6) of the source note at the lattice boxes (i, j). -/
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
