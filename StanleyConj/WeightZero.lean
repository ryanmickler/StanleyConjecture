import StanleyConj.Inversion
import StanleyConj.Conjectures

/-!
# A Stanley diagram whose value is the Macdonald `g_T` has weight `0`

If the Macdonald coefficient `g_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` of a triple `T = (μ, ν; λ)` equals the
value `[D]` of a Stanley diagram `D` of `T` with Macdonald hooks, then the weight `wt(D)` is `0`
(`SymFun.weight_eq_zero_of_macPair_eq_value`). `MacStanleyC1.lean` uses this to show that the
Macdonald `c = 1` statement implies Stanley's Conjecture 8.5.

Let `ι` be a ring endomorphism of `ℚ(q,t)` with `ι q = q⁻¹` and `ι t = t⁻¹`, let
`T = (μ, ν; λ)` with `|μ| + |ν| = |λ|`, and let `κ_σ = (-1)^{|σ|} q^{-n(σ')} t^{-n(σ)-|σ|}` be
the factor of Macdonald VI (8.5) (`SymFun.macKappa`). `staircase.tex`, Lemma 2.5
(`wall_factorization_2.tex`, Lemma 2.11 in §2.4.1) states, with
`κ_T = (t/q)^{|λ|} κ_μ κ_ν κ_λ`:

* `SymFun.macPair_map_inversion`: `ι(g_T) = κ_T g_T`;
* `StanleyDiagram.value_macHook_map_inversion`: `ι([D]) = κ_T (t/q)^{-wt(D)} [D]` for every
  Stanley diagram `D` of `T`, with Macdonald hooks.

Every Macdonald hook is nonzero, so `[D] ≠ 0` (`SymFun.value_macHook_ne_zero`), and `t/q` is
not a root of unity in `ℚ(q,t)` (`SymFun.macT_div_macQ_zpow_eq_one`). Hence `g_T = [D]`
implies `wt(D) = 0` (`SymFun.weight_eq_zero_of_macPair_eq_value`).

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (8.5), p. 353:
  `J_λ(x; q⁻¹, t⁻¹) = κ_λ J_λ(x; q, t)`.
* `staircase.tex` (ours, unpublished), Lemma 2.5.
* `wall_factorization_2.tex` (ours, unpublished), Lemma 2.11.
-/

open MvPolynomial StanleyDiagram

noncomputable section

namespace SymFun

section homogeneity

variable {F : Type*} [Field F]

/-- A scalar multiple `c • f` of a symmetric function `f` homogeneous of degree `n` is
homogeneous of degree `n`. -/
theorem isHomogeneous_smul {f : SymFun F} {n : ℕ} (hf : IsHomogeneous f n) (c : F) :
    IsHomogeneous (c • f) n :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).1
    (Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hf))

/-- `J_λ` is homogeneous of degree `|λ|`. -/
theorem isHomogeneous_macJ {q t : F} {P : YoungDiagram → SymFun F} (hP : IsMacdonaldP q t P)
    (lam : YoungDiagram) : IsHomogeneous (macJ q t P lam) lam.size :=
  isHomogeneous_smul (IsOrthoTriangular.homogeneous hP lam) _

/-- `J_μ J_ν` is homogeneous of degree `|μ| + |ν|`. -/
theorem isHomogeneous_macJ_mul {q t : F} {P : YoungDiagram → SymFun F}
    (hP : IsMacdonaldP q t P) (μ ν : YoungDiagram) :
    IsHomogeneous (macJ q t P μ * macJ q t P ν) (μ.size + ν.size) :=
  IsWeightedHomogeneous.mul (isHomogeneous_macJ hP μ) (isHomogeneous_macJ hP ν)

/-- The Macdonald scalar product is linear in its first argument under scalars:
`⟨c f, g⟩_{q,t} = c ⟨f, g⟩_{q,t}`. -/
theorem macForm_smul_left (q t c : F) (f g : SymFun F) :
    macForm q t (c • f) g = c * macForm q t f g := by
  unfold macForm
  rw [diagForm_comm, diagForm_smul_right, diagForm_comm]

/-- The Macdonald scalar product is linear in its second argument under scalars:
`⟨f, c g⟩_{q,t} = c ⟨f, g⟩_{q,t}`. -/
theorem macForm_smul_right (q t c : F) (f g : SymFun F) :
    macForm q t f (c • g) = c * macForm q t f g :=
  diagForm_smul_right _ _ _ _

/-- `⟨J_μ J_ν, J_λ⟩_{q,t} = 0` when `|μ| + |ν| ≠ |λ|`. -/
theorem macPair_eq_zero_of_size_ne {q t : F} {P : YoungDiagram → SymFun F}
    (hP : IsMacdonaldP q t P) {μ ν lam : YoungDiagram} (hne : μ.size + ν.size ≠ lam.size) :
    macPair q t P μ ν lam = 0 :=
  diagForm_eq_zero_of_isHomogeneous _ (isHomogeneous_macJ_mul hP μ ν)
    (isHomogeneous_macJ hP lam) hne

end homogeneity

/-- **staircase.tex, Lemma 2.5, for `g_T`.** For `|μ| + |ν| = |λ|`,
`ι(g_T) = (t/q)^{|λ|} κ_μ κ_ν κ_λ g_T`, where `g_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` and `κ_σ` is the
factor of Macdonald VI (8.5). -/
theorem macPair_map_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹) (hιt : ι macT = macT⁻¹)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram}
    (hsize : μ.size + ν.size = lam.size) :
    ι (macPair macQ macT P μ ν lam) = (macT / macQ) ^ lam.size * macKappa macQ macT μ *
      macKappa macQ macT ν * macKappa macQ macT lam * macPair macQ macT P μ ν lam := by
  have hhom := isHomogeneous_macJ_mul hP μ ν
  rw [hsize] at hhom
  unfold macPair
  rw [← macForm_map, hιq, hιt, map_mul, macdonald1995_vi_eq_8_5_j_under_inversion ι hιq hιt hP,
    macdonald1995_vi_eq_8_5_j_under_inversion ι hιq hιt hP, macdonald1995_vi_eq_8_5_j_under_inversion ι hιq hιt hP, smul_mul_smul_comm,
    macForm_smul_left, macForm_smul_right, macForm_inv macQ_ne_zero macT_ne_zero hhom]
  ring

/-- The factor `κ_σ = (-1)^{|σ|} q^{-n(σ')} t^{-n(σ)-|σ|}` of Macdonald VI (8.5) is nonzero in
`ℚ(q,t)` for every partition `σ`. -/
theorem macKappa_ne_zero (σ : YoungDiagram) : macKappa macQ macT σ ≠ 0 := by
  unfold macKappa
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  simp [hq, ht]

/-- `t/q` is not a root of unity in `ℚ(q,t)`: `(t/q)^k = 1` implies `k = 0`. -/
theorem macT_div_macQ_zpow_eq_one {k : ℤ} (hk : (macT / macQ) ^ k = 1) : k = 0 := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  all_goals
    have hn : (macT / macQ) ^ n = 1 := by
      first
        | simpa only [zpow_natCast] using hk
        | simpa only [zpow_neg, zpow_natCast, inv_eq_one] using hk
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ macQ_ne_zero)] at hn
    have hp : (X 1 ^ n : MvPolynomial (Fin 2) ℚ) = X 0 ^ n := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
      simpa [macQ, macT] using hn
    have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) hp
    simp [zero_pow hpos.ne'] at this

/-- `1 - q^i t^j ≠ 0` in `ℚ(q,t)` unless `i = j = 0`. -/
theorem one_sub_macQ_pow_mul_macT_pow_ne_zero {i j : ℕ} (h : i ≠ 0 ∨ j ≠ 0) :
    (1 - macQ ^ i * macT ^ j : QQt) ≠ 0 := by
  intro h0
  have hp : (1 - X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macQ, macT] using h0
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) hp
  rcases h with hi | hj
  · simp [zero_pow hi] at this
  · simp [zero_pow hj] at this

/-- Every Macdonald hook `h^U_σ(c) = 1 - q^{a+1} t^l` and `h^L_σ(c) = 1 - q^a t^{l+1}` is
nonzero in `ℚ(q,t)`. -/
theorem macHook_ne_zero (s : HookState) (σ : YoungDiagram) (c : ℕ × ℕ) :
    macHook macQ macT s σ c ≠ 0 := by
  cases s
  · exact one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
  · exact one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))

/-- The value `[D]` of a Stanley diagram with Macdonald hooks is nonzero in `ℚ(q,t)`. -/
theorem value_macHook_ne_zero {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    value (macHook macQ macT) D ≠ 0 := by
  unfold value
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    exact Finset.prod_ne_zero_iff.2 fun c _ => macHook_ne_zero _ _ _

end SymFun

namespace StanleyDiagram

open SymFun

/-- For one cell `c` of `σ`, with `M = q^{a(c)+1} t^{l(c)}`: `ι(h^U_σ(c)) = -M⁻¹ h^U_σ(c)` and
`ι(h^L_σ(c)) · (t/q) = -M⁻¹ h^L_σ(c)`. -/
theorem macHook_map_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹)
    (hιt : ι macT = macT⁻¹) (s : HookState) (σ : YoungDiagram) (c : ℕ × ℕ) :
    ι (macHook macQ macT s σ c) * (macT / macQ) ^ (if s = HookState.L then 1 else 0) =
      -(macQ ^ (σ.arm c + 1) * macT ^ σ.leg c)⁻¹ * macHook macQ macT s σ c := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  cases s
  · simp only [macHook, macUpper, map_sub, map_one, map_mul, map_pow, hιq, hιt, inv_pow]
    simp only [reduceCtorEq, if_false, pow_zero, mul_one]
    field_simp
    ring
  · simp only [macHook, macLower, map_sub, map_one, map_mul, map_pow, hιq, hιt, inv_pow]
    simp only [if_true, pow_one]
    field_simp
    ring

/-- For a partition `σ` and states `f` on its cells,
`ι(Π_c h^{f(c)}_σ(c)) · (t/q)^{#L} = Π_c (-M_σ(c)⁻¹) · Π_c h^{f(c)}_σ(c)`, with
`M_σ(c) = q^{a(c)+1} t^{l(c)}`. -/
theorem prod_macHook_map_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹)
    (hιt : ι macT = macT⁻¹) (σ : YoungDiagram) (f : σ.cells → HookState) :
    ι (∏ c : σ.cells, macHook macQ macT (f c) σ c) * (macT / macQ) ^ numL f =
      (∏ c : σ.cells, -(macQ ^ (σ.arm c + 1) * macT ^ σ.leg c)⁻¹) *
        ∏ c : σ.cells, macHook macQ macT (f c) σ c := by
  have hn : numL f = ∑ c : σ.cells, if f c = HookState.L then 1 else 0 := by
    unfold numL
    rw [Finset.card_filter]
  rw [hn, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => macHook_map_inversion ι hιq hιt (f c) σ c

/-- `Π_{c ∈ σ} (-M_σ(c)⁻¹) = κ_σ (t/q)^{|σ|}`, with `M_σ(c) = q^{a(c)+1} t^{l(c)}`. -/
theorem prod_neg_inv_monomial (σ : YoungDiagram) :
    ∏ c : σ.cells, -(macQ ^ (σ.arm c + 1) * macT ^ σ.leg c)⁻¹ =
      macKappa macQ macT σ * (macT / macQ) ^ σ.size := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [Finset.prod_coe_sort σ.cells (fun c => -(macQ ^ (σ.arm c + 1) * macT ^ σ.leg c)⁻¹)]
  have e : ∀ c ∈ σ.cells, -(macQ ^ (σ.arm c + 1) * macT ^ σ.leg c)⁻¹ =
      (-1) * (macQ ^ (σ.arm c + 1))⁻¹ * (macT ^ σ.leg c)⁻¹ := by
    intro c _
    rw [mul_inv]
    ring
  rw [Finset.prod_congr rfl e]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hl : ∑ c ∈ σ.cells, σ.leg c = σ.legSum := rfl
  have hs : σ.size = σ.cells.card := rfl
  rw [YoungDiagram.sum_arm_eq_legSum_transpose, hl]
  unfold macKappa
  rw [hs, div_pow, pow_add, pow_add, mul_inv, mul_inv]
  have h1 : macQ ^ σ.transpose.legSum ≠ 0 := pow_ne_zero _ hq
  have h2 : macQ ^ σ.cells.card ≠ 0 := pow_ne_zero _ hq
  have h3 : macT ^ σ.legSum ≠ 0 := pow_ne_zero _ ht
  have h4 : macT ^ σ.cells.card ≠ 0 := pow_ne_zero _ ht
  generalize macQ ^ σ.transpose.legSum = a at h1 ⊢
  generalize macQ ^ σ.cells.card = b at h2 ⊢
  generalize macT ^ σ.legSum = c at h3 ⊢
  generalize macT ^ σ.cells.card = d at h4 ⊢
  field_simp

/-- `ι([D]) · (t/q)^N = κ_μ (t/q)^{|μ|} · κ_ν (t/q)^{|ν|} · κ_λ (t/q)^{|λ|} · [D]`, where
`N = #L(μ) + #L(ν) + #U(λ)` is the number of lower hooks among the factors of `[D]`. -/
theorem value_macHook_map_inversion_mul (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹)
    (hιt : ι macT = macT⁻¹) {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    ι (value (macHook macQ macT) D) * (macT / macQ) ^ (numL D.1 + numL D.2.1 + numU D.2.2) =
      macKappa macQ macT μ * (macT / macQ) ^ μ.size *
        (macKappa macQ macT ν * (macT / macQ) ^ ν.size) *
        (macKappa macQ macT lam * (macT / macQ) ^ lam.size) * value (macHook macQ macT) D := by
  have h1 := prod_macHook_map_inversion ι hιq hιt μ D.1
  have h2 := prod_macHook_map_inversion ι hιq hιt ν D.2.1
  have h3 := prod_macHook_map_inversion ι hιq hιt lam fun c => (D.2.2 c).flip
  rw [numL_flip] at h3
  rw [prod_neg_inv_monomial] at h1 h2 h3
  unfold value
  rw [map_mul, map_mul, pow_add, pow_add]
  calc _ = (ι (∏ c : μ.cells, macHook macQ macT (D.1 c) μ c) * (macT / macQ) ^ numL D.1) *
        (ι (∏ c : ν.cells, macHook macQ macT (D.2.1 c) ν c) * (macT / macQ) ^ numL D.2.1) *
        (ι (∏ c : lam.cells, macHook macQ macT (D.2.2 c).flip lam c) *
          (macT / macQ) ^ numU D.2.2) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

/-- **staircase.tex, Lemma 2.5, for Stanley diagrams.** For `|μ| + |ν| = |λ|` and a Stanley
diagram `D` of `(μ, ν; λ)` with Macdonald hooks,
`ι([D]) = (t/q)^{|λ|} κ_μ κ_ν κ_λ (t/q)^{-wt(D)} [D]`, where `κ_σ` is the factor of
Macdonald VI (8.5). -/
theorem value_macHook_map_inversion (ι : QQt →+* QQt) (hιq : ι macQ = macQ⁻¹)
    (hιt : ι macT = macT⁻¹) {μ ν lam : YoungDiagram}
    (hsize : μ.cells.card + ν.cells.card = lam.cells.card) (D : StanleyDiagram μ ν lam) :
    ι (value (macHook macQ macT) D) = (macT / macQ) ^ lam.size * macKappa macQ macT μ *
      macKappa macQ macT ν * macKappa macQ macT lam * (macT / macQ) ^ (-weight D) *
      value (macHook macQ macT) D := by
  have hB : macT / macQ ≠ 0 := div_ne_zero macT_ne_zero macQ_ne_zero
  have key := value_macHook_map_inversion_mul ι hιq hιt D
  apply mul_right_cancel₀ (pow_ne_zero (numL D.1 + numL D.2.1 + numU D.2.2) hB)
  rw [key]
  have hl := numU_add_numL D.2.2
  have hexp : ((lam.size : ℤ) + -weight D) + ((numL D.1 + numL D.2.1 + numU D.2.2 : ℕ) : ℤ) =
      ((μ.size + ν.size + lam.size : ℕ) : ℤ) := by
    simp only [weight, YoungDiagram.size]
    push_cast
    omega
  have hpow : (macT / macQ) ^ lam.size * (macT / macQ) ^ (-weight D) *
      (macT / macQ) ^ (numL D.1 + numL D.2.1 + numU D.2.2) =
      (macT / macQ) ^ (μ.size + ν.size + lam.size) := by
    rw [← zpow_natCast (macT / macQ) lam.size,
      ← zpow_natCast (macT / macQ) (numL D.1 + numL D.2.1 + numU D.2.2), ← zpow_add₀ hB,
      ← zpow_add₀ hB, hexp, zpow_natCast]
  calc _ = (macT / macQ) ^ (μ.size + ν.size + lam.size) *
        (macKappa macQ macT μ * macKappa macQ macT ν * macKappa macQ macT lam) *
        value (macHook macQ macT) D := by rw [pow_add, pow_add]; ring
    _ = ((macT / macQ) ^ lam.size * (macT / macQ) ^ (-weight D) *
        (macT / macQ) ^ (numL D.1 + numL D.2.1 + numU D.2.2)) *
        (macKappa macQ macT μ * macKappa macQ macT ν * macKappa macQ macT lam) *
        value (macHook macQ macT) D := by rw [hpow]
    _ = _ := by ring

end StanleyDiagram

namespace SymFun

/-- **Weight zero.** If the Macdonald coefficient `g_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` equals the value
`[D]` of a Stanley diagram `D` of `(μ, ν; λ)` with Macdonald hooks, then `wt(D) = 0`. It follows
from staircase.tex, Lemma 2.5, whose input is Macdonald VI (8.5). -/
theorem weight_eq_zero_of_macPair_eq_value {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam)
    (h : macPair macQ macT P μ ν lam = StanleyDiagram.value (macHook macQ macT) D) :
    StanleyDiagram.weight D = 0 := by
  have hv := value_macHook_ne_zero D
  have hsize : μ.size + ν.size = lam.size := by
    by_contra hne
    exact hv (h ▸ macPair_eq_zero_of_size_ne hP hne)
  obtain ⟨ι, hιq, hιt⟩ := exists_inversion
  have h1 := macPair_map_inversion ι hιq hιt hP hsize
  have h2 := StanleyDiagram.value_macHook_map_inversion ι hιq hιt hsize D
  rw [h, h2] at h1
  have hK : (macT / macQ) ^ lam.size * macKappa macQ macT μ * macKappa macQ macT ν *
      macKappa macQ macT lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero macT_ne_zero
      macQ_ne_zero)) (macKappa_ne_zero μ)) (macKappa_ne_zero ν)) (macKappa_ne_zero lam)
  have h3 : (macT / macQ) ^ (-StanleyDiagram.weight D) = 1 :=
    mul_left_cancel₀ hK ((mul_right_cancel₀ hv h1).trans (mul_one _).symm)
  rw [zpow_neg, inv_eq_one] at h3
  exact macT_div_macQ_zpow_eq_one h3

end SymFun
