import StanleyConj.WeightZero
import StanleyConj.JackLimitMain

/-!
# The Macdonald `c = 1` conjecture implies Stanley's Conjecture 8.5

`macdonald_c1_diagram_value_exists` (`Conjectures.lean`) asks only that, when
`c^λ_{μν} = 1`, the Macdonald `g_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` be the value `[D]` with Macdonald hooks
of some Stanley diagram `D` of `T = (μ, ν; λ)`. This file proves:

* `JackLimit.value_macHook_limit`: under `ι` (`q ↦ 1 + α ε`, `t ↦ 1 + ε`, `JackLimitDefs.lean`),
  `[D]` with Macdonald hooks is `ε^{2|λ|} y` with `y` integral of residue `[D]` with Jack hooks.
* `JackLimit.macPair_limit`: `ι(g_T) = ε^{2|λ|} y` with `y` integral of residue the Jack `g_T`.
* `SymFun.jackPair_eq_value_of_macPair_eq_value`: if the Macdonald `g_T` equals `[D]` with
  Macdonald hooks, the Jack `g_T` equals `[D]` with Jack hooks.
* `stanley_conj_8_5_macdonald_c1_common_diagram_exists_iff_macdonald_c1_diagram_value_exists`:
  `stanley_conj_8_5_macdonald_c1_common_diagram_exists ↔ macdonald_c1_diagram_value_exists`. The
  weight of `D` is `0` by `SymFun.weight_eq_zero_of_macPair_eq_value` (`WeightZero.lean`), and the
  Jack equality is the previous item.
* `mickler_2401_01582v3_conj_1_5_c1_diagram_exists_of_macdonald_c1_diagram_value_exists` and
  `stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists`:
  `macdonald_c1_diagram_value_exists` implies Stanley's Conjecture 8.5, in both formulations.

**Sources.**
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  Conjecture 8.5.
* R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3, Conjecture 1.5 (Stanley
  diagrams of weight `0`).
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (8.1), (10.21).
* `staircase.tex` (`stanley/hidden_structure_2/`, version of 5 December 2026), Lemma 2.5, ours and
  unpublished, used through `WeightZero.lean`.

The two limits rest on one fact (`JackLimit.iota_one_sub`): `ι(1 - q^a t^b) = ε y` with `y`
integral of residue `-(a α + b)`. The Macdonald upper hook `1 - q^{a+1} t^l` and lower hook
`1 - q^a t^{l+1}` therefore go to `-ε` times an integral element whose residue is the Jack upper
hook `l + (a + 1) α`, respectively the Jack lower hook `l + 1 + a α` (`JackLimit.macHook_limit`).
Both `[D]` and `g_T = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}` (with `c_σ` the product of the lower hooks
of `σ`) are products of `|μ| + |ν| + |λ| = 2|λ|` hooks times an integral factor, so the signs
cancel: `(-ε)^{2|λ|} = ε^{2|λ|}`.
-/

open MvPolynomial StanleyDiagram

noncomputable section

namespace JackLimit

/-- If `ι(f_i) = e y_i` with `y_i` integral of residue `g_i` for every `i ∈ s`, then
`ι(Π_{i ∈ s} f_i) = e^{#s} y` with `y` integral of residue `Π_{i ∈ s} g_i`. -/
theorem prod_limit {β : Type*} (s : Finset β) (f : β → QQt) (g : β → K) (e : L)
    (h : ∀ i ∈ s, ∃ y : L, IsInt y ∧ res y = g i ∧ ι (f i) = e * y) :
    ∃ y : L, IsInt y ∧ res y = ∏ i ∈ s, g i ∧ ι (∏ i ∈ s, f i) = e ^ s.card * y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, IsInt.one, by rw [res_one, Finset.prod_empty], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y, hy, hr, he⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨z, hz, hrz, hez⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨y * z, hy.mul hz, ?_, ?_⟩
    · rw [res_mul hy hz, hr, hrz, Finset.prod_insert ha]
    · rw [Finset.prod_insert ha, map_mul, he, hez, Finset.card_insert_of_notMem ha, pow_succ]
      ring

/-- **One Macdonald hook at the Jack limit.** For a state `s`, a partition `σ` and a cell `c`,
`ι(h^s_σ(c)) = -ε y` with `y` integral of residue the Jack hook `h^s_σ(c)`. With `a = a_σ(c)` and
`l = l_σ(c)`, `iota_one_sub` gives `ι(1 - q^{a+1} t^l) = ε z` with `z` integral of residue
`-((a + 1) α + l)` (upper hook) and `ι(1 - q^a t^{l+1}) = ε z` with `z` integral of residue
`-(a α + l + 1)` (lower hook). The Jack upper and lower hooks are `l + (a + 1) α` and
`l + 1 + a α` (`SymFun.jackUpper`, `SymFun.jackLower`); take `y = -z`. -/
theorem macHook_limit (s : HookState) (σ : YoungDiagram) (c : ℕ × ℕ) :
    ∃ y : L, IsInt y ∧ res y = jackHook jackAlpha s σ c ∧
      ι (macHook macQ macT s σ c) = -eps * y := by
  cases s
  · obtain ⟨y, hy, hr, he⟩ := iota_one_sub (σ.arm c + 1) (σ.leg c)
    refine ⟨-y, hy.neg, ?_, ?_⟩
    · rw [res_neg, hr, neg_neg]
      simp only [jackHook, SymFun.jackUpper]
      push_cast
      ring
    · simp only [macHook, SymFun.macUpper]
      rw [he]
      ring
  · obtain ⟨y, hy, hr, he⟩ := iota_one_sub (σ.arm c) (σ.leg c + 1)
    refine ⟨-y, hy.neg, ?_, ?_⟩
    · rw [res_neg, hr, neg_neg]
      simp only [jackHook, SymFun.jackLower]
      push_cast
      ring
    · simp only [macHook, SymFun.macLower]
      rw [he]
      ring

/-- For a partition `σ` and states `f` on its cells,
`ι(Π_{c ∈ σ} h^{f(c)}_σ(c)) = (-ε)^{|σ|} y` (Macdonald hooks) with `y` integral of residue
`Π_{c ∈ σ} h^{f(c)}_σ(c)` (Jack hooks). From `macHook_limit`. -/
theorem prod_macHook_limit (σ : YoungDiagram) (f : σ.cells → HookState) :
    ∃ y : L, IsInt y ∧ res y = ∏ c : σ.cells, jackHook jackAlpha (f c) σ c ∧
      ι (∏ c : σ.cells, macHook macQ macT (f c) σ c) = (-eps) ^ σ.size * y := by
  obtain ⟨y, hy, hr, he⟩ := prod_limit Finset.univ
    (fun c : σ.cells => macHook macQ macT (f c) σ c) (fun c => jackHook jackAlpha (f c) σ c)
    (-eps) fun c _ => macHook_limit (f c) σ c
  refine ⟨y, hy, hr, ?_⟩
  rw [he, Finset.card_univ, Fintype.card_coe]
  rfl

/-- `(-ε)^a (-ε)^b (-ε)^c = ε^{2c}` when `a + b = c`. -/
theorem neg_eps_pow_of_add_eq {a b c : ℕ} (h : a + b = c) :
    (-eps) ^ a * (-eps) ^ b * (-eps) ^ c = eps ^ (2 * c) := by
  rw [← pow_add, ← pow_add, h, ← two_mul]
  exact Even.neg_pow (even_two_mul c) eps

/-- **The value of a Stanley diagram at the Jack limit.** Let `D` be a Stanley diagram of
`(μ, ν; λ)` with `|μ| + |ν| = |λ|`. Then `ι([D]) = ε^{2|λ|} y`, where `[D]` is the value with
Macdonald hooks and `y` is integral with residue the value `[D]` with Jack hooks. Each of the
`|μ| + |ν| + |λ| = 2|λ|` factors of `[D]` is a Macdonald hook, which `ι` sends to `-ε` times an
integral element with residue the Jack hook of the same state (`macHook_limit`), and
`(-ε)^{2|λ|} = ε^{2|λ|}`. -/
theorem value_macHook_limit {μ ν lam : YoungDiagram} (hsize : μ.size + ν.size = lam.size)
    (D : StanleyDiagram μ ν lam) :
    ∃ y : L, IsInt y ∧ res y = value (jackHook jackAlpha) D ∧
      ι (value (macHook macQ macT) D) = eps ^ (2 * lam.size) * y := by
  obtain ⟨y₁, h₁, r₁, e₁⟩ := prod_macHook_limit μ D.1
  obtain ⟨y₂, h₂, r₂, e₂⟩ := prod_macHook_limit ν D.2.1
  obtain ⟨y₃, h₃, r₃, e₃⟩ := prod_macHook_limit lam fun c => (D.2.2 c).flip
  refine ⟨y₁ * y₂ * y₃, (h₁.mul h₂).mul h₃, ?_, ?_⟩
  · rw [res_mul (h₁.mul h₂) h₃, res_mul h₁ h₂, r₁, r₂, r₃]
    rfl
  · unfold StanleyDiagram.value
    rw [map_mul, map_mul, e₁, e₂, e₃, ← neg_eps_pow_of_add_eq hsize]
    ring

/-- `ι(c_σ(q,t)) = (-ε)^{|σ|} y` with `y` integral of residue `c_σ(α)`, where `c_σ` is the
product of the lower hooks of `σ` (Macdonald VI (8.1), (10.21)). From `macHook_limit`. -/
theorem macC_limit (σ : YoungDiagram) :
    ∃ y : L, IsInt y ∧ res y = SymFun.jackC jackAlpha σ ∧
      ι (SymFun.macC macQ macT σ) = (-eps) ^ σ.size * y :=
  prod_limit σ.cells _ _ (-eps) fun c _ => macHook_limit HookState.L σ c

/-- `⟨J_μ J_ν, J_λ⟩_{q,t} = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}`, with `J_σ = c_σ(q,t) P_σ`
(Macdonald VI (8.3)). -/
theorem macPair_eq_mul (Q : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    SymFun.macPair macQ macT Q μ ν lam = SymFun.macC macQ macT μ * SymFun.macC macQ macT ν *
      SymFun.macC macQ macT lam * SymFun.macForm macQ macT (Q μ * Q ν) (Q lam) := by
  unfold SymFun.macPair SymFun.macJ
  rw [smul_mul_smul_comm, SymFun.macForm_smul_left, SymFun.macForm_smul_right]
  ring

private theorem jackForm_smul_left_aux (c : K) (f g : SymFun K) :
    SymFun.jackForm jackAlpha (c • f) g = c * SymFun.jackForm jackAlpha f g := by
  unfold SymFun.jackForm
  rw [SymFun.diagForm_comm, SymFun.diagForm_smul_right, SymFun.diagForm_comm]

private theorem jackForm_smul_right_aux (c : K) (f g : SymFun K) :
    SymFun.jackForm jackAlpha f (c • g) = c * SymFun.jackForm jackAlpha f g :=
  SymFun.diagForm_smul_right _ _ _ _

/-- `⟨J_μ J_ν, J_λ⟩_α = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_α`, with `J_σ = c_σ(α) P_σ`. -/
theorem jackPair_eq_mul (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) :
    SymFun.jackPair jackAlpha P μ ν lam = SymFun.jackC jackAlpha μ * SymFun.jackC jackAlpha ν *
      SymFun.jackC jackAlpha lam * SymFun.jackForm jackAlpha (P μ * P ν) (P lam) := by
  unfold SymFun.jackPair SymFun.jackJ
  rw [smul_mul_smul_comm, jackForm_smul_left_aux, jackForm_smul_right_aux]
  ring

/-- **The Macdonald `g_T` at the Jack limit.** Let `Q` be a Macdonald family over `ℚ(q,t)`, `P` a
Jack family over `ℚ(α)`, and `|μ| + |ν| = |λ|`. Then `ι(⟨J_μ J_ν, J_λ⟩_{q,t}) = ε^{2|λ|} y` with
`y` integral of residue `⟨J_μ J_ν, J_λ⟩_α`. Proof: `g_T = c_μ c_ν c_λ ⟨Q_μ Q_ν, Q_λ⟩_{q,t}`
(`macPair_eq_mul`); `ι(c_σ) = (-ε)^{|σ|}` times an integral element of residue `c_σ(α)`
(`macC_limit`); the `Q_σ` are integral (`int_macP`), so `ι⟨Q_μ Q_ν, Q_λ⟩_{q,t}` is integral with
residue the Jack scalar product of the residues (`macForm_limit`, `resSym_mul`); the residues of
the `Q_σ` form a Jack family (`isJackP_limit`), which is `P` (`jackP_unique`); and
`(-ε)^{|μ| + |ν| + |λ|} = ε^{2|λ|}`. -/
theorem macPair_limit {Q : YoungDiagram → SymFun QQt} (hQ : SymFun.IsMacdonaldP macQ macT Q)
    {P : YoungDiagram → SymFun K} (hP : SymFun.IsJackP jackAlpha P) {μ ν lam : YoungDiagram}
    (hsize : μ.size + ν.size = lam.size) :
    ∃ y : L, IsInt y ∧ res y = SymFun.jackPair jackAlpha P μ ν lam ∧
      ι (SymFun.macPair macQ macT Q μ ν lam) = eps ^ (2 * lam.size) * y := by
  have hPQ : P = fun σ => resSym (Q σ) := jackP_unique hP (isJackP_limit hQ)
  obtain ⟨y₁, h₁, r₁, e₁⟩ := macC_limit μ
  obtain ⟨y₂, h₂, r₂, e₂⟩ := macC_limit ν
  obtain ⟨y₃, h₃, r₃, e₃⟩ := macC_limit lam
  obtain ⟨hF, rF⟩ := macForm_limit ((int_macP hQ μ).mul (int_macP hQ ν)) (int_macP hQ lam)
  refine ⟨y₁ * y₂ * y₃ * ι (SymFun.macForm macQ macT (Q μ * Q ν) (Q lam)),
    ((h₁.mul h₂).mul h₃).mul hF, ?_, ?_⟩
  · rw [res_mul ((h₁.mul h₂).mul h₃) hF, res_mul (h₁.mul h₂) h₃, res_mul h₁ h₂, r₁, r₂, r₃, rF,
      resSym_mul (int_macP hQ μ) (int_macP hQ ν), jackPair_eq_mul, hPQ]
  · rw [macPair_eq_mul, map_mul, map_mul, map_mul, e₁, e₂, e₃, ← neg_eps_pow_of_add_eq hsize]
    ring

end JackLimit

namespace SymFun

/-- **The Jack `g_T` from the Macdonald `g_T`.** Let `Q` be a Macdonald family over `ℚ(q,t)`, `P` a
Jack family over `ℚ(α)`, and `D` a Stanley diagram of `(μ, ν; λ)`. If
`⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with Macdonald hooks, then `⟨J_μ J_ν, J_λ⟩_α = [D]` with Jack hooks.
Proof: `[D] ≠ 0` (`value_macHook_ne_zero`), so `|μ| + |ν| = |λ|` (`macPair_eq_zero_of_size_ne`);
then `ι` sends both sides to `ε^{2|λ|}` times integral elements whose residues are the Jack `g_T`
(`JackLimit.macPair_limit`) and the Jack `[D]` (`JackLimit.value_macHook_limit`), and `ε ≠ 0`. -/
theorem jackPair_eq_value_of_macPair_eq_value {Q : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam)
    (h : macPair macQ macT Q μ ν lam = value (macHook macQ macT) D) :
    jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D := by
  have hsize : μ.size + ν.size = lam.size := by
    by_contra hne
    exact value_macHook_ne_zero D (h ▸ macPair_eq_zero_of_size_ne hQ hne)
  obtain ⟨y₁, -, r₁, e₁⟩ := JackLimit.macPair_limit hQ hP hsize
  obtain ⟨y₂, -, r₂, e₂⟩ := JackLimit.value_macHook_limit hsize D
  rw [h, e₂] at e₁
  have hy : y₂ = y₁ := mul_left_cancel₀ (pow_ne_zero _ JackLimit.eps_ne_zero) e₁
  rw [← r₁, ← r₂, hy]

end SymFun

/-- **`macdonald_c1_diagram_value_exists` is equivalent to
`stanley_conj_8_5_macdonald_c1_common_diagram_exists`.**
`stanley_conj_8_5_macdonald_c1_common_diagram_exists` asks, when `c^λ_{μν} = 1`, for a Stanley
diagram `D` of weight `0` whose value is the Jack `g_T` with Jack hooks and the Macdonald `g_T`
with Macdonald hooks; `macdonald_c1_diagram_value_exists` asks only for the Macdonald equality.
(→) Forget the weight and the Jack equality; a Jack family exists
(`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`). (←) The weight of `D` is `0` by
`SymFun.weight_eq_zero_of_macPair_eq_value` (staircase.tex, Lemma 2.5, from Macdonald VI (8.5)),
and the Jack equality holds for the same `D` by `SymFun.jackPair_eq_value_of_macPair_eq_value`
(the Jack limit). -/
theorem stanley_conj_8_5_macdonald_c1_common_diagram_exists_iff_macdonald_c1_diagram_value_exists :
    stanley_conj_8_5_macdonald_c1_common_diagram_exists ↔
      macdonald_c1_diagram_value_exists := by
  constructor
  · intro H Q hQ μ ν lam hc
    obtain ⟨P, hP, -⟩ := SymFun.macdonald1995_vi_sec_10_jack_exists_unique
    obtain ⟨D, -, -, hm⟩ := H P hP Q hQ μ ν lam hc
    exact ⟨D, hm⟩
  · intro H P hP Q hQ μ ν lam hc
    obtain ⟨D, hm⟩ := H Q hQ μ ν lam hc
    exact ⟨D, SymFun.weight_eq_zero_of_macPair_eq_value hQ D hm,
      SymFun.jackPair_eq_value_of_macPair_eq_value hQ hP D hm, hm⟩

/-- **`macdonald_c1_diagram_value_exists` implies Stanley's Conjecture 8.5 with Stanley diagrams.**
For a Jack family `P` and `c^λ_{μν} = 1`, take a Macdonald family `Q`
(`SymFun.macdonald1995_vi_eq_4_7_existence`) and the diagram `D` of `macdonald_c1_diagram_value_exists` for `Q`.
Then `wt(D) = 0` (`SymFun.weight_eq_zero_of_macPair_eq_value`) and
`⟨J_μ J_ν, J_λ⟩_α = [D]` with Jack hooks (`SymFun.jackPair_eq_value_of_macPair_eq_value`). -/
theorem mickler_2401_01582v3_conj_1_5_c1_diagram_exists_of_macdonald_c1_diagram_value_exists
    (H : macdonald_c1_diagram_value_exists) :
    mickler_2401_01582v3_conj_1_5_c1_diagram_exists := by
  intro P hP μ ν lam hc
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  obtain ⟨D, hm⟩ := H Q hQ μ ν lam hc
  exact ⟨D, SymFun.weight_eq_zero_of_macPair_eq_value hQ D hm,
    SymFun.jackPair_eq_value_of_macPair_eq_value hQ hP D hm⟩

/-- **`macdonald_c1_diagram_value_exists` implies Stanley's Conjecture 8.5** (Stanley 1989), in
Stanley's formulation:
`mickler_2401_01582v3_conj_1_5_c1_diagram_exists_of_macdonald_c1_diagram_value_exists` and the
equivalence of the two formulations
(`stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists`). -/
theorem stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists
    (H : macdonald_c1_diagram_value_exists) :
    stanley1989_conj_8_5_c1_hook_product :=
  stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists.2
    (mickler_2401_01582v3_conj_1_5_c1_diagram_exists_of_macdonald_c1_diagram_value_exists H)

end
