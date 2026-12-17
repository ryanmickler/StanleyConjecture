import StanleyConj.Hook21MacKChain
import StanleyConj.StanleySmoothMac
import StanleyConj.GeoKWindowSpecialize

/-!
# The Macdonald form of `jackLink` and the specialization of `KWindowNonneg`

`kMacLink` is the `K`-theoretic Macdonald analogue of `jackLink` (`ZetaTarget.lean`): at every
L-shaped triple `T = (μ, (2, 1^k); λ)` with `n` strip columns,

`G_T(q, t) = ± q^i t^j · F_T · O_T · 𝒦(𝒫_n)(ζ_T)`,

with `F_T = extProdMac`, `O_T = obsMac` and `𝒦(𝒫_n)` at the zeta characters (`kEvalP`). It combines
the results of `Hook21MacKChain.lean` (`kClassStrip`, `kEvalP_strip_eq_zeta`, `macExtSign`) with
Claim K (`unionMacAll`). It uses `𝒦(𝒫_n)` directly and needs no `MacKIdentificationP`.

`macPair_hook21_hookNonneg_of_kWindowNonneg` specializes `Geo.KWindowNonneg n` to the zeta
characters of `T`: if `KWindowNonneg n` holds, then `G_T / (F_T O_T)` is a signed monomial times
a sum, with repetitions, of products `q^a t^b ∏_m (q^{a_m} t^{b_m} - 1)` with natural exponents
and no `(a_m, b_m) = (0, 0)` (`HookNonneg`). The specialization uses the zeta characters shifted by
the character of `col_0` (`gapHom`). The shift changes no weight with as many `row` as `col`
letters (`gapHom_eq`), so it does not change `𝒦(𝒫_n)` or the hooks. On it, a nonnegative gap form
(`Geo.IsGapNonneg`) takes values `q^a t^b` with `a, b ≥ 0` (`gapHom_eq_gapSum`, with the gap counts
`gapVal`). The hooks `hookOf m` take values `q^x t^y` with `x, y ≥ 0`, not both `0`
(`isHookWt_zetaHom_hookOf`).

**Sources.** The deduction is ours and unpublished. The statement that the core formula reduces
the nonnegativity of the family to `KWindowNonneg n` is in
`notes/geometric_symmetries/equivariant_macdonald.md`, §6.4 (17 December 2026). The gap
variables are those of `window_nonnegativity.tex`, Definition 1.1, as encoded in `Geo.gapImg`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical StairTC MacK

set_option linter.unusedSectionVars false

/-! ## Signed monomials -/

namespace MacK

/-- A product of signed monomials `± q^i t^j` is a signed monomial. -/
theorem SignedMono.prod {ι : Type*} (S : Finset ι) (f : ι → QQt)
    (h : ∀ c ∈ S, SignedMono (f c)) : SignedMono (∏ c ∈ S, f c) := by
  obtain ⟨m, hm, hfm⟩ := SignedMono.prod_ratio S f (fun _ => 1)
    (fun c hc => ⟨f c, h c hc, (mul_one _).symm⟩)
  rw [hfm, Finset.prod_const_one, mul_one]
  exact hm

/-- `q^i t^j` is a signed monomial. -/
theorem SignedMono.zpow (i j : ℤ) : SignedMono (macQ ^ i * macT ^ j) :=
  ⟨1, i, j, Or.inl rfl, by simp⟩

/-- `(-1)^N` is a signed monomial. -/
theorem SignedMono.neg_one_pow (N : ℕ) : SignedMono ((-1 : QQt) ^ N) :=
  ⟨(-1) ^ N, 0, 0, neg_one_pow_eq_or ℤ N, by push_cast; simp⟩

/-- The inverse of a signed monomial is a signed monomial. -/
theorem SignedMono.inv {x : QQt} (hx : SignedMono x) : SignedMono x⁻¹ := by
  obtain ⟨ε, i, j, hε, rfl⟩ := hx
  refine ⟨ε, -i, -j, hε, ?_⟩
  rw [zpow_neg, zpow_neg, mul_inv, mul_inv]
  rcases hε with rfl | rfl <;> simp

/-- The monomial of Claim K, `∏_{b ∈ μ} q^{a(b)} ∏_{b ∈ ν} q^{a(b)} ∏_{b ∈ λ} t^{l(b)+1}`, is a
signed monomial. -/
theorem signedMono_macMono (μ ν lam : YoungDiagram) :
    SignedMono (macMono macQ macT μ ν lam) := by
  have hq : ∀ a : ℕ, SignedMono (macQ ^ a) := fun a =>
    ⟨1, a, 0, Or.inl rfl, by simp⟩
  have ht : ∀ a : ℕ, SignedMono (macT ^ a) := fun a =>
    ⟨1, 0, a, Or.inl rfl, by simp⟩
  unfold macMono
  exact ((SignedMono.prod _ _ fun c _ => hq _).mul (SignedMono.prod _ _ fun c _ => hq _)).mul
    (SignedMono.prod _ _ fun c _ => ht _)

end MacK

/-! ## `kMacLink` -/

/-- **The Macdonald form of `jackLink`, in `K`-theory** (ours). At every L-shaped triple
`T = (μ, (2, 1^k); λ)` with `n` strip columns there are a sign `ε` and integers `i`, `j` with

`G_T(q, t) = ε q^i t^j · F_T · O_T · 𝒦(𝒫_n)(ζ_T)`,

where `G_T = macPair` is the Macdonald coefficient, `F_T = extProdMac`, `O_T = obsMac` and
`𝒦(𝒫_n)(ζ_T) = kEvalP n (zetaHom μ lam hn)` is the `K`-polynomial of `𝒫_n` at the zeta characters,
at `u = q`, `v = 1/t`. Claim K (`unionMacAll`) gives `G_T 𝒦(V_T) = (-1)^N (monomial) 𝒦(TC_T)` in the
chart space. `kClassStrip` writes `𝒦(TC_T)` as `𝒦(V_T)` times `𝒦(𝒫_n)` at the characters
`stripHom` times the product of the factors of `extWeights`. `kEvalP_strip_eq_zeta` replaces
`stripHom` by `zetaHom`, `macExtSign` writes the product as `± q^i t^j F_T O_T`, and
`𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t` (`StanleySmooth.MacAux.kEval_kTS_ne_zero`). With
`MacKIdentificationP n`, `𝒦(𝒫_n)` becomes `P^Mac` up to a signed monomial, which is the form of
`MacLink`. -/
theorem kMacLink (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q)
    (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      macPair macQ macT Q μ (hook21 k) lam =
        ε * macQ ^ i * macT ^ j * extProdMac μ lam hn k * obsMac μ lam hn k *
          kEvalP n (zetaHom μ lam hn) := by
  have hsize : lam.size = μ.size + (hook21 k).size := by rw [hook21_size]; exact hL.2.1
  have hU := unionMacAll Q hQ μ (hook21 k) lam hsize
  rw [kClassStrip μ lam k n hn hL, kEvalP_strip_eq_zeta] at hU
  obtain ⟨ε, i, j, hε, hprod⟩ := macExtSign μ lam k n hn
  rw [hprod] at hU
  have hS := StanleySmooth.MacAux.kEval_kTS_ne_zero μ (hook21 k) lam
  obtain ⟨ε', i', j', hε', hm⟩ :=
    (SignedMono.neg_one_pow lam.size).mul (signedMono_macMono μ (hook21 k) lam)
  refine ⟨ε' * ε, i' + i, j' + j, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · apply mul_right_cancel₀ hS
    rw [hU, hm, zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
    push_cast
    ring

/-! ## Hook-form nonnegativity -/

/-- **Hook-form nonnegativity in `ℚ(q, t)`**: `x` is a sum, with repetitions, of terms
`q^a t^b ∏_m (q^{a_m} t^{b_m} - 1)` with all exponents natural numbers and no
`(a_m, b_m) = (0, 0)`. Each factor `q^{a_m} t^{b_m} - 1` is, up to sign, of the form
`1 - q^{a+1} t^l` or `1 - q^a t^{l+1}` of an upper or lower Macdonald hook. -/
def HookNonneg (x : QQt) : Prop :=
  ∃ s : Multiset ((ℕ × ℕ) × Multiset (ℕ × ℕ)),
    (∀ p ∈ s, ∀ h ∈ p.2, h ≠ 0) ∧
      x = (s.map fun p => macQ ^ p.1.1 * macT ^ p.1.2 *
        (p.2.map fun h => macQ ^ h.1 * macT ^ h.2 - 1).prod).sum

namespace HookNonneg

theorem zero : HookNonneg 0 := ⟨0, by simp, by simp⟩

theorem add {x y : QQt} (hx : HookNonneg x) (hy : HookNonneg y) : HookNonneg (x + y) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', rfl⟩ := hy
  refine ⟨s + s', fun p hp => ?_, by rw [Multiset.map_add, Multiset.sum_add]⟩
  rcases Multiset.mem_add.mp hp with h | h
  exacts [hs p h, hs' p h]

theorem natCast_mul {x : QQt} (c : ℕ) (hx : HookNonneg x) : HookNonneg ((c : QQt) * x) := by
  induction c with
  | zero => simpa using zero
  | succ c ih => simpa [add_mul] using ih.add hx

theorem sum {ι : Type*} (S : Finset ι) (f : ι → QQt) (h : ∀ i ∈ S, HookNonneg (f i)) :
    HookNonneg (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- One term `q^a t^b ∏_{m ∈ S} (q^{x_m} t^{y_m} - 1)`. -/
theorem term {ι : Type*} (a b : ℕ) (S : Finset ι) (x y : ι → ℕ)
    (hxy : ∀ m ∈ S, (x m, y m) ≠ 0) :
    HookNonneg (macQ ^ a * macT ^ b * ∏ m ∈ S, (macQ ^ x m * macT ^ y m - 1)) := by
  refine ⟨{((a, b), S.val.map fun m => (x m, y m))}, ?_, ?_⟩
  · intro p hp h hh
    rw [Multiset.mem_singleton] at hp
    subst hp
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hh
    exact hxy m hm
  · simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map,
      Function.comp_def]
    rfl

end HookNonneg

/-! ## The characters of `Wt n` in `ℚ(q, t)` -/

/-- The character `γ ↦ q^{φ(γ)₁} t^{-φ(γ)₂}` of `Wt n`, at `u = q`, `v = 1/t`. -/
def kChar {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) : Multiplicative (Wt n) →* QQt where
  toFun γ := macQ ^ (φ γ.toAdd TBasis.e1) * macT⁻¹ ^ (φ γ.toAdd TBasis.e2)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, map_add, Finsupp.add_apply]
    rw [zpow_add₀ macQ_ne_zero, zpow_add₀ (inv_ne_zero macT_ne_zero)]
    ring

theorem kEvalP_eq_finsum_kChar {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) :
    kEvalP n φ = ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : QQt) * kChar φ (.ofAdd γ) := by
  unfold kEvalP
  refine finsum_congr fun γ => ?_
  simp only [kChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  ring

/-- A weight with `0 ≤ w₁` and `w₂ ≤ 0`: its character is `q^{w₁} t^{-w₂}` with natural exponents. -/
theorem kChar_eq_of_nonneg {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (γ : Wt n)
    (h1 : 0 ≤ φ γ TBasis.e1) (h2 : φ γ TBasis.e2 ≤ 0) :
    kChar φ (.ofAdd γ) = macQ ^ (φ γ TBasis.e1).toNat * macT ^ (-φ γ TBasis.e2).toNat := by
  simp only [kChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [inv_zpow', ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h1,
    Int.toNat_of_nonneg (by omega)]

/-- Every value of `kChar` is a signed monomial. -/
theorem signedMono_kChar {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (γ : Multiplicative (Wt n)) :
    SignedMono (kChar φ γ) := by
  refine ⟨1, φ γ.toAdd TBasis.e1, -φ γ.toAdd TBasis.e2, Or.inl rfl, ?_⟩
  simp only [kChar, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_one, one_mul]
  rw [inv_zpow']

/-! ## The shifted zeta characters -/

section Gap

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- **The zeta characters shifted by `col_{a₀}`**: `row_a ↦ ζ(row_a) + ζ(col_{a₀})`,
`col_b ↦ ζ(col_b) - ζ(col_{a₀})`, `β ↦ ε₁ + ε₂`. For `a₀ = 0` these are the values of the gap
counts of `window_nonnegativity.tex`, Definition 1.1, normalized by `z^c_0 = 0`. -/
def gapHom (a₀ : Fin n) : Wt n →+ (TBasis →₀ ℤ) :=
  KTT.gHom (fun a => zetaHom μ lam hn (row a) + zetaHom μ lam hn (col a₀))
    (fun b => zetaHom μ lam hn (col b) - zetaHom μ lam hn (col a₀)) (wt2 1 1)

/-- `gapHom = zetaHom + (#row - #col) ζ(col_{a₀})`. -/
theorem gapHom_eq (a₀ : Fin n) (γ : Wt n) :
    gapHom μ lam hn a₀ γ = zetaHom μ lam hn γ + rowColDiff n γ • zetaHom μ lam hn (col a₀) := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_smul]; abel
  | single b k =>
    have hk : Finsupp.single b k = k • Finsupp.single b (1 : ℤ) := by simp
    rw [hk, map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, mul_smul, ← smul_add]
    congr 1
    rcases b with a | b | _
    · show gapHom μ lam hn a₀ (row a) = zetaHom μ lam hn (row a) +
        rowColDiff n (row a) • zetaHom μ lam hn (col a₀)
      rw [gapHom, KTT.gHom_row, rowColDiff_row, one_smul]
    · show gapHom μ lam hn a₀ (col b) = zetaHom μ lam hn (col b) +
        rowColDiff n (col b) • zetaHom μ lam hn (col a₀)
      rw [gapHom, KTT.gHom_col, rowColDiff_col, neg_one_zsmul, sub_eq_add_neg]
    · show gapHom μ lam hn a₀ bet = zetaHom μ lam hn bet +
        rowColDiff n (bet : Wt n) • zetaHom μ lam hn (col a₀)
      rw [gapHom, KTT.gHom_bet, rowColDiff_bet, zero_smul, add_zero, zetaHom, KTT.gHom_bet]

/-- The shift does not change `𝒦(𝒫_n)`: the degrees of its nonzero coefficients have as many
`row` as `col` letters (`rowColDiff_of_kPoly_ne_zero`). -/
theorem kEvalP_gapHom (a₀ : Fin n) :
    kEvalP n (gapHom μ lam hn a₀) = kEvalP n (zetaHom μ lam hn) := by
  unfold kEvalP
  refine finsum_congr fun γ => ?_
  by_cases h : kPoly wP (Pideal n) γ = 0
  · simp [h]
  · rw [gapHom_eq, rowColDiff_of_kPoly_ne_zero γ h, zero_smul, add_zero]

/-- The hooks have as many `row` as `col` letters. -/
theorem rowColDiff_hookOf (m : Coord n) : rowColDiff n (hookOf m) = 0 := by
  cases m with
  | A i j =>
    simp only [Geo.hookOf, hookU]
    split_ifs <;> simp [tt, rowColDiff_row, rowColDiff_col]
  | B j i =>
    simp only [Geo.hookOf, hookL]
    split_ifs <;> simp [tt, rowColDiff_row, rowColDiff_col, rowColDiff_bet]
  | Bp => simp [Geo.hookOf, hookLp, tt, map_sum, rowColDiff_row, rowColDiff_col, rowColDiff_bet]

theorem gapHom_hookOf (a₀ : Fin n) (m : Coord n) :
    gapHom μ lam hn a₀ (hookOf m) = zetaHom μ lam hn (hookOf m) := by
  rw [gapHom_eq, rowColDiff_hookOf, zero_smul, add_zero]

/-! ### The positions of the components -/

/-- `f_a ≤ ℓ_a`: every component has a box. -/
theorem firstRow_le_lastRow (a : Fin n) : firstRow μ lam hn a ≤ lastRow μ lam hn a := by
  have h := (mem_stripCols_iff μ lam _).1 (compCol_mem μ lam hn a)
  unfold firstRow lastRow
  omega

/-- For `a < b`, `ℓ_b < f_a`: the component in the column further right lies lower. -/
theorem lastRow_lt_firstRow (hs : KTT.IsVerticalStrip μ lam) {a b : Fin n} (hab : a < b) :
    lastRow μ lam hn b < firstRow μ lam hn a := by
  have h := colLen_le_of_lt hs (compCol_strictMono μ lam hn hab)
  have hb := (mem_stripCols_iff μ lam _).1 (compCol_mem μ lam hn b)
  unfold firstRow lastRow
  omega

/-! ### The gap counts -/

/-- `c_m`, extended by `0` for `m ≥ n`. -/
def colN (m : ℕ) : ℤ := if h : m < n then (compCol μ lam hn ⟨m, h⟩ : ℤ) else 0

/-- `f_m`, extended by `0` for `m ≥ n`. -/
def firstN (m : ℕ) : ℤ := if h : m < n then firstRow μ lam hn ⟨m, h⟩ else 0

/-- `ℓ_m`, extended by `0` for `m ≥ n`. -/
def lastN (m : ℕ) : ℤ := if h : m < n then lastRow μ lam hn ⟨m, h⟩ else 0

/-- **The values of the gap variables** at the shifted zeta characters, as plane weights
`(x, y) ↦ q^x t^{-y}`: `ℓ_i ↦ (0, f_i - ℓ_i)`, `ω_j ↦ (c_j - c_{j-1} - 1, ℓ_j - f_{j-1} + 1)`
for `j ≥ 1`, `α ↦ (1, 0)` and `θ ↦ (0, -1)`. So `e^{ℓ_i} = t^{k_i - 1}`,
`e^{ω_j} = q^{mcol} t^{mrow}`, `e^α = q` and `e^θ = t`. -/
def gapVal : GapVar n → TBasis →₀ ℤ
  | .ell i => wt2 0 (firstN μ lam hn i - lastN μ lam hn i)
  | .omega j => if 0 < (j : ℕ) then
      wt2 (colN μ lam hn j - colN μ lam hn ((j : ℕ) - 1) - 1)
        (lastN μ lam hn j - firstN μ lam hn ((j : ℕ) - 1) + 1) else 0
  | .alpha => wt2 1 0
  | .theta => wt2 0 (-1)

/-- The linear map from the gap variables to the plane weights given by `gapVal`. -/
def gapSum : (GapVar n →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  Finsupp.liftAddHom fun v => zmultiplesHom (TBasis →₀ ℤ) (gapVal μ lam hn v)

theorem gapSum_single (v : GapVar n) (k : ℤ) :
    gapSum μ lam hn (Finsupp.single v k) = k • gapVal μ lam hn v := by
  simp [gapSum]

theorem colN_of_lt (m : ℕ) (h : m < n) : colN μ lam hn m = compCol μ lam hn ⟨m, h⟩ := by
  simp [colN, h]

theorem firstN_of_lt (m : ℕ) (h : m < n) : firstN μ lam hn m = firstRow μ lam hn ⟨m, h⟩ := by
  simp [firstN, h]

theorem lastN_of_lt (m : ℕ) (h : m < n) : lastN μ lam hn m = lastRow μ lam hn ⟨m, h⟩ := by
  simp [lastN, h]

theorem colN_val (a : Fin n) : colN μ lam hn a = compCol μ lam hn a := colN_of_lt μ lam hn a a.isLt

theorem firstN_val (a : Fin n) : firstN μ lam hn a = firstRow μ lam hn a :=
  firstN_of_lt μ lam hn a a.isLt

theorem lastN_val (a : Fin n) : lastN μ lam hn a = lastRow μ lam hn a :=
  lastN_of_lt μ lam hn a a.isLt

theorem gapSum_gapE (v : Fin n) :
    gapSum μ lam hn (gapE v) = wt2 1 (firstN μ lam hn v - lastN μ lam hn v) := by
  rw [gapE, map_add, gapSum_single, gapSum_single, one_smul, one_smul, gapVal, gapVal, wt2_add]
  congr 1
  ring

theorem gapSum_gapF (v : Fin n) :
    gapSum μ lam hn (gapF v) =
      (if 0 < (v : ℕ) then
        wt2 (colN μ lam hn v - colN μ lam hn ((v : ℕ) - 1) - 1)
          (lastN μ lam hn v - firstN μ lam hn ((v : ℕ) - 1) + 1) else 0) + wt2 0 (-1) := by
  rw [gapF, map_add, gapSum_single, gapSum_single, one_smul, one_smul]
  rfl

end Gap

/-! ### Sums over components and telescoping -/

/-- A sum over the components `v : Fin n` satisfying `P` is a sum over their indices in `ℕ`. -/
theorem sum_fin_filter {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (G : ℕ → M)
    (hfG : ∀ v, f v = G v) (P : Fin n → Prop) [DecidablePred P] (t : Finset ℕ)
    (ht : ∀ m, m ∈ t ↔ ∃ h : m < n, P ⟨m, h⟩) :
    ∑ v ∈ Finset.univ.filter P, f v = ∑ m ∈ t, G m := by
  have ht' : t = (Finset.univ.filter P).map Fin.valEmbedding := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, ht]
    constructor
    · rintro ⟨h, hP⟩
      exact ⟨⟨m, h⟩, hP, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.isLt, hv⟩
  rw [ht', Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => hfG v

theorem wt2_sum {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    ∑ i ∈ s, wt2 (a i) (b i) = wt2 (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp [wt2]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih,
      wt2_add]

theorem tele_col (C : ℕ → ℤ) (j : ℕ) :
    ∑ _m ∈ Finset.range j, (1 : ℤ) + ∑ m ∈ Finset.Ico 1 (j + 1), (C m - C (m - 1) - 1) =
      C j - C 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    linarith

theorem tele_row (F L : ℕ → ℤ) (j : ℕ) :
    ∑ m ∈ Finset.range j, (F m - L m) + ∑ m ∈ Finset.Ico 1 (j + 1), (L m - F (m - 1)) =
      L j - L 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    linarith

section Gap2

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The sum over the components `0 < v ≤ i` of `gapSum (gapF v)`. -/
theorem sum_gapF (P : Fin n → Prop) [DecidablePred P] (j : ℕ)
    (ht : ∀ m, m ∈ Finset.Ico 1 (j + 1) ↔ ∃ h : m < n, P ⟨m, h⟩) :
    ∑ v ∈ Finset.univ.filter P, gapSum μ lam hn (gapF v) =
      wt2 (∑ m ∈ Finset.Ico 1 (j + 1), (colN μ lam hn m - colN μ lam hn (m - 1) - 1))
        (∑ m ∈ Finset.Ico 1 (j + 1), (lastN μ lam hn m - firstN μ lam hn (m - 1))) := by
  rw [sum_fin_filter _ (fun m => (if 0 < m then
      wt2 (colN μ lam hn m - colN μ lam hn (m - 1) - 1)
        (lastN μ lam hn m - firstN μ lam hn (m - 1) + 1) else 0) + wt2 0 (-1))
      (fun v => gapSum_gapF μ lam hn v) P _ ht, ← wt2_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := by simp only [Finset.mem_Ico] at hm; omega
  simp only [hm0, ↓reduceIte, wt2_add]
  congr 1 <;> ring

theorem sum_gapE (P : Fin n → Prop) [DecidablePred P] (t : Finset ℕ)
    (ht : ∀ m, m ∈ t ↔ ∃ h : m < n, P ⟨m, h⟩) :
    ∑ v ∈ Finset.univ.filter P, gapSum μ lam hn (gapE v) =
      wt2 (∑ _m ∈ t, (1 : ℤ)) (∑ m ∈ t, (firstN μ lam hn m - lastN μ lam hn m)) := by
  rw [sum_fin_filter _ (fun m => wt2 1 (firstN μ lam hn m - lastN μ lam hn m))
      (fun v => gapSum_gapE μ lam hn v) P t ht, wt2_sum]

/-- **The gap counts give the shifted zeta characters**: for every basis element `b` of `Wt n`,
`gapSum (gapImg b)` is the value of `gapHom` at `b`, with `a₀ = 0`. The proof telescopes the sums
of `gapImg`. -/
theorem gapSum_gapImg (h0 : 0 < n) (b : GBasis n) :
    gapSum μ lam hn (gapImg b) = gapHom μ lam hn ⟨0, h0⟩ (Finsupp.single b 1) := by
  have hc0 := colN_of_lt μ lam hn 0 h0
  have hl0 := lastN_of_lt μ lam hn 0 h0
  rcases b with i | j | _
  · rw [gapImg, map_add, map_sum, map_sum,
      sum_gapE μ lam hn _ (Finset.range (i + 1)) (fun m => by
        simp only [Finset.mem_range, Fin.le_def]
        constructor
        · intro hm; exact ⟨by omega, by omega⟩
        · rintro ⟨-, hm⟩; omega),
      sum_gapF μ lam hn _ i (fun m => by
        simp only [Finset.mem_Ico, Fin.le_def]
        constructor
        · intro hm; exact ⟨by omega, by omega, by omega⟩
        · rintro ⟨-, h1, h2⟩; omega), wt2_add]
    show _ = gapHom μ lam hn ⟨0, h0⟩ (row i)
    rw [gapHom, KTT.gHom_row, zetaHom, KTT.gHom_row, KTT.gHom_col, wt2_add, ← hc0, ← hl0,
      ← colN_val μ lam hn i, ← firstN_val μ lam hn i]
    have h1 := tele_col (colN μ lam hn) i
    have h2 := tele_row (firstN μ lam hn) (lastN μ lam hn) i
    simp only [Finset.sum_range_succ]
    congr 1 <;> linarith
  · rw [gapImg, map_sub, map_neg, map_sum, map_sum,
      sum_gapE μ lam hn _ (Finset.range j) (fun m => by
        simp only [Finset.mem_range, Fin.lt_def]
        constructor
        · intro hm; exact ⟨by omega, by omega⟩
        · rintro ⟨-, hm⟩; omega),
      sum_gapF μ lam hn _ j (fun m => by
        simp only [Finset.mem_Ico, Fin.le_def]
        constructor
        · intro hm; exact ⟨by omega, by omega, by omega⟩
        · rintro ⟨-, h1, h2⟩; omega), wt2_neg, wt2_sub]
    show _ = gapHom μ lam hn ⟨0, h0⟩ (col j)
    rw [gapHom, KTT.gHom_col, zetaHom, KTT.gHom_col, KTT.gHom_col, wt2_sub, ← hc0, ← hl0,
      ← colN_val μ lam hn j, ← lastN_val μ lam hn j]
    have h1 := tele_col (colN μ lam hn) j
    have h2 := tele_row (firstN μ lam hn) (lastN μ lam hn) j
    congr 1 <;> linarith
  · rw [show (Finsupp.single GBasis.beta 1 : Wt n) = bet from rfl, gapHom, KTT.gHom_bet]
    simp only [gapImg]
    rw [map_sub, gapSum_single, gapSum_single, one_smul, one_smul]
    simp only [gapVal, wt2_sub]
    norm_num

/-- **`gapHom` is the gap form followed by the gap counts**: `gapHom γ = gapSum (gapForm γ)`. -/
theorem gapHom_eq_gapSum (h0 : 0 < n) (γ : Wt n) :
    gapHom μ lam hn ⟨0, h0⟩ γ = gapSum μ lam hn (gapForm γ) := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [gapForm]
  | add f g hf hg =>
    rw [map_add, hf, hg, gapForm, gapForm, gapForm,
      Finsupp.sum_add_index' (h := fun b k => k • gapImg b) (fun b => zero_smul ℤ (gapImg b))
        (fun b k₁ k₂ => add_smul k₁ k₂ (gapImg b)), map_add]
  | single b k =>
    rw [gapForm, Finsupp.sum_single_index (h := fun b k => k • gapImg b) (zero_smul ℤ (gapImg b)),
      map_zsmul, gapSum_gapImg μ lam hn h0,
      ← map_zsmul]
    congr 1
    simp

theorem gapVal_nonneg (hs : KTT.IsVerticalStrip μ lam) (v : GapVar n) :
    0 ≤ gapVal μ lam hn v TBasis.e1 ∧ gapVal μ lam hn v TBasis.e2 ≤ 0 := by
  cases v with
  | ell i =>
    have := firstRow_le_lastRow μ lam hn i
    simp only [gapVal, wt2, Finsupp.add_apply, Finsupp.single_apply, firstN_of_lt μ lam hn i i.isLt,
      lastN_of_lt μ lam hn i i.isLt, Fin.eta]
    simp
    omega
  | omega j =>
    simp only [gapVal]
    split_ifs with hj
    · have hlt : (⟨(j : ℕ) - 1, by omega⟩ : Fin n) < j := by rw [Fin.lt_def]; simp; omega
      have h1 := compCol_strictMono μ lam hn hlt
      have h2 := lastRow_lt_firstRow μ lam hn hs hlt
      rw [colN_of_lt μ lam hn j j.isLt, colN_of_lt μ lam hn _ (by omega),
        lastN_of_lt μ lam hn j j.isLt, firstN_of_lt μ lam hn _ (by omega)]
      simp only [Fin.eta, wt2, Finsupp.add_apply, Finsupp.single_apply]
      simp
      omega
    · simp
  | alpha => simp [gapVal, wt2]
  | theta => simp [gapVal, wt2]

/-- **A nonnegative gap form has a value `q^a t^b` with `a, b ≥ 0`** at the shifted zeta characters
of an L-shaped triple: `0 ≤ gapHom(γ)₁` and `gapHom(γ)₂ ≤ 0`. -/
theorem gapHom_nonneg_of_isGapNonneg (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) {γ : Wt n}
    (hγ : IsGapNonneg γ) :
    0 ≤ gapHom μ lam hn ⟨0, h0⟩ γ TBasis.e1 ∧ gapHom μ lam hn ⟨0, h0⟩ γ TBasis.e2 ≤ 0 := by
  rw [gapHom_eq_gapSum μ lam hn h0, gapSum, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  constructor
  · refine Finset.sum_nonneg fun v _ => ?_
    simp only [zmultiplesHom_apply, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hγ v) (gapVal_nonneg μ lam hn hs v).1
  · refine Finset.sum_nonpos fun v _ => ?_
    simp only [zmultiplesHom_apply, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hγ v) (gapVal_nonneg μ lam hn hs v).2

/-! ### The hooks at the zeta characters -/

/-- A plane weight `w` with `0 ≤ w₁`, `w₂ ≤ 0` and `w ≠ 0`: its character `q^{w₁} t^{-w₂}` is a
monomial `q^x t^y` with `x, y ≥ 0`, not both `0`. -/
def IsHookWt (w : TBasis →₀ ℤ) : Prop :=
  0 ≤ w TBasis.e1 ∧ w TBasis.e2 ≤ 0 ∧ (w TBasis.e1 ≠ 0 ∨ w TBasis.e2 ≠ 0)

theorem isHookWt_wt2 {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsHookWt (wt2 a b) := by
  simpa [IsHookWt, wt2] using ⟨ha, hb, hab⟩

/-- **The hooks at the zeta characters.** At an L-shaped triple, every lattice hook `hookOf m` has
a value `q^x t^y` with `x, y ≥ 0`, not both `0`. With `zetaTt`, `t_ij ↦ (c_i - c_j + 1, f_i - ℓ_j)`;
the columns `c_a` increase, `f_a ≤ ℓ_a`, and `ℓ_b < f_a` for `a < b` (`lastRow_lt_firstRow`). The
pivot has the value `(1, 1 - (k + 2))` (`zetaHp`). This is the Macdonald analogue of `gapNonneg`
(`ZetaLinkGap.lean`). -/
theorem isHookWt_zetaHom_hookOf {k : ℕ} (hL : LShaped μ lam k) (m : Coord n) :
    IsHookWt (zetaHom μ lam hn (hookOf m)) := by
  obtain ⟨hs, hsize, -⟩ := hL
  have hmono := compCol_strictMono μ lam hn
  have hF := firstRow_le_lastRow μ lam hn
  have hbet : zetaHom μ lam hn bet = wt2 1 1 := by rw [zetaHom, KTT.gHom_bet]
  cases m with
  | A i j =>
    show IsHookWt (zetaHom μ lam hn (hookU i j))
    unfold hookU
    split_ifs with hji
    · rw [zetaTt]
      have h1 := hmono.monotone hji
      rcases hji.eq_or_lt with h | h
      · subst h
        have := hF j
        exact isHookWt_wt2 (by omega) (by omega) (Or.inl (by omega))
      · have := lastRow_lt_firstRow μ lam hn hs h
        have := hF i
        have := hF j
        exact isHookWt_wt2 (by omega) (by omega) (Or.inl (by omega))
    · rw [not_le] at hji
      rw [map_neg, zetaTt, wt2_neg]
      have := hmono hji
      have := lastRow_lt_firstRow μ lam hn hs hji
      exact isHookWt_wt2 (by omega) (by omega) (Or.inr (by omega))
  | B j i =>
    show IsHookWt (zetaHom μ lam hn (hookL i j))
    unfold hookL
    split_ifs with hji
    · rw [map_sub, zetaTt, hbet, wt2_sub]
      have h1 := hmono.monotone hji
      rcases hji.eq_or_lt with h | h
      · subst h
        have := hF j
        exact isHookWt_wt2 (by omega) (by omega) (Or.inr (by omega))
      · have := lastRow_lt_firstRow μ lam hn hs h
        have := hF i
        have := hF j
        exact isHookWt_wt2 (by omega) (by omega) (Or.inr (by omega))
    · rw [not_le] at hji
      rw [map_sub, zetaTt, hbet, wt2_sub]
      have := hmono hji
      have := lastRow_lt_firstRow μ lam hn hs hji
      exact isHookWt_wt2 (by omega) (by omega) (Or.inl (by omega))
  | Bp =>
    show IsHookWt (zetaHom μ lam hn (hookLp n))
    rw [zetaHp μ lam n hn hs]
    have : lam.size - μ.size = k + 2 := by omega
    rw [this]
    exact isHookWt_wt2 (by omega) (by omega) (Or.inl (by omega))

end Gap2

/-! ## `KWindowNonneg` at the zeta characters -/

section Specialize

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- **`KWindowNonneg` at the zeta characters** (ours). If `Geo.KWindowNonneg n` holds, then at every
L-shaped triple with `n` strip columns, `𝒦(𝒫_n)(ζ_T)` is a signed monomial times a hook-form
nonnegative element of `ℚ(q, t)` (`HookNonneg`). The specialization is taken at the shifted zeta
characters `gapHom` (`kWindowNonneg_specialize`), where `𝒦(𝒫_n)` is unchanged (`kEvalP_gapHom`),
each term `e^E` with `E` a nonnegative gap form is `q^a t^b` with `a, b ≥ 0`
(`gapHom_nonneg_of_isGapNonneg`), and each hook is `q^x t^y` with `x, y ≥ 0`, not both `0`
(`isHookWt_zetaHom_hookOf`, `gapHom_hookOf`). -/
theorem kEvalP_hookNonneg_of_kWindowNonneg {k : ℕ} (hK : KWindowNonneg n) (hL : LShaped μ lam k) :
    ∃ m : QQt, SignedMono m ∧ HookNonneg (m * kEvalP n (zetaHom μ lam hn)) := by
  have h3 : 3 ≤ n := hn ▸ hL.2.2
  have h0 : 0 < n := by omega
  obtain ⟨s, c, hs, hid⟩ :=
    kWindowNonneg_specialize (by omega) hK (kChar (gapHom μ lam hn ⟨0, h0⟩))
  rw [← kEvalP_eq_finsum_kChar, kEvalP_gapHom] at hid
  refine ⟨(-1 : QQt) ^ (n ^ 2 + 1) * (eps n : QQt) *
    kChar (gapHom μ lam hn ⟨0, h0⟩) (.ofAdd (EW n + hookLp n)), ?_, ?_⟩
  · refine ((SignedMono.neg_one_pow _).mul ?_).mul (signedMono_kChar _ _)
    rw [eps]
    push_cast
    exact SignedMono.neg_one_pow _
  · rw [hid]
    refine HookNonneg.sum _ _ fun p hp => ?_
    rw [mul_assoc]
    refine HookNonneg.natCast_mul _ ?_
    obtain ⟨hgap, -, -⟩ := hs p hp
    obtain ⟨hE1, hE2⟩ := gapHom_nonneg_of_isGapNonneg μ lam hn hL.1 h0 hgap
    have hh : ∀ m' : Coord n, IsHookWt (gapHom μ lam hn ⟨0, h0⟩ (hookOf m')) := fun m' => by
      rw [gapHom_hookOf]
      exact isHookWt_zetaHom_hookOf μ lam hn hL m'
    rw [kChar_eq_of_nonneg _ _ hE1 hE2,
      Finset.prod_congr rfl fun m' _ => by rw [kChar_eq_of_nonneg _ _ (hh m').1 (hh m').2.1]]
    apply HookNonneg.term
    intro m' _ hz
    simp only [Prod.mk_eq_zero, Int.toNat_eq_zero] at hz
    obtain ⟨h1, h2, h3⟩ := hh m'
    omega

/-- **The core-formula reduction of nonnegativity, at the L-shaped triples** (ours). If
`Geo.KWindowNonneg n` holds, then at every L-shaped triple `T = (μ, (2, 1^k); λ)` with `n` strip
columns, the Macdonald coefficient divided by the exterior and observer factors,
`G_T / (F_T O_T)`, is a signed monomial times a hook-form nonnegative element of `ℚ(q, t)`
(`HookNonneg`). It combines `kMacLink` with `kEvalP_hookNonneg_of_kWindowNonneg`. -/
theorem macPair_hook21_hookNonneg_of_kWindowNonneg {k : ℕ} (hK : KWindowNonneg n)
    (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q) (hL : LShaped μ lam k) :
    ∃ m : QQt, SignedMono m ∧
      HookNonneg (m * (macPair macQ macT Q μ (hook21 k) lam /
        (extProdMac μ lam hn k * obsMac μ lam hn k))) := by
  obtain ⟨ε, i, j, hε, hG⟩ := kMacLink Q hQ μ lam k n hn hL
  obtain ⟨m, hm, hH⟩ := kEvalP_hookNonneg_of_kWindowNonneg μ lam hn hK hL
  have hFO := extProdMac_obsMac_ne_zero μ lam k n hn
  set x : QQt := (ε : QQt) * macQ ^ i * macT ^ j with hx
  have hsm : SignedMono x := ⟨ε, i, j, hε, rfl⟩
  have hne : x ≠ 0 := by
    rw [hx]
    rcases hε with rfl | rfl <;> simp [zpow_ne_zero, macQ_ne_zero, macT_ne_zero]
  have key : x * extProdMac μ lam hn k * obsMac μ lam hn k * kEvalP n (zetaHom μ lam hn) /
      (extProdMac μ lam hn k * obsMac μ lam hn k) = x * kEvalP n (zetaHom μ lam hn) := by
    rw [div_eq_iff hFO]
    ring
  refine ⟨m * x⁻¹, hm.mul hsm.inv, ?_⟩
  convert hH using 1
  rw [hG, key, mul_assoc, ← mul_assoc x⁻¹, inv_mul_cancel₀ hne, one_mul]

end Specialize

end

end Zeta

end UnionCorr
