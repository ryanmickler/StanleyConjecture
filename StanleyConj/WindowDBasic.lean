import Mathlib

/-!
# Quotients of products of linear forms in `ε₁, ε₂`

Infrastructure for the identity (D) of Jack windowing for general triples (`WindowDDefs.lean`,
`WindowDMain.lean`).

A linear form `a ε₁ + b ε₂` with integer coefficients is the pair `(a, b) : ℤ × ℤ`. Every
rational function in the proof of (D) is a quotient of two products of linear forms. It is
represented by the multiset of the factors of its numerator and the multiset of the factors of
its denominator (`Ratio`). Two quotients `r, s` represent the same rational function when
`r.num + s.den = s.num + r.den` as multisets (`r ≈ s`). This implies equality of the rational
functions after cross-multiplication, and it is stronger, since a factor `p` and the factor
`-p` are different. The value in a field is in `WindowDEval.lean`.

For the proofs a quotient is replaced by its divisor `toDiv r : ℤ × ℤ → ℤ`, the multiplicity
of each linear form in the numerator minus that in the denominator. `r ≈ s` holds exactly
when the divisors agree (`equiv_iff_toDiv`). The divisors form an additive group, in which
the telescoping products of the proof of (D) are telescoping sums.

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026),
§65.6: the quotient `κ(t)`, the quotient `lc_z(f)`, and the telescoping products.
-/

namespace UnionCorr.Windowing

open Finset

/-- A linear form `a ε₁ + b ε₂` with integer coefficients, written as the pair `(a, b)`. -/
abbrev LinForm := ℤ × ℤ

/-- The linear form `ε₁`. -/
def eps1 : LinForm := (1, 0)

/-- The linear form `ε₂`. -/
def eps2 : LinForm := (0, 1)

/-- The linear form `β = ε₁ + ε₂`. -/
def beta : LinForm := (1, 1)

/-- The degree `d(b) = c ε₁ + r ε₂` of the box `b = (r, c)` in row `r` and column `c`
(rows and columns numbered from `0`). -/
def deg (b : ℕ × ℕ) : LinForm := ((b.2 : ℤ), (b.1 : ℤ))

/-- A quotient of two products of linear forms: `num` is the multiset of the factors of the
numerator and `den` the multiset of the factors of the denominator. -/
@[ext] structure Ratio where
  /-- The factors of the numerator. -/
  num : Multiset LinForm
  /-- The factors of the denominator. -/
  den : Multiset LinForm

namespace Ratio

/-- The product of two quotients: the factors of the numerators and of the denominators
are put together. -/
def mul (r s : Ratio) : Ratio := ⟨r.num + s.num, r.den + s.den⟩

instance : CommMonoid Ratio where
  mul := mul
  one := ⟨0, 0⟩
  mul_assoc _ _ _ := Ratio.ext (add_assoc _ _ _) (add_assoc _ _ _)
  one_mul _ := Ratio.ext (zero_add _) (zero_add _)
  mul_one _ := Ratio.ext (add_zero _) (add_zero _)
  mul_comm _ _ := Ratio.ext (add_comm _ _) (add_comm _ _)

/-- The numerator factors of `r * s` are those of `r` together with those of `s`. -/
@[simp] lemma num_mul (r s : Ratio) : (r * s).num = r.num + s.num := rfl
/-- The denominator factors of `r * s` are those of `r` together with those of `s`. -/
@[simp] lemma den_mul (r s : Ratio) : (r * s).den = r.den + s.den := rfl
@[simp] lemma num_one : (1 : Ratio).num = 0 := rfl
@[simp] lemma den_one : (1 : Ratio).den = 0 := rfl

lemma num_prod {ι : Type*} (s : Finset ι) (f : ι → Ratio) :
    (∏ x ∈ s, f x).num = ∑ x ∈ s, (f x).num := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, num_mul, ih]

/-- The denominator factors of a finite product of quotients are the sum of the multisets of
denominator factors. -/
lemma den_prod {ι : Type*} (s : Finset ι) (f : ι → Ratio) :
    (∏ x ∈ s, f x).den = ∑ x ∈ s, (f x).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, den_mul, ih]

/-- `r ≈ s`: the quotients `r` and `s` represent the same rational function, in the form
`r.num · s.den = s.num · r.den` as an equality of multisets of factors. -/
def Equiv (r s : Ratio) : Prop := r.num + s.den = s.num + r.den

instance : HasEquiv Ratio := ⟨Equiv⟩

/-- `r ≈ s` holds exactly when `r.num + s.den = s.num + r.den` as multisets. -/
lemma equiv_def {r s : Ratio} : r ≈ s ↔ r.num + s.den = s.num + r.den := Iff.rfl

end Ratio

/-- A divisor: an integer multiplicity for each linear form. -/
abbrev Div := LinForm → ℤ

/-- The divisor of a multiset of linear forms: the multiplicity of each linear form. -/
def cnt : Multiset LinForm →+ Div where
  toFun m v := (m.count v : ℤ)
  map_zero' := by funext v; simp
  map_add' m n := by funext v; simp [Multiset.count_add]

@[simp] lemma cnt_apply (m : Multiset LinForm) (v : LinForm) : cnt m v = (m.count v : ℤ) := rfl

/-- The divisor of the single linear form `v`. -/
def dirac (v : LinForm) : Div := Pi.single v 1

lemma dirac_apply (v w : LinForm) : dirac v w = if w = v then 1 else 0 := by
  simp [dirac, Pi.single_apply]

/-- The divisor of the one-element multiset `{v}` is `dirac v`. -/
@[simp] lemma cnt_singleton (v : LinForm) : cnt {v} = dirac v := by
  funext w; simp [dirac_apply, Multiset.count_singleton]

lemma cnt_cons (v : LinForm) (m : Multiset LinForm) : cnt (v ::ₘ m) = dirac v + cnt m := by
  rw [← Multiset.singleton_add, map_add, cnt_singleton]

/-- The divisor of the multiset `{v, w}` is `dirac v + dirac w`. -/
lemma cnt_pair (v w : LinForm) : cnt {v, w} = dirac v + dirac w := by
  rw [Multiset.insert_eq_cons, cnt_cons, cnt_singleton]

/-- Two multisets of linear forms with the same divisor are equal. -/
lemma cnt_injective {m n : Multiset LinForm} (h : cnt m = cnt n) : m = n := by
  ext v
  have := congrFun h v
  simp only [cnt_apply, Nat.cast_inj] at this
  exact this

/-- The divisor of the multiset of the values `f x`, `x ∈ s`, is `∑_{x ∈ s} dirac (f x)`. -/
lemma cnt_map_finset {ι : Type*} (s : Finset ι) (f : ι → LinForm) :
    cnt (s.val.map f) = ∑ x ∈ s, dirac (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, cnt_cons, ih, sum_insert ha]

namespace Ratio

/-- The divisor of a quotient: the multiplicity of each linear form in the numerator minus
its multiplicity in the denominator. -/
def toDiv (r : Ratio) : Div := cnt r.num - cnt r.den

/-- `r ≈ s` holds exactly when `r` and `s` have the same divisor. -/
lemma equiv_iff_toDiv {r s : Ratio} : r ≈ s ↔ r.toDiv = s.toDiv := by
  rw [equiv_def, toDiv, toDiv, sub_eq_sub_iff_add_eq_add]
  constructor
  · intro h; simpa only [map_add] using congrArg cnt h
  · intro h; apply cnt_injective; simpa only [map_add] using h

/-- The divisor of a product of quotients is the sum of the divisors. -/
@[simp] lemma toDiv_mul (r s : Ratio) : (r * s).toDiv = r.toDiv + s.toDiv := by
  simp only [toDiv, num_mul, den_mul, map_add]; abel

/-- The divisor of the quotient `1` (no factors) is `0`. -/
@[simp] lemma toDiv_one : (1 : Ratio).toDiv = 0 := by simp [toDiv]

/-- The divisor of a finite product of quotients is the sum of the divisors. -/
lemma toDiv_prod {ι : Type*} (s : Finset ι) (f : ι → Ratio) :
    (∏ x ∈ s, f x).toDiv = ∑ x ∈ s, (f x).toDiv := by
  simp only [toDiv, num_prod, den_prod, map_sum, sum_sub_distrib]

/-- The divisor of the quotient with numerator factors `n` and denominator factors `d` is
`cnt n - cnt d`. -/
lemma toDiv_mk (n d : Multiset LinForm) : (⟨n, d⟩ : Ratio).toDiv = cnt n - cnt d := rfl

/-- `r ≈ r`. -/
@[refl] lemma equiv_refl (r : Ratio) : r ≈ r := equiv_iff_toDiv.2 rfl

/-- `r ≈ s` implies `s ≈ r`. -/
@[symm] lemma equiv_symm {r s : Ratio} (h : r ≈ s) : s ≈ r :=
  equiv_iff_toDiv.2 (equiv_iff_toDiv.1 h).symm

/-- `r ≈ s` and `s ≈ t` imply `r ≈ t`. -/
@[trans] lemma equiv_trans {r s t : Ratio} (h : r ≈ s) (h' : s ≈ t) : r ≈ t :=
  equiv_iff_toDiv.2 ((equiv_iff_toDiv.1 h).trans (equiv_iff_toDiv.1 h'))

lemma equiv_mul {r r' s s' : Ratio} (h : r ≈ r') (h' : s ≈ s') : r * s ≈ r' * s' := by
  rw [equiv_iff_toDiv] at *; simp [h, h']

/-- The quotient `lc_z(f)` of `positivity_notes.md`, §65.6: each recorded linear form `p` of `f`
(standing for the factor `p - w` in a variable `w`) is replaced by `p - z`, the value of that
factor at `w = z`, and the factors equal to `0` are removed, in the numerator and in the
denominator. -/
def lc (f : Ratio) (z : LinForm) : Ratio :=
  ⟨(f.num.map (· - z)).filter (· ≠ 0), (f.den.map (· - z)).filter (· ≠ 0)⟩

end Ratio

/-- `lc_z` on divisors: the multiplicity of `v ≠ 0` is that of `v + z`, and `0` has
multiplicity `0`. -/
def lcD (D : Div) (z : LinForm) : Div := fun v => if v = 0 then 0 else D (v + z)

lemma cnt_lc (m : Multiset LinForm) (z : LinForm) :
    cnt ((m.map (· - z)).filter (· ≠ 0)) = lcD (cnt m) z := by
  funext v
  simp only [cnt_apply, lcD, Multiset.count_filter]
  by_cases hv : v = 0
  · simp [hv]
  · have h := Multiset.count_map_eq_count' (· - z) m (sub_left_injective) (v + z)
    simp only [add_sub_cancel_right] at h
    simp [hv, h]

/-- The divisor of `lc_z(f)` is `lcD` of the divisor of `f` at `z`. -/
lemma Ratio.toDiv_lc (f : Ratio) (z : LinForm) : (f.lc z).toDiv = lcD f.toDiv z := by
  simp only [Ratio.toDiv, Ratio.lc, cnt_lc]
  funext v; simp only [lcD, Pi.sub_apply]; split_ifs <;> simp

/-- `lcD` at `z` is additive: `lcD (D + D') z = lcD D z + lcD D' z`. -/
lemma lcD_add (D D' : Div) (z : LinForm) : lcD (D + D') z = lcD D z + lcD D' z := by
  funext v; simp only [lcD, Pi.add_apply]; split_ifs <;> simp

/-- `lcD (D - D') z = lcD D z - lcD D' z`. -/
lemma lcD_sub (D D' : Div) (z : LinForm) : lcD (D - D') z = lcD D z - lcD D' z := by
  funext v; simp only [lcD, Pi.sub_apply]; split_ifs <;> simp

lemma lcD_zero (z : LinForm) : lcD 0 z = 0 := by
  funext v; simp only [lcD, Pi.zero_apply]; split_ifs <;> rfl

lemma lcD_sum {ι : Type*} (s : Finset ι) (D : ι → Div) (z : LinForm) :
    lcD (∑ i ∈ s, D i) z = ∑ i ∈ s, lcD (D i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lcD_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, lcD_add, ih]

/-- For `p ≠ z`, `lcD` at `z` sends `dirac p` to `dirac (p - z)`. -/
lemma lcD_dirac_of_ne {p z : LinForm} (h : p ≠ z) : lcD (dirac p) z = dirac (p - z) := by
  funext v
  simp only [lcD, dirac_apply]
  by_cases hv : v = 0
  · have : (0 : LinForm) ≠ p - z := fun h' => h (sub_eq_zero.1 h'.symm)
    simp [hv, this]
  · have : (v + z = p) ↔ (v = p - z) := eq_sub_iff_add_eq.symm
    simp [hv, this]

lemma lcD_dirac_self (p : LinForm) : lcD (dirac p) p = 0 := by
  funext v
  simp only [lcD, dirac_apply, Pi.zero_apply]
  by_cases hv : v = 0
  · simp [hv]
  · have : v + p ≠ p := by intro h; apply hv; simpa using h
    simp [hv, this]

lemma lcD_dirac (p z : LinForm) : lcD (dirac p) z = if p = z then 0 else dirac (p - z) := by
  by_cases h : p = z
  · subst h; rw [if_pos rfl, lcD_dirac_self]
  · rw [if_neg h, lcD_dirac_of_ne h]

/-- Translation of a divisor by `u`: `shiftD u D` has at `v` the multiplicity of `D` at `v - u`,
so the multiplicity of `D` at `v` becomes the multiplicity of `shiftD u D` at `v + u`. -/
def shiftD (u : LinForm) (D : Div) : Div := fun v => D (v - u)

/-- Translation by `u` is additive on divisors. -/
lemma shiftD_add (u : LinForm) (D D' : Div) : shiftD u (D + D') = shiftD u D + shiftD u D' :=
  rfl

lemma shiftD_sub (u : LinForm) (D D' : Div) : shiftD u (D - D') = shiftD u D - shiftD u D' :=
  rfl

/-- Translation by `u` commutes with finite sums of divisors. -/
lemma shiftD_sum {ι : Type*} (s : Finset ι) (D : ι → Div) (u : LinForm) :
    shiftD u (∑ i ∈ s, D i) = ∑ i ∈ s, shiftD u (D i) := by
  funext v; simp [shiftD, Finset.sum_apply]

/-- Translation by `u` sends `dirac p` to `dirac (p + u)`. -/
lemma shiftD_dirac (u p : LinForm) : shiftD u (dirac p) = dirac (p + u) := by
  funext v; simp only [shiftD, dirac_apply]
  have : (v - u = p) ↔ (v = p + u) := sub_eq_iff_eq_add
  simp [this]

/-- `lcD` of the translate of `D` by `u`, at `z + u`, is `lcD D z`. -/
lemma lcD_shiftD (u z : LinForm) (D : Div) : lcD (shiftD u D) (z + u) = lcD D z := by
  funext v; simp only [lcD, shiftD]
  split_ifs
  · rfl
  · rw [← add_assoc, add_sub_cancel_right]

/-- The divisor with the coordinates of every linear form exchanged (`ε₁ ↔ ε₂`). -/
def swapD (D : Div) : Div := fun v => D v.swap

/-- The exchange `ε₁ ↔ ε₂` is additive on divisors. -/
lemma swapD_add (D D' : Div) : swapD (D + D') = swapD D + swapD D' := rfl

/-- The exchange `ε₁ ↔ ε₂` commutes with differences of divisors. -/
lemma swapD_sub (D D' : Div) : swapD (D - D') = swapD D - swapD D' := rfl

/-- The exchange `ε₁ ↔ ε₂` commutes with finite sums of divisors. -/
lemma swapD_sum {ι : Type*} (s : Finset ι) (D : ι → Div) :
    swapD (∑ i ∈ s, D i) = ∑ i ∈ s, swapD (D i) := by
  funext v; simp [swapD, Finset.sum_apply]

/-- The exchange `ε₁ ↔ ε₂` sends `dirac p` to `dirac` of the swapped linear form. -/
lemma swapD_dirac (p : LinForm) : swapD (dirac p) = dirac p.swap := by
  funext v; simp only [swapD, dirac_apply]
  have : (v.swap = p) ↔ (v = p.swap) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [this]

/-- The exchange `ε₁ ↔ ε₂` applied twice is the identity on divisors. -/
lemma swapD_swapD (D : Div) : swapD (swapD D) = D := by
  funext v; simp [swapD]

/-- `lcD` commutes with the exchange `ε₁ ↔ ε₂`: `lcD (swapD D)` at the swapped `z` is
`swapD (lcD D z)`. -/
lemma lcD_swapD (z : LinForm) (D : Div) : lcD (swapD D) z.swap = swapD (lcD D z) := by
  funext v
  simp only [lcD, swapD, Prod.swap_add]
  have : (v = 0) ↔ (v.swap = 0) := by
    constructor
    · rintro rfl; rfl
    · intro h; rw [← Prod.swap_swap v, h]; rfl
  simp only [this, Prod.swap_swap]

/-- The divisor of `κ(t) = (t + ε₁)(t + ε₂)/(t (t + β))`. -/
def kd (t : LinForm) : Div := dirac (t + eps1) + dirac (t + eps2) - dirac t - dirac (t + beta)

/-- `κ(t) = (t + ε₁)(t + ε₂)/(t (t + β))`. -/
def kappa (t : LinForm) : Ratio := ⟨{t + eps1, t + eps2}, {t, t + beta}⟩

/-- The divisor of the quotient `κ(t)` is `kd t`. -/
lemma toDiv_kappa (t : LinForm) : (kappa t).toDiv = kd t := by
  simp only [kappa, Ratio.toDiv_mk, cnt_pair, kd]; abel

/-- The exchange `ε₁ ↔ ε₂` sends the divisor of `κ(t)` to the divisor of `κ` at the swapped
`t`. -/
lemma swapD_kd (t : LinForm) : swapD (kd t) = kd t.swap := by
  simp only [kd, swapD_add, swapD_sub, swapD_dirac, Prod.swap_add]
  have h1 : eps1.swap = eps2 := rfl
  have h2 : eps2.swap = eps1 := rfl
  have h3 : beta.swap = beta := rfl
  rw [h1, h2, h3]; abel

/-- Translation by `u` sends the divisor of `κ(t)` to the divisor of `κ(t + u)`. -/
lemma shiftD_kd (u t : LinForm) : shiftD u (kd t) = kd (t + u) := by
  simp only [kd, shiftD_add, shiftD_sub, shiftD_dirac]
  simp only [add_right_comm _ u]

/-! ### Telescoping -/

/-- For `m ≤ n`, the telescoping sum `∑_{m ≤ k < n} (g k - g (k + 1))` of divisors is
`g m - g n`. -/
lemma tele_Ico (g : ℕ → Div) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Ico m n, (g k - g (k + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [sum_Ico_succ_top hmn, ih]; abel

lemma dirac_eq {v w : LinForm} (h : v = w) : dirac v = dirac w := by rw [h]

/-- The product of `κ` over a segment of a row telescopes: for `m ≤ n`, the divisor
`∑_{m ≤ j < n} kd(a - j, b)` is
`[(a-m+1, b)] - [(a-n+1, b)] - [(a-m+1, b+1)] + [(a-n+1, b+1)]`, where `[v] = dirac v`. -/
lemma sum_kd_row (a b : ℤ) {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ Ico m n, kd ((a - j, b)) =
      dirac (a - m + 1, b) - dirac (a - n + 1, b) - dirac (a - m + 1, b + 1)
        + dirac (a - n + 1, b + 1) := by
  have key : ∀ j : ℕ, kd ((a - j, b)) =
      (dirac (a - j + 1, b) - dirac (a - ((j + 1 : ℕ) : ℤ) + 1, b)) -
      (dirac (a - j + 1, b + 1) - dirac (a - ((j + 1 : ℕ) : ℤ) + 1, b + 1)) := by
    intro j
    have e1 : (a - (j : ℤ), b) + eps1 = (a - j + 1, b) := by simp [eps1]
    have e2 : (a - (j : ℤ), b) + eps2 = (a - ((j + 1 : ℕ) : ℤ) + 1, b + 1) := by
      simp [eps2]; ring
    have e3 : ((a - (j : ℤ), b) : LinForm) = (a - ((j + 1 : ℕ) : ℤ) + 1, b) := by
      simp; ring
    have e4 : (a - (j : ℤ), b) + beta = (a - j + 1, b + 1) := by ext <;> simp [beta]
    unfold kd
    rw [e1, e2, e4]
    conv_lhs => rw [show dirac ((a - (j : ℤ), b) : LinForm) =
      dirac (a - ((j + 1 : ℕ) : ℤ) + 1, b) from dirac_eq e3]
    abel
  rw [sum_congr rfl (fun j _ => key j), sum_sub_distrib,
    tele_Ico (fun k : ℕ => dirac (a - k + 1, b)) h,
    tele_Ico (fun k : ℕ => dirac (a - k + 1, b + 1)) h]
  abel

/-- The product of `κ` over a segment of a column telescopes: for `m ≤ n`, the divisor
`∑_{m ≤ i < n} kd(a, b - i)` is
`[(a, b-m+1)] - [(a, b-n+1)] - [(a+1, b-m+1)] + [(a+1, b-n+1)]`, where `[v] = dirac v`. -/
lemma sum_kd_col (a b : ℤ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Ico m n, kd ((a, b - i)) =
      dirac (a, b - m + 1) - dirac (a, b - n + 1) - dirac (a + 1, b - m + 1)
        + dirac (a + 1, b - n + 1) := by
  have key : ∀ i : ℕ, kd ((a, b - i)) =
      (dirac (a, b - i + 1) - dirac (a, b - ((i + 1 : ℕ) : ℤ) + 1)) -
      (dirac (a + 1, b - i + 1) - dirac (a + 1, b - ((i + 1 : ℕ) : ℤ) + 1)) := by
    intro i
    have e1 : (a, b - (i : ℤ)) + eps1 = (a + 1, b - ((i + 1 : ℕ) : ℤ) + 1) := by
      simp [eps1]; ring
    have e2 : (a, b - (i : ℤ)) + eps2 = (a, b - i + 1) := by simp [eps2]
    have e3 : ((a, b - (i : ℤ)) : LinForm) = (a, b - ((i + 1 : ℕ) : ℤ) + 1) := by
      simp; ring
    have e4 : (a, b - (i : ℤ)) + beta = (a + 1, b - i + 1) := by ext <;> simp [beta]
    unfold kd
    rw [e1, e2, e4]
    conv_lhs => rw [show dirac ((a, b - (i : ℤ)) : LinForm) =
      dirac (a, b - ((i + 1 : ℕ) : ℤ) + 1) from dirac_eq e3]
    abel
  rw [sum_congr rfl (fun i _ => key i), sum_sub_distrib,
    tele_Ico (fun k : ℕ => dirac (a, b - k + 1)) h,
    tele_Ico (fun k : ℕ => dirac (a + 1, b - k + 1)) h]
  abel

/-- The product of `κ` over the first `n` boxes of a row starting in column `0`: the divisor
`∑_{0 ≤ j < n} kd(j, b)` is `[(n, b)] - [(0, b)] + [(0, b+1)] - [(n, b+1)]`, where
`[v] = dirac v`. -/
lemma sum_kd_range (b : ℤ) (n : ℕ) :
    ∑ j ∈ range n, kd (((j : ℤ), b)) =
      dirac ((n : ℤ), b) - dirac (0, b) + dirac (0, b + 1) - dirac ((n : ℤ), b + 1) := by
  have key : ∀ j : ℕ, kd (((j : ℤ), b)) =
      (dirac ((j : ℤ), b + 1) - dirac (((j + 1 : ℕ) : ℤ), b + 1)) -
      (dirac ((j : ℤ), b) - dirac (((j + 1 : ℕ) : ℤ), b)) := by
    intro j
    have e1 : ((j : ℤ), b) + eps1 = (((j + 1 : ℕ) : ℤ), b) := by simp [eps1]
    have e2 : ((j : ℤ), b) + eps2 = ((j : ℤ), b + 1) := by simp [eps2]
    have e4 : ((j : ℤ), b) + beta = (((j + 1 : ℕ) : ℤ), b + 1) := by ext <;> simp [beta]
    unfold kd
    rw [e1, e2, e4]
    abel
  rw [sum_congr rfl (fun j _ => key j), sum_sub_distrib, range_eq_Ico,
    tele_Ico (fun k : ℕ => dirac ((k : ℤ), b + 1)) (Nat.zero_le n),
    tele_Ico (fun k : ℕ => dirac ((k : ℤ), b)) (Nat.zero_le n)]
  simp only [Nat.cast_zero]
  abel

end UnionCorr.Windowing
