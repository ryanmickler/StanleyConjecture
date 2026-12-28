import StanleyConj.GenKTT
import StanleyConj.Homogeneity

/-!
# One-row Littlewood–Richardson coefficients: `LrCoeffRectOne`, `EssentialHornSingleton`

This file proves the one-row statements of `GenKTT.lean`: the Littlewood–Richardson coefficient
`c^{(k)}_{(i)(j)} = [k = i + j]` of one-row partitions, and that `({i}, {j}, {k})` is an essential
Horn triple exactly when `k = i + j`. The proof uses `s_{(r)} = h_r`, `[p_ρ] h_n = 1/z_ρ` and
`h_n(p_1 = p_2 = ⋯ = 1) = 1`. No cited theorem is used, and no `sorry`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
Chapter I: (2.11) (Newton's formula, p. 23), (2.14') (p. 25), (3.4) and (3.9) (pp. 41–42). The
statements about Horn triples are those of `ktt_tangent_cones_note.tex` (version of
8 December 2026).
-/

open MvPolynomial SymFun

namespace UnionCorr

namespace KTT

/-- The weight `|ρ| = Σ_k k ρ(k)` of a power-sum monomial. -/
local notation "pwt" => Finsupp.weight (fun k : ℕ+ => (k : ℕ))

/-! ## `s_{(r)} = h_r` -/

/-- The Jacobi–Trudi determinant for a partition with `n` rows, with the size written as `n`. -/
theorem schur_of_length {F : Type*} [Field F] (lam : YoungDiagram) (n : ℕ) (h : lam.length = n) :
    (schur lam : SymFun F) =
      (Matrix.of fun i j : Fin n => hInt ((lam.rowLen i : ℤ) - i + j)).det := by
  subst h
  rfl

/-- The one-row partition `(r)` has one row if `r > 0` and is empty if `r = 0`. -/
theorem length_rect_one (r : ℕ) : (YoungDiagram.rect r 1).length = if r = 0 then 0 else 1 := by
  have h0 : (0, 0) ∈ YoungDiagram.rect r 1 ↔ 0 < r := by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_rect]
    simp
  have h1 : (1, 0) ∉ YoungDiagram.rect r 1 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_rect]
    simp
  rw [YoungDiagram.mem_iff_lt_colLen] at h0 h1
  unfold YoungDiagram.length
  split_ifs with hr
  · omega
  · omega

/-- `s_{(r)} = h_r`, Macdonald I (3.9), p. 42. It is the Jacobi–Trudi determinant (3.4), p. 41, of
size `1` (of size `0` for `r = 0`). -/
theorem schur_rect_one {F : Type*} [Field F] (r : ℕ) :
    (schur (YoungDiagram.rect r 1) : SymFun F) = hFun r := by
  by_cases hr : r = 0
  · subst hr
    rw [schur_of_length _ 0 (by rw [length_rect_one]; rfl), Matrix.det_isEmpty, hFun]
  · rw [schur_of_length _ 1 (by rw [length_rect_one, if_neg hr]), Matrix.det_unique]
    simp only [Matrix.of_apply, YoungDiagram.rowLen_rect]
    have h : ((if ((default : Fin 1) : ℕ) < 1 then r else 0 : ℕ) : ℤ) -
        ((default : Fin 1) : ℕ) + ((default : Fin 1) : ℕ) = (r : ℤ) := by
      simp
    rw [h, hInt, if_neg (by omega), Int.toNat_natCast]

/-! ## The coefficients of `h_n` -/

/-- The only power-sum monomial of weight zero is `1`. -/
theorem eq_zero_of_pwt_eq_zero (ρ : PowType) (h : pwt ρ = 0) : ρ = 0 := by
  ext k
  by_contra hk
  have h1 := Finsupp.weight_sub_single_add (w := fun k : ℕ+ => (k : ℕ)) (f := ρ) (i := k) hk
  have h2 := k.pos
  omega

/-- `z_ρ = z_{ρ - e_k} · k · ρ(k)` for a part `k` of `ρ`. -/
theorem zee_sub_single (ρ : PowType) (k : ℕ+) (hk : k ∈ ρ.support) :
    ρ.zee = (ρ - Finsupp.single k 1).zee * k * ρ k := by
  classical
  have hsub : (ρ - Finsupp.single k 1).support ⊆ ρ.support := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h0
    apply hj
    rw [Finsupp.tsub_apply, h0, Nat.zero_sub]
  unfold PowType.zee
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun i _ => by simp), Finsupp.prod,
    ← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
  have herase : ∏ x ∈ ρ.support.erase k, (x : ℕ) ^ ((ρ - Finsupp.single k 1 : PowType) x) *
      ((ρ - Finsupp.single k 1 : PowType) x).factorial =
      ∏ x ∈ ρ.support.erase k, (x : ℕ) ^ ρ x * (ρ x).factorial := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxk : x ≠ k := Finset.ne_of_mem_erase hx
    rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hxk), Nat.sub_zero]
  rw [herase, Finsupp.tsub_apply, Finsupp.single_apply, if_pos rfl]
  obtain ⟨m, hm⟩ : ∃ m, ρ k = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hk)
  rw [hm, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]
  ring

/-- **Macdonald I (2.14'), first formula, p. 25.** The power sum expansion of `h_n`: for `|ρ| = n`,
the coefficient of `p_ρ` in `h_n` is `1/z_ρ`, stated as `[p_ρ] h_n · z_ρ = 1`. Macdonald proves it
from the generating function (2.10). Here `h_n` is `hFun`, defined by Newton's formula (2.11), and
the proof is by induction on `n` from that recursion. The statement is over `ℚ`. -/
theorem macdonald1995_i_eq_2_14_prime_h_power_sum_coeff (n : ℕ) :
    ∀ ρ : PowType, pwt ρ = n → coeff ρ (hFun n : SymFun ℚ) * (ρ.zee : ℚ) = 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hρ
    cases n with
    | zero =>
      rw [eq_zero_of_pwt_eq_zero ρ hρ, hFun]
      simp [PowType.zee]
    | succ n =>
      have hterm : ∀ r : Fin (n + 1),
          coeff ρ (p (Nat.succPNat r) * hFun (n - r) : SymFun ℚ) * (ρ.zee : ℚ) =
            ((ρ (Nat.succPNat r) * (Nat.succPNat r : ℕ) : ℕ) : ℚ) := by
        intro r
        rw [p, coeff_X_mul']
        split_ifs with hk
        · have hw := Finsupp.weight_sub_single_add (w := fun k : ℕ+ => (k : ℕ)) (f := ρ)
            (i := Nat.succPNat r) (Finsupp.mem_support_iff.1 hk)
          simp only [Nat.succPNat_coe] at hw
          have hih := ih (n - r) (by omega) (ρ - Finsupp.single (Nat.succPNat r) 1) (by omega)
          rw [zee_sub_single ρ _ hk]
          push_cast
          rw [← mul_assoc, ← mul_assoc, hih]
          ring
        · rw [Finsupp.notMem_support_iff.1 hk]
          simp
      have hsumN : pwt ρ = ∑ r : Fin (n + 1), ρ (Nat.succPNat r) * (Nat.succPNat r : ℕ) := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        have himg : ρ.support ⊆ (Finset.univ : Finset (Fin (n + 1))).image
            fun r : Fin (n + 1) => Nat.succPNat r := by
          intro k hk
          have hw := Finsupp.weight_sub_single_add (w := fun k : ℕ+ => (k : ℕ)) (f := ρ)
            (i := k) (Finsupp.mem_support_iff.1 hk)
          have hpos := k.pos
          refine Finset.mem_image.2 ⟨⟨(k : ℕ) - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          apply PNat.eq
          simp only [Nat.succPNat_coe]
          omega
        rw [Finset.sum_subset himg (fun k _ hk => by
          rw [Finsupp.notMem_support_iff.1 hk, zero_smul]), Finset.sum_image]
        · rfl
        · intro a _ b _ hab
          have h := congrArg (fun k : ℕ+ => (k : ℕ)) hab
          simp only [Nat.succPNat_coe] at h
          exact Fin.ext (by omega)
      have hsum : ∑ r : Fin (n + 1), ((ρ (Nat.succPNat r) * (Nat.succPNat r : ℕ) : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) := by
        rw [← Nat.cast_sum, ← hsumN, hρ]
      rw [hFun, coeff_smul, coeff_sum, smul_eq_mul, mul_assoc, Finset.sum_mul]
      simp only [hterm]
      rw [hsum]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      exact inv_mul_cancel₀ hne

/-- `h_n` at `p_1 = p_2 = ⋯ = 1` is `1`. -/
theorem eval_one_hFun (n : ℕ) : eval (fun _ : ℕ+ => (1 : ℚ)) (hFun n : SymFun ℚ) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hFun, map_one]
    | succ n =>
      have hterm : ∀ r : Fin (n + 1),
          eval (fun _ : ℕ+ => (1 : ℚ)) (p (Nat.succPNat r) * hFun (n - r) : SymFun ℚ) = 1 := by
        intro r
        rw [map_mul, ih (n - r) (by omega), p, eval_X, mul_one]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      rw [hFun, smul_eval, map_sum]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ hne

/-- `⟨f, h_n⟩ = f(p_1 = p_2 = ⋯ = 1)` for `f` homogeneous of degree `n`, for the Hall form. It
follows from the expansion of `h_n` in `macdonald1995_i_eq_2_14_prime_h_power_sum_coeff`. -/
theorem hallForm_hFun_right {f : SymFun ℚ} {n : ℕ} (hf : SymFun.IsHomogeneous f n) :
    hallForm f (hFun n) = eval (fun _ : ℕ+ => (1 : ℚ)) f := by
  unfold hallForm diagForm
  rw [eval_eq]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hw : pwt ρ = n := hf (mem_support_iff.1 hρ)
  rw [mul_assoc, macdonald1995_i_eq_2_14_prime_h_power_sum_coeff n ρ hw]
  simp

/-! ## `LrCoeffRectOne` -/

/- Proof (source). Not a step of `ktt_tangent_cones_note.tex`, which uses it through "essential
Horn triples of singletons". In TeX:

$s_{(r)} = h_r$ by the Jacobi--Trudi determinant of size $1$. For $k \ne i + j$,
$\langle h_i h_j, h_k\rangle = 0$ because the Hall form pairs different degrees to $0$. Let
$n = i + j$. By Newton's identity $n h_n = \sum_{r=1}^n p_r h_{n-r}$ and induction,
$h_n = \sum_{|\rho| = n} z_\rho^{-1} p_\rho$, using
$z_\rho = z_{\rho - (r)} \cdot r\, m_r(\rho)$ and $\sum_r r\, m_r(\rho) = n$. So for $f$
homogeneous of degree $n$, $\langle f, h_n\rangle = \sum_\rho [p_\rho] f$, the value of $f$ at
$p_1 = p_2 = \dots = 1$. This value is multiplicative, and for $h_n$ it is $1$ by Newton's
identity and induction. Hence $\langle h_i h_j, h_{i+j}\rangle = 1$.

The Lean proof is this one. It does not use `macdonald1995_i_eq_4_8_schur_orthonormal_for_ktt` or `macdonald1995_i_eq_5_17_schur_pieri_column_for_ktt`. -/
/-- **`LrCoeffRectOne`**: for all `i, j, k ∈ ℕ`, the Littlewood–Richardson coefficient
`c^{(k)}_{(i)(j)}` of the one-row partitions is `1` if `k = i + j` and `0` otherwise. -/
theorem lrCoeffRectOne : LrCoeffRectOne := by
  intro i j k
  rw [lrCoeff_eq_hallForm]
  rw [schur_rect_one, schur_rect_one, schur_rect_one]
  have hij : SymFun.IsHomogeneous (hFun i * hFun j : SymFun ℚ) (i + j) :=
    IsWeightedHomogeneous.mul (isHomogeneous_hFun i) (isHomogeneous_hFun j)
  split_ifs with h
  · subst h
    rw [hallForm_hFun_right hij, map_mul, eval_one_hFun, eval_one_hFun, mul_one]
  · unfold hallForm
    exact diagForm_eq_zero_of_isHomogeneous _ hij (isHomogeneous_hFun k) (Ne.symm h)

/-! ## `EssentialHornSingleton` -/

/-- The diagram with the single row length `i` in its list is the one-row partition `(i)`. -/
theorem ofRowLens_singleton (w : List ℕ) (hw : w.SortedGE) (i : ℕ) (h : w = [i]) :
    YoungDiagram.ofRowLens w hw = YoungDiagram.rect i 1 := by
  subst h
  apply YoungDiagram.ext
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_rect]
  constructor
  · rintro ⟨h1, h2⟩
    have hr : r = 0 := by simpa using h1
    subst hr
    simpa using h2
  · intro h
    split_ifs at h with hr
    · have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨by simp, by simpa using h⟩
    · omega

/-- The Horn partition of the singleton `{i}`, with zero-based row index `i`, is `(i)`. -/
theorem hornPart_singleton (i : ℕ) : hornPart {i} = YoungDiagram.rect i 1 := by
  unfold hornPart
  apply ofRowLens_singleton
  rw [Finset.sort_singleton]
  simp

/- Proof (source). Not a step of `ktt_tangent_cones_note.tex`; the note uses the splittings with
$I = \{r_i\}$, $J = \{1\}$, $K = \{r_i + 1\}$ in Corollary 2.4. In TeX: $p(\{i\}) = (i)$, the
three sets have one element, and $c^{(k)}_{(i)(j)} = [k = i + j]$ by `lrCoeffRectOne`. -/
/-- **`EssentialHornSingleton`**: for all `i, j, k ∈ ℕ`, the triple of singletons
`({i}, {j}, {k})` is an essential Horn triple exactly when `k = i + j`. -/
theorem essentialHornSingleton : EssentialHornSingleton := by
  intro i j k
  unfold IsEssentialHorn
  rw [hornPart_singleton, hornPart_singleton, hornPart_singleton, lrCoeffRectOne i j k]
  simp only [Finset.card_singleton, true_and]
  constructor
  · intro h
    by_contra hk
    rw [if_neg hk] at h
    exact zero_ne_one h
  · intro h
    rw [if_pos h]

end KTT

end UnionCorr
