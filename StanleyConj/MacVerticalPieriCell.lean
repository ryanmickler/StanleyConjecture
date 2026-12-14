import StanleyConj.Jack613
import StanleyConj.MacHPieri

/-!
# The two forms of the Macdonald vertical Pieri coefficient

For a vertical strip `λ/μ`, the Pieri coefficient `ψ'_{λ/μ}` in `P_μ e_r = ∑_λ ψ'_{λ/μ} P_λ` has two
forms in Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter VI. Equation
(6.13), p. 336, gives it as a product over the pairs of rows `i < j` with `λ_i = μ_i` and
`λ_j = μ_j + 1` (`SymFun.vPieriCoeff`). Equation (6.23), p. 340, gives it as the product of
`b_λ(s)/b_μ(s)` over the cells `s` of `C_{λ/μ} - R_{λ/μ}` (`UnionCorr.Hook21Mac.psiBox`). This
module proves that the two forms agree for every vertical strip.

The cell form is used for the double Pieri rule of the hook family `ν = (2, 1^k)` (`Hook21MacPieri`,
`Hook21MacFamily`) and for the vertical strip of the strip-shift identity
(`MacdonaldFlow.Strip.Covers.vertical_coefficient`). The declarations are in the namespace
`UnionCorr.Hook21Mac`, which the hook-family modules use, and the hook-family modules import this
module through `Hook21MacBox`.

## Main results

* `UnionCorr.Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form`: for `μ ⊆ λ` with `λ/μ` a
  vertical strip, the product over pairs of rows of VI (6.13) (`SymFun.vPieriCoeff`) equals the
  product over cells of VI (6.23) (`UnionCorr.Hook21Mac.psiBox`).

## Notation

Rows and columns are numbered from zero, and `λ_i` is the length of row `i` of λ. For a cell `s` of
σ with arm `a` and leg `l`, `b_σ(s) := (1 - q^a t^{l+1})/(1 - q^{a+1} t^l)`, the lower hook divided
by the upper hook, and `b_σ(s) := 1` if `s` is not in σ (`SymFun.macBox`). The upper and lower
hooks of arm `a` and leg `l` are `h^U(a, l) := 1 - q^{a+1} t^l` and `h^L(a, l) := 1 - q^a t^{l+1}`
(`UnionCorr.Hook21Mac.BoxAux.hU`, `UnionCorr.Hook21Mac.BoxAux.hL`). `C_{λ/μ}` and `R_{λ/μ}`
are the sets of cells of λ in the columns and in the rows that meet `λ/μ`, and `C_{λ/μ} - R_{λ/μ}`
is `SymFun.colNotRow μ λ`.

## Proof

The proof follows the proof of the Jack case `SymFun.jackVPieriCoeff613_eq` (`Jack613`), with the
Jack hooks replaced by the Macdonald hooks `1 - q^{a+1} t^l` and `1 - q^a t^{l+1}`. The pairs
`(i, j)` of (6.13) with `μ_j = c`, so that the new cell of row `j` is in column `c`, correspond to
the cell `(i, c)` of `C_{λ/μ} - R_{λ/μ}`, and the product of their factors telescopes to
`b_λ(i, c)/b_μ(i, c)` (`UnionCorr.Hook21Mac.BoxAux.prod_pf`).

## Sources

Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter VI, (6.13) on p. 336,
and (6.20) and (6.23) on p. 340.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21Mac

/-- **`ψ'_{λ/μ}` in the cell form** of Macdonald VI (6.23): the product of `b_λ(s) / b_μ(s)`
over the cells `s` of `C_{λ/μ} − R_{λ/μ}`. -/
def psiBox (μ lam : YoungDiagram) : QQt :=
  ∏ s ∈ colNotRow μ lam, macBox lam s / macBox μ s

namespace BoxAux

open SymFun.Jack613Aux (rowLen_le rowMeets_iff colMeets_iff mem_colNotRow)

/-- The upper Macdonald hook `1 − q^{a+1} t^l` of arm `a` and leg `l`, the denominator of
`b_λ(s)` in Macdonald VI (6.20) for a cell `s` of arm `a` and leg `l`. -/
def hU (a l : ℕ) : QQt := 1 - macQ ^ (a + 1) * macT ^ l

/-- The lower Macdonald hook `1 − q^a t^{l+1}` of arm `a` and leg `l`, the numerator of `b_λ(s)`
in Macdonald VI (6.20) for a cell `s` of arm `a` and leg `l`. -/
def hL (a l : ℕ) : QQt := 1 - macQ ^ a * macT ^ (l + 1)

/-- The upper Macdonald hook `1 − q^{a+1} t^l` is nonzero in `ℚ(q, t)`. -/
theorem hU_ne_zero (a l : ℕ) : hU a l ≠ 0 :=
  one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero a))

/-- The lower Macdonald hook `1 − q^a t^{l+1}` is nonzero in `ℚ(q, t)`. -/
theorem hL_ne_zero (a l : ℕ) : hL a l ≠ 0 :=
  one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l))

/-- The factor of `ψ'_{λ/μ}` in the form VI (6.13) (`SymFun.vPieriCoeff`) at the rows `i < j`:
`(1 - q^{μ_i-μ_j} t^{j-i-1})(1 - q^{λ_i-λ_j} t^{j-i+1})` divided by
`(1 - q^{μ_i-μ_j} t^{j-i})(1 - q^{λ_i-λ_j} t^{j-i})`. -/
def fac (μ lam : YoungDiagram) (i j : ℕ) : QQt :=
  ((1 - macQ ^ (μ.rowLen i - μ.rowLen j) * macT ^ (j - i - 1)) *
      (1 - macQ ^ (lam.rowLen i - lam.rowLen j) * macT ^ (j - i + 1))) /
    ((1 - macQ ^ (μ.rowLen i - μ.rowLen j) * macT ^ (j - i)) *
      (1 - macQ ^ (lam.rowLen i - lam.rowLen j) * macT ^ (j - i)))

/-- The factor at the pair `(i, j)`, and `1` when `(i, j)` is not a pair of VI (6.13). -/
def pg (μ lam : YoungDiagram) (i j : ℕ) : QQt :=
  if i < j ∧ (lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1) then fac μ lam i j else 1

/-- The factor at the pair `(i, j)` when `μ_j = c`, so that the new cell of row `j` is in column
`c`, and `1` otherwise. -/
def pf (μ lam : YoungDiagram) (i c j : ℕ) : QQt :=
  if μ.rowLen j = c then pg μ lam i j else 1

/-- The telescoping factor `h^U(a, e) / h^U(a, e + 1) · h^L(a, e + 1) / h^L(a, e)`. -/
def tf (a e : ℕ) : QQt := hU a e / hU a (e + 1) * (hL a (e + 1) / hL a e)

/-- `∏_{a ≤ i < b} g(i) / g(i + 1) = g(a) / g(b)`. -/
theorem prod_Ico_div_succ (g : ℕ → QQt) (hg : ∀ i, g i ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ i ∈ Finset.Ico a b, g i / g (i + 1) = g a / g b := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (hg a)]
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ih, div_mul_div_comm, mul_comm (g a),
      mul_div_mul_left _ _ (hg n)]

/-- For `p ≤ q`, the product of the telescoping factors of arm `a` over `p ≤ e < q` is
`h^U(a, p) / h^U(a, q) · h^L(a, q) / h^L(a, p)`. -/
theorem prod_Ico_tf (a p q : ℕ) (hpq : p ≤ q) :
    ∏ e ∈ Finset.Ico p q, tf a e = hU a p / hU a q * (hL a q / hL a p) := by
  unfold tf
  rw [Finset.prod_mul_distrib, prod_Ico_div_succ (hU a) (hU_ne_zero a) hpq]
  congr 1
  have h := prod_Ico_div_succ (fun e => (hL a e)⁻¹) (fun e => inv_ne_zero (hL_ne_zero a e)) hpq
  simp only [inv_div_inv] at h
  exact h

/-- At a pair `(i, j)` of VI (6.13) with `μ_i = a + c + 1` and `μ_j = c`, the factor is the
telescoping factor of arm `a` at `e = j - i - 1`. -/
theorem fac_eq {μ lam : YoungDiagram} {i j c a : ℕ} (hij : i < j) (ha : μ.rowLen i = a + c + 1)
    (hii : lam.rowLen i = μ.rowLen i) (hμj : μ.rowLen j = c)
    (hlj : lam.rowLen j = μ.rowLen j + 1) :
    fac μ lam i j = tf a (j - i - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, j = e + i + 1 := ⟨j - i - 1, by omega⟩
  have h1 : μ.rowLen i - μ.rowLen (e + i + 1) = a + 1 := by omega
  have h2 : lam.rowLen i - lam.rowLen (e + i + 1) = a := by omega
  have h3 : e + i + 1 - i - 1 = e := by omega
  have h4 : e + i + 1 - i + 1 = e + 1 + 1 := by omega
  have h5 : e + i + 1 - i = e + 1 := by omega
  unfold fac tf hU hL
  rw [h1, h2, h3, h4, h5, div_mul_div_comm]

/-- If `j < σ_i`, so that the cell `(i, j)` is in σ, then `b_σ(i, j)` is the lower hook divided by
the upper hook at arm `σ_i - j - 1` and leg `σ'_j - i - 1`. This is Macdonald, *Symmetric Functions
and Hall Polynomials*, 2nd ed. (1995), VI (6.20), p. 340, in zero-based coordinates, with `σ'_j` the
height of column `j`. -/
theorem macBox_of_lt (σ : YoungDiagram) {i j : ℕ} (h : j < σ.rowLen i) :
    macBox σ (i, j) =
      hL (σ.rowLen i - j - 1) (σ.colLen j - i - 1) /
        hU (σ.rowLen i - j - 1) (σ.colLen j - i - 1) := by
  rw [MacDual.macBox_eq (mem_iff_lt_rowLen.2 h)]
  rfl

/-- The factor of `ψ'_{λ/μ}` at the cell `s`: `b_λ(s) / b_μ(s)` on `C_{λ/μ} − R_{λ/μ}`, and `1`
elsewhere. -/
def cf (μ lam : YoungDiagram) (s : ℕ × ℕ) : QQt :=
  if s ∈ colNotRow μ lam then macBox lam s / macBox μ s else 1

/-- For a vertical strip, the factors of the pairs `(i, j)` with `μ_j = c` multiply to the factor
of `ψ'_{λ/μ}` at the cell `(i, c)`. -/
theorem prod_pf {μ lam : YoungDiagram} (hle : μ ≤ lam) (hv : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1)
    (i c : ℕ) :
    ∏ j ∈ Finset.range lam.length, pf μ lam i c j = cf μ lam (i, c) := by
  unfold pf pg
  simp_rw [← ite_and]
  rw [← Finset.prod_filter]
  by_cases hs : (i, c) ∈ colNotRow μ lam
  · obtain ⟨hci, hcol, hrow⟩ := (mem_colNotRow i c).1 hs
    have hii : lam.rowLen i = μ.rowLen i := le_antisymm (not_lt.1 hrow) (rowLen_le hle i)
    have hcμ : c < μ.rowLen i := lt_of_lt_of_eq hci hii
    have hiμ : i < μ.colLen c := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hcμ)
    obtain ⟨a, ha⟩ : ∃ a, μ.rowLen i = a + c + 1 := ⟨μ.rowLen i - c - 1, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, μ.colLen c = p + (i + 1) := ⟨μ.colLen c - i - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, lam.colLen c = q + (i + 1) := ⟨lam.colLen c - i - 1, by omega⟩
    have hcongr : ∀ j ∈ (Finset.range lam.length).filter (fun j => μ.rowLen j = c ∧ i < j ∧
        lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1),
        fac μ lam i j = tf a (j - i - 1) := by
      intro j hj
      obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hj
      exact fac_eq h2 ha h3 h1 h4
    have hfil : (Finset.range lam.length).filter (fun j => μ.rowLen j = c ∧ i < j ∧
        lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1) =
        Finset.Ico (p + (i + 1)) (q + (i + 1)) := by
      rw [← hp, ← hq]
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have e1 : (j, c) ∈ μ ↔ c < μ.rowLen j := mem_iff_lt_rowLen
      have e2 : (j, c) ∈ μ ↔ j < μ.colLen c := mem_iff_lt_colLen
      have e3 : (j, c) ∈ lam ↔ c < lam.rowLen j := mem_iff_lt_rowLen
      have e4 : (j, c) ∈ lam ↔ j < lam.colLen c := mem_iff_lt_colLen
      have hj := hv j
      have hcL : lam.colLen c ≤ lam.length := lam.colLen_anti 0 c (Nat.zero_le c)
      constructor
      · rintro ⟨-, h1, -, -, h4⟩
        constructor
        · by_contra hh
          push Not at hh
          have := e1.1 (e2.2 hh)
          omega
        · exact e4.1 (e3.2 (by omega))
      · rintro ⟨h1, h2⟩
        have a1 : ¬ c < μ.rowLen j := fun hh => by
          have := e2.1 (e1.2 hh)
          omega
        have a2 : c < lam.rowLen j := e3.1 (e4.2 h2)
        exact ⟨by omega, by omega, by omega, hii, by omega⟩
    have hre : ∀ e ∈ Finset.Ico p q, tf a (e + (i + 1) - i - 1) = tf a e := fun e _ => by
      rw [show e + (i + 1) - i - 1 = e by omega]
    rw [Finset.prod_congr rfl hcongr, hfil, ← Finset.prod_Ico_add', Finset.prod_congr rfl hre,
      prod_Ico_tf a p q (by omega)]
    unfold cf
    rw [ite_eq_left hs, macBox_of_lt lam hci, macBox_of_lt μ hcμ, hp, hq,
      show lam.rowLen i - c - 1 = a by omega, show μ.rowLen i - c - 1 = a by omega,
      show p + (i + 1) - i - 1 = p by omega, show q + (i + 1) - i - 1 = q by omega]
    have h1 := hU_ne_zero a p
    have h2 := hU_ne_zero a q
    have h3 := hL_ne_zero a p
    have h4 := hL_ne_zero a q
    field_simp
  · unfold cf
    rw [ite_eq_right hs]
    refine Finset.prod_eq_one fun j hj => absurd ?_ hs
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hj
    have hji := lam.rowLen_anti i j h2.le
    rw [mem_colNotRow]
    refine ⟨by omega, ?_, by omega⟩
    have e1 : (j, c) ∈ μ ↔ c < μ.rowLen j := mem_iff_lt_rowLen
    have e2 : (j, c) ∈ μ ↔ j < μ.colLen c := mem_iff_lt_colLen
    have e3 : (j, c) ∈ lam ↔ c < lam.rowLen j := mem_iff_lt_rowLen
    have e4 : (j, c) ∈ lam ↔ j < lam.colLen c := mem_iff_lt_colLen
    have a1 : ¬ j < μ.colLen c := fun hh => by
      have := e1.1 (e2.2 hh)
      omega
    have a2 : j < lam.colLen c := e4.1 (e3.2 (by omega))
    omega

end BoxAux

open BoxAux in
/-- **Macdonald VI (6.13) = VI (6.23)** (p. 340): for `μ ⊆ λ` with `λ/μ` a vertical strip, the
product over the pairs of rows of VI (6.13) (`SymFun.vPieriCoeff`) equals the product over the
cells of `C_{λ/μ} − R_{λ/μ}` of VI (6.23) (`UnionCorr.Hook21Mac.psiBox`). This is the identity
printed in VI (6.23). It is proved by telescoping the factors of the pairs of rows that meet one
column segment. -/
theorem macdonald1995_vi_eq_6_23_psi_prime_cell_form {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hv : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1) :
    vPieriCoeff μ lam = psiBox μ lam := by
  have hlhs : vPieriCoeff μ lam = ∏ i ∈ Finset.range lam.length,
      ∏ c ∈ Finset.range (lam.rowLen 0 + 1), ∏ j ∈ Finset.range lam.length, pf μ lam i c j := by
    calc vPieriCoeff μ lam
        = ∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length, pg μ lam i j := by
          unfold vPieriCoeff pg
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      _ = ∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length,
            ∏ c ∈ Finset.range (lam.rowLen 0 + 1), pf μ lam i c j := by
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
          have hmem : μ.rowLen j ∈ Finset.range (lam.rowLen 0 + 1) := by
            have h1 := μ.rowLen_anti 0 j (Nat.zero_le j)
            have h2 := SymFun.Jack613Aux.rowLen_le hle 0
            rw [Finset.mem_range]
            omega
          unfold pf
          rw [Finset.prod_ite_eq_of_mem _ _ _ hmem]
      _ = ∏ i ∈ Finset.range lam.length, ∏ j ∈ Finset.range lam.length,
            ∏ c ∈ Finset.range (lam.rowLen 0 + 1), pf μ lam i c j := Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun _ _ => Finset.prod_comm
  have hsub : colNotRow μ lam ⊆
      Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1) := by
    rintro ⟨i, c⟩ hs
    obtain ⟨hci, -, -⟩ := (SymFun.Jack613Aux.mem_colNotRow i c).1 hs
    have h1 : i < lam.length :=
      mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (lt_of_le_of_lt (Nat.zero_le c) hci))
    have h2 := lam.rowLen_anti 0 i (Nat.zero_le i)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hrhs : psiBox μ lam = ∏ i ∈ Finset.range lam.length,
      ∏ c ∈ Finset.range (lam.rowLen 0 + 1), cf μ lam (i, c) := by
    unfold psiBox
    calc ∏ s ∈ colNotRow μ lam, macBox lam s / macBox μ s
        = ∏ s ∈ (Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1)) ∩ colNotRow μ lam,
            macBox lam s / macBox μ s := by
          rw [Finset.inter_eq_right.2 hsub]
      _ = ∏ s ∈ Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1), cf μ lam s :=
          (Finset.prod_ite_mem _ _ _).symm
      _ = _ := Finset.prod_product _ _ _
  rw [hlhs, hrhs]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => prod_pf hle hv i c

end Hook21Mac

end UnionCorr

end
