import StanleyConj.MWOfPieri

/-!
# `MWPsiBlocks` from the two Pieri formulas

This file proves Lemma 13.1 of `mw_rule.tex` (`MWPsiBlocks`, `mwPsiBlocks_of_pieri`) from
Macdonald's vertical and horizontal Pieri formulas. For a multiset of columns with the column
condition and shape `ν`, with `χ_j` the number of columns that contain `j`, the coefficient of
the monomial `x^χ` in `P_ν` is the product over blocks `psiBlocks macB`. With it,
`mwFormula_of_pieri'` derives Theorem 1.4 of Matveev–Wei for that coefficient from the two
Pieri formulas.

**Sources.**
* `mw_rule.tex` (version of 5 December 2026), Lemma 13.1 and Theorem 7.3. Ours. The symbols
  `Φ_{ν,χ}`, `R_𝒴`, `G^{(e,v)}_{jk}` and `d(ν; κ)` are those of its Sections 6 and 7.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.24).
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4.

The proof does not use tableaux. Theorem 7.3 of mw_rule.tex (`PairForm.Phi_eq_R`) is the identity
`Φ_{ν,χ}(X(β)) = R_𝒴(X(β))` for every `β ∈ ℤ^n`. Here it is read at the points
`β_N + γ`, `β_N = (0, -N, -2N, …)`, for which `X_j / X_k = u^{k-j} q^{γ_j-γ_k} t^{k-j}` with
`u = q^N`. Both sides are then values at `u = q^N` of fractions of polynomials in `u` whose
denominators are `1` at `u = 0` (`MWLimit.Lim`). Every factor `G^{(e,v)}_{jk}` is `1` at `u = 0`,
so at `u = 0` the left side is `Σ_κ d(ν; κ) · [x^χ] e_κ = [x^χ] P_ν` and the right side is
`psiBlocks macB`. Two such fractions that agree at `u = q^N` for all large `N` agree at `u = 0`
(`MWLimit.Lim.unique`).

The semistandard hypothesis of `MWPsiBlocks` is not used.
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

namespace MWLimit

open Polynomial

/-- `g N` is, for all large `N`, the value at `u = q^N` of a fraction `A / B` of polynomials in
`u` over `ℚ(q,t)` with `B(0) ≠ 0`, and `c = A(0) / B(0)`. -/
def Lim (g : ℕ → QQt) (c : QQt) : Prop :=
  ∃ A B : Polynomial QQt, B.eval 0 ≠ 0 ∧ A.eval 0 = c * B.eval 0 ∧
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → g N * B.eval (macQ ^ N) = A.eval (macQ ^ N)

/-- A constant function `c` has value `c` at `u = 0`. -/
theorem Lim.const (c : QQt) : Lim (fun _ => c) c :=
  ⟨C c, 1, by simp, by simp, 0, fun N _ => by simp⟩

/-- If `g` has value `c` and `g'` has value `c'` at `u = 0`, then `g g'` has value `c c'`. -/
theorem Lim.mul {g g' : ℕ → QQt} {c c' : QQt} (h : Lim g c) (h' : Lim g' c') :
    Lim (fun N => g N * g' N) (c * c') := by
  obtain ⟨A, B, hB, hA, N₀, hN⟩ := h
  obtain ⟨A', B', hB', hA', N₀', hN'⟩ := h'
  refine ⟨A * A', B * B', by simpa using ⟨hB, hB'⟩, ?_, max N₀ N₀', fun N hle => ?_⟩
  · rw [eval_mul, eval_mul, hA, hA']; ring
  · rw [eval_mul, eval_mul, ← hN N (le_of_max_le_left hle), ← hN' N (le_of_max_le_right hle)]
    ring

/-- If `g` has value `c` and `g'` has value `c'` at `u = 0`, then `g + g'` has value `c + c'`. -/
theorem Lim.add {g g' : ℕ → QQt} {c c' : QQt} (h : Lim g c) (h' : Lim g' c') :
    Lim (fun N => g N + g' N) (c + c') := by
  obtain ⟨A, B, hB, hA, N₀, hN⟩ := h
  obtain ⟨A', B', hB', hA', N₀', hN'⟩ := h'
  refine ⟨A * B' + A' * B, B * B', by simpa using ⟨hB, hB'⟩, ?_, max N₀ N₀', fun N hle => ?_⟩
  · simp only [eval_mul, eval_add, hA, hA']; ring
  · simp only [eval_mul, eval_add]
    rw [← hN N (le_of_max_le_left hle), ← hN' N (le_of_max_le_right hle)]
    ring

/-- If `g i` has value `c i` at `u = 0` for every `i ∈ s`, then `Σ_{i ∈ s} g i` has value
`Σ_{i ∈ s} c i`. -/
theorem Lim.sum {ι : Type*} (s : Finset ι) {g : ι → ℕ → QQt} {c : ι → QQt}
    (h : ∀ i ∈ s, Lim (g i) (c i)) : Lim (fun N => ∑ i ∈ s, g i N) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lim.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- If `g i` has value `c i` at `u = 0` for every `i ∈ s`, then `Π_{i ∈ s} g i` has value
`Π_{i ∈ s} c i`. -/
theorem Lim.prod {ι : Type*} (s : Finset ι) {g : ι → ℕ → QQt} {c : ι → QQt}
    (h : ∀ i ∈ s, Lim (g i) (c i)) : Lim (fun N => ∏ i ∈ s, g i N) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lim.const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A product of functions with value `1` at `u = 0` has value `1` at `u = 0`. -/
theorem Lim.prod_one {ι : Type*} (s : Finset ι) {g : ι → ℕ → QQt}
    (h : ∀ i ∈ s, Lim (g i) 1) : Lim (fun N => ∏ i ∈ s, g i N) 1 := by
  have := Lim.prod s h
  simpa using this

theorem macQ_pow_injective : Function.Injective fun N : ℕ => (macQ : QQt) ^ N := by
  intro a b hab
  have := PairForm.macQ_zpow_injective (a₁ := (a : ℤ)) (a₂ := (b : ℤ))
    (by simpa only [zpow_natCast] using hab)
  exact_mod_cast this

/-- The value at `u = 0` is determined by the values at `u = q^N` for large `N`. -/
theorem Lim.unique {g : ℕ → QQt} {c c' : QQt} (h : Lim g c) (h' : Lim g c') : c = c' := by
  obtain ⟨A, B, hB, hA, N₀, hN⟩ := h
  obtain ⟨A', B', hB', hA', N₀', hN'⟩ := h'
  have hzero : A * B' - A' * B = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem
      (f := fun N : ℕ => (macQ : QQt) ^ (N + max N₀ N₀')) ?_ ?_
    · intro a b hab
      have := macQ_pow_injective hab
      omega
    · intro N
      have h1 := hN (N + max N₀ N₀') (by omega)
      have h2 := hN' (N + max N₀ N₀') (by omega)
      simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_mul]
      rw [← h1, ← h2]
      ring
  have h0 := congrArg (eval 0) hzero
  simp only [eval_sub, eval_mul, eval_zero, hA, hA'] at h0
  have h1 : (c - c') * (B.eval 0 * B'.eval 0) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 h1 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hB hB')

/-- `q^{N d + c} = q^c (q^N)^d`. -/
theorem macQ_zpow_lin (N d : ℕ) (c : ℤ) :
    (macQ : QQt) ^ ((N : ℤ) * d + c) = macQ ^ c * (macQ ^ N) ^ d := by
  have h : ((N : ℤ) * d) = ((N * d : ℕ) : ℤ) := by push_cast; ring
  rw [zpow_add₀ macQ_ne_zero, ← pow_mul, h, zpow_natCast, mul_comm]

/-- `b(N d + c, l)` has value `1` at `u = 0`, for `d ≥ 1`. -/
theorem lim_macB {d : ℕ} (hd : 1 ≤ d) (c : ℤ) (l : ℕ) :
    Lim (fun N => macB ((N : ℤ) * d + c) l) 1 := by
  refine ⟨1 - C (macQ ^ c * macT ^ (l + 1)) * X ^ d, 1 - C (macQ ^ (c + 1) * macT ^ l) * X ^ d,
    ?_, ?_, (c.natAbs + 1), fun N hN => ?_⟩
  · simp [zero_pow (by omega : d ≠ 0)]
  · simp [zero_pow (by omega : d ≠ 0)]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    unfold macB
    have hden : (1 - macQ ^ ((N : ℤ) * d + c + 1) * macT ^ l : QQt) ≠ 0 := by
      refine one_sub_macQ_zpow_mul_macT_pow_ne_zero (Or.inl ?_)
      have h1 : (N : ℤ) ≤ (N : ℤ) * d := by
        have : (1 : ℤ) ≤ d := by exact_mod_cast hd
        nlinarith [Int.natCast_nonneg N]
      have h2 : (c.natAbs : ℤ) + 1 ≤ N := by exact_mod_cast hN
      omega
    have e1 : (1 - macQ ^ (c + 1) * macT ^ l * (macQ ^ N) ^ d : QQt) =
        1 - macQ ^ ((N : ℤ) * d + c + 1) * macT ^ l := by
      rw [add_assoc, macQ_zpow_lin]; ring
    have e2 : (1 - macQ ^ c * macT ^ (l + 1) * (macQ ^ N) ^ d : QQt) =
        1 - macQ ^ ((N : ℤ) * d + c) * macT ^ (l + 1) := by
      rw [macQ_zpow_lin]; ring
    rw [e1, e2, div_mul_cancel₀ _ hden]

/-- `b(N d + c, l)^{-1}` has value `1` at `u = 0`, for `d ≥ 1`. -/
theorem lim_macB_inv {d : ℕ} (hd : 1 ≤ d) (c : ℤ) (l : ℕ) :
    Lim (fun N => (macB ((N : ℤ) * d + c) l)⁻¹) 1 := by
  refine ⟨1 - C (macQ ^ (c + 1) * macT ^ l) * X ^ d, 1 - C (macQ ^ c * macT ^ (l + 1)) * X ^ d,
    ?_, ?_, 0, fun N _ => ?_⟩
  · simp [zero_pow (by omega : d ≠ 0)]
  · simp [zero_pow (by omega : d ≠ 0)]
  · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    unfold macB
    have hnum : (1 - macQ ^ ((N : ℤ) * d + c) * macT ^ (l + 1) : QQt) ≠ 0 :=
      one_sub_macQ_zpow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l))
    have e1 : (1 - macQ ^ (c + 1) * macT ^ l * (macQ ^ N) ^ d : QQt) =
        1 - macQ ^ ((N : ℤ) * d + c + 1) * macT ^ l := by
      rw [add_assoc, macQ_zpow_lin]; ring
    have e2 : (1 - macQ ^ c * macT ^ (l + 1) * (macQ ^ N) ^ d : QQt) =
        1 - macQ ^ ((N : ℤ) * d + c) * macT ^ (l + 1) := by
      rw [macQ_zpow_lin]; ring
    rw [e1, e2, inv_div, div_mul_cancel₀ _ hnum]

variable {n : ℕ}

/-- The vector `β_N = (0, -N, -2N, …)`. -/
def stair (n N : ℕ) : Fin n → ℤ := fun j => -((N : ℤ) * (j : ℕ))

theorem lim_Gfac (e v : ℤ) {j k : Fin n} (hjk : j < k) (γ : Fin n → ℤ) :
    Lim (fun N => PairForm.Gfac e v j k (stair n N + γ)) 1 := by
  have hd : 1 ≤ (k : ℕ) - (j : ℕ) := Nat.sub_pos_of_lt hjk
  have hcast : (((k : ℕ) - (j : ℕ) : ℕ) : ℤ) = (k : ℕ) - (j : ℕ) :=
    Nat.cast_sub (le_of_lt hjk)
  have h := (lim_macB hd (γ j - γ k + v - e - 1) ((k : ℕ) - j)).mul
    (lim_macB_inv hd (γ j - γ k - e - 1) ((k : ℕ) - j - 1))
  rw [mul_one] at h
  convert h using 2 with N
  unfold PairForm.Gfac stair
  simp only [Pi.add_apply]
  rw [hcast]
  congr 3 <;> ring

theorem lim_PsiSet (S : Finset (Fin n)) (γ : Fin n → ℤ) :
    Lim (fun N => PairForm.PsiSet S (stair n N + γ)) 1 := by
  unfold PairForm.PsiSet
  refine Lim.prod_one _ fun k _ => Lim.prod_one _ fun j hj => ?_
  exact lim_Gfac 0 0 (Finset.mem_filter.1 hj).2.1 γ

theorem lim_W (L : List (Finset (Fin n))) : ∀ γ : Fin n → ℤ,
    Lim (fun N => PairForm.W L (stair n N + γ)) 1 := by
  induction L with
  | nil => exact fun _ => Lim.const 1
  | cons S L ih =>
    intro γ
    have h := (lim_PsiSet S γ).mul (ih (γ + PairForm.indInt S))
    rw [mul_one] at h
    convert h using 2 with N
    rw [PairForm.W, add_assoc]

/-- The coefficient of `x^χ` in `e_{κ_1} ⋯ e_{κ_p}` in `n` variables. -/
def eCoef (χ : Fin n → ℕ) (κ : List ℕ) : QQt :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm χ)
    ((κ.map fun k => MvPolynomial.esymm (Fin n) QQt k).prod)

theorem eCoef_nil (χ : Fin n → ℕ) : eCoef χ [] = if ∀ j, χ j = 0 then 1 else 0 := by
  unfold eCoef
  rw [List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j
    have := DFunLike.congr_fun h j
    simpa using this.symm
  · intro h
    ext j
    simp [h j]

theorem eCoef_cons (χ : Fin n → ℕ) (k : ℕ) (κ : List ℕ) :
    eCoef χ (k :: κ) = ∑ S ∈ (Finset.univ.powersetCard k).filter
      (fun S : Finset (Fin n) => ∀ j, PairForm.indNat S j ≤ χ j),
      eCoef (fun j => χ j - PairForm.indNat S j) κ := by
  classical
  unfold eCoef
  rw [List.map_cons, List.prod_cons, MvPolynomial.esymm_eq_sum_monomial, Finset.sum_mul,
    MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MvPolynomial.coeff_monomial_mul', one_mul]
  have hle : (∑ i ∈ S, Finsupp.single i 1 : Fin n →₀ ℕ) ≤ Finsupp.equivFunOnFinite.symm χ ↔
      ∀ j, PairForm.indNat S j ≤ χ j := by
    rw [Finsupp.le_def]
    refine forall_congr' fun j => ?_
    rw [sum_single_apply]
    rfl
  refine if_congr hle ?_ rfl
  congr 1
  ext j
  rw [Finsupp.tsub_apply, sum_single_apply]
  rfl

theorem lim_Wsum (κ : List ℕ) : ∀ (χ : Fin n → ℕ) (γ : Fin n → ℤ),
    Lim (fun N => PairForm.Wsum χ κ (stair n N + γ)) (eCoef χ κ) := by
  induction κ with
  | nil =>
    intro χ γ
    simp only [PairForm.Wsum_nil, eCoef_nil]
    exact Lim.const _
  | cons k κ ih =>
    intro χ γ
    simp only [PairForm.Wsum_cons, eCoef_cons]
    refine Lim.sum _ fun S _ => ?_
    have h := (lim_PsiSet S γ).mul
      (ih (fun j => χ j - PairForm.indNat S j) (γ + PairForm.indInt S))
    rw [one_mul] at h
    convert h using 2 with N
    rw [add_assoc]

/-- `Φ_{ν,χ}` has value `[x^χ] P_ν(x_1, …, x_n)` at `u = 0`. -/
theorem lim_Phi {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν : YoungDiagram) (χ : Fin n → ℕ) :
    Lim (fun N => PairForm.Phi P ν χ (stair n N + 0))
      (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm χ) (toPoly n (P ν))) := by
  have hcoef : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm χ) (toPoly n (P ν)) =
      ∑ κ ∈ partitionsOf ν.size, eCoeff P ν κ * eCoef χ κ.rowLens := by
    conv_lhs => rw [eq_sum_eCoeff hP ν]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul, MvPolynomial.coeff_smul, toPoly_eProd, smul_eq_mul]
    rfl
  rw [hcoef]
  unfold PairForm.Phi
  exact Lim.sum _ fun κ _ => (Lim.const _).mul (lim_Wsum κ.rowLens χ 0)

/-- `R_𝒴` has value `psiBlocks macB` at `u = 0`. -/
theorem lim_R (Y : MWTab) :
    Lim (fun N => Y.R n (stair n N + 0)) (Y.psiBlocks macB) := by
  unfold MWTab.R
  have h := (Lim.const (Y.psiBlocks macB)).mul
    (Lim.prod_one (Finset.univ : Finset (Fin n))
      (g := fun k N => ∏ j ∈ Finset.univ.filter (· < k),
        ∏ e ∈ Finset.range (Y.N j k), PairForm.Gfac e (Y.N k j) j k (stair n N + 0))
      fun k _ => Lim.prod_one _ fun j hj => Lim.prod_one _ fun e _ =>
        lim_Gfac (e : ℤ) (Y.N k j : ℤ) (Finset.mem_filter.1 hj).2 0)
  rw [mul_one] at h
  exact h

end MWLimit

/-
Proof (ours; the statement is `stanley/hidden_structure_2/mw_rule.tex`, Lemma `lem:psi`,
line 1439).

The Lean proof departs from the proof written in `mw_rule.tex`. That proof of `lem:psi` uses
Macdonald VI (7.13'), (7.11'), (6.24)(ii) and Propositions 1.3 and 1.6 of Matveev--Wei. The proof
below uses Theorem 7.3 of `mw_rule.tex` (`thm:identity`: $\Phi_{\nu,\chi}=R_{\mathcal Y}$, Lean
`PairForm.Phi_eq_R`) and no tableau. It is not copied from `mw_rule.tex`.

Let $n$ be the number of rows, $\chi=\chi(\mathcal Y)$, and for $N\ge 0$ let
$\beta_N=(0,-N,-2N,\dots,-(n-1)N)\in\mathbb Z^n$. By Theorem 7.3,
\[ \Phi_{\nu,\chi}(X(\beta_N)) = R_{\mathcal Y}(X(\beta_N)) \qquad (N\ge 0). \tag{1} \]
For $j<k$, $d=k-j\ge 1$ and $\gamma\in\mathbb Z^n$, at $X(\beta_N+\gamma)$,
\[ G^{(e,v)}_{jk} = b(Nd+c_1,d)\,b(Nd+c_2,d-1)^{-1},\qquad
   b(Nd+c,l)=\frac{1-u^{d}q^{c}t^{l+1}}{1-u^{d}q^{c+1}t^{l}},\quad u=q^N , \]
with $c_1=\gamma_j-\gamma_k+v-e-1$, $c_2=\gamma_j-\gamma_k-e-1$ (Lemma 6.3). So for all large
$N$ each $G^{(e,v)}_{jk}(X(\beta_N+\gamma))$ is the value at $u=q^N$ of a fraction $A(u)/B(u)$ of
polynomials in $u$ with $A(0)=B(0)=1$ (`lim_macB`, `lim_macB_inv`, `lim_Gfac`). Sums and
products of such functions are of the same kind, and the value $A(0)/B(0)$ is additive and
multiplicative (`Lim.add`, `Lim.mul`). Hence (Definition 6.2)
$W_{(S_i)}(X(\beta_N+\gamma))$ has value $1$ at $u=0$, $W_{\chi,\kappa}$ has value
$|\mathrm{Ch}(\chi,\kappa)|=[x^\chi]\,e_{\kappa_1}\cdots e_{\kappa_p}$ (`lim_Wsum`, by the
recursion `Wsum_cons` and the same recursion for the coefficient, `eCoef_cons`), and
\[ \Phi_{\nu,\chi}=\sum_\kappa d(\nu;\kappa)W_{\chi,\kappa}\quad\text{has value}\quad
   \sum_\kappa d(\nu;\kappa)\,[x^\chi]e_\kappa=[x^\chi]P_\nu=\psi_Y \]
by (M1), $P_\nu=\sum_\kappa d(\nu;\kappa)e_\kappa$ (`lim_Phi`). By Definition 7.1,
$R_{\mathcal Y}=\psi^{\mathrm{bl}}_{\mathcal Y}\prod G^{(e,N_{kj})}_{jk}$ has value
$\psi^{\mathrm{bl}}_{\mathcal Y}$ (`lim_R`). Two fractions $A/B$, $A'/B'$ with $B(0)B'(0)\ne0$
that agree at $u=q^N$ for all large $N$ satisfy $AB'=A'B$, because the $q^N$ are pairwise
distinct, so they have the same value at $u=0$ (`Lim.unique`). With (1),
$\psi_Y=\psi^{\mathrm{bl}}_{\mathcal Y}$. Empty columns are removed first, as in `pair_form`.
The semistandard hypothesis is not used.
-/
/-- **`MWPsiBlocks` from the two Pieri formulas** (mw_rule.tex, Lemma 13.1): Theorem 7.3 of
mw_rule.tex (`PairForm.Phi_eq_R`) at the points `β_N = (0, -N, -2N, …)`, with `u = q^N` sent to
`0`. The semistandard hypothesis is not used. -/
theorem mwPsiBlocks_of_pieri (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) : MWPsiBlocks := by
  classical
  intro P hP Y ν _ hC hnu
  set n := Y.rows with hn
  set Y' : MWTab := ⟨Y.cols.filter fun C => C.Nonempty⟩ with hY'
  have hsubY : ∀ C ∈ Y'.cols, C ∈ Y.cols := fun C hC => (List.mem_filter.1 hC).1
  have hchi : ∀ j, Y'.chi j = Y.chi j := by
    intro j
    unfold MWTab.chi
    simp only [hY', List.filter_filter]
    congr 1
    refine List.filter_congr fun C _ => ?_
    by_cases hj : j ∈ C
    · have : C.Nonempty := ⟨j, hj⟩
      simp [hj, this]
    · simp [hj]
  have hY'n : Y'.EntriesLT n := fun C hC x hx => Y.lt_rows_of_mem (hsubY C hC) hx
  have hY'ne : ∀ C ∈ Y'.cols, C.Nonempty := fun C hC => by
    simpa using (List.mem_filter.1 hC).2
  have hY'C : Y'.ColCond := fun C hC' D hD' => hC C (hsubY C hC') D (hsubY D hD')
  have hY'nu : Y'.HasShape ν := by
    intro r
    rw [hnu r]
    simp only [hY', List.filter_filter]
    congr 1
    refine List.filter_congr fun C _ => ?_
    by_cases hr : r < C.card
    · have : C.Nonempty := Finset.card_pos.1 (by omega)
      simp [hr, this]
    · simp [hr]
  have h1 := MWLimit.lim_Phi (n := n) hP ν (Y'.chiVec n)
  have h2 := MWLimit.lim_R (n := n) Y'
  have heq : (fun N => PairForm.Phi P ν (Y'.chiVec n) (MWLimit.stair n N + 0)) =
      fun N => Y'.R n (MWLimit.stair n N + 0) := by
    funext N
    exact PairForm.Phi_eq_R hV hH macdonald1995_vi_eq_4_9_one_row_holds macdonald1995_vi_eq_4_15_d1_eigenvalue_holds hP Y' hY'n hY'ne hY'C ν
      hY'nu _
  rw [heq] at h1
  have h3 := h1.unique h2
  rw [MWTab.psiBlocks_filter_nonempty] at h3
  rw [← h3]
  unfold MWTab.psiCoeff MWTab.contentVec
  congr 2
  funext i
  exact (hchi i).symm

/-- `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff` (Theorem 1.4 of Matveev–Wei for the coefficient `psiCoeff`) follows from the
vertical and horizontal Pieri formulas alone: it is `mwFormula_of_pieri` with `MWPsiBlocks`
supplied by `mwPsiBlocks_of_pieri`. -/
theorem mwFormula_of_pieri' (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff :=
  mwFormula_of_pieri hV hH (mwPsiBlocks_of_pieri hV hH)

end
