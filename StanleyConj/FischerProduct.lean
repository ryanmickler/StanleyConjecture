import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The Fischer inner product, and derivations that preserve ideals

Two general tools for the highest weight argument of `UnionYnDetColonN.lean`.

* `fis f g = ∑_m m! conj(f_m) g_m`, the Fischer inner product on the polynomial ring
  `ℂ[x_s : s ∈ σ]` in finitely many variables. It is positive definite (`fis_definite`), and
  multiplication by `x_s` is adjoint to `∂/∂x_s` (`fis_X_mul`, `fis_pderiv_left`). `fisCore` is the
  inner product space structure.
* If a derivation maps a generating set of an ideal into the ideal, it preserves the ideal
  (`deriv_mem_span`). If it preserves an ideal, it preserves its powers (`deriv_mem_pow`) and its
  product with a principal ideal whose generator it maps to `0` (`deriv_mem_mul_span`). If it
  preserves every ideal of a sequence, it preserves their sum (`deriv_mem_iSup`).
-/

open MvPolynomial ComplexConjugate

namespace UnionCorr

namespace Fischer

noncomputable section

/-! ## The Fischer inner product on `ℂ[x_s : s ∈ σ]` -/

section Fischer

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `m! = ∏_s (m_s)!` for an exponent vector `m`. -/
def fac (m : σ →₀ ℕ) : ℕ := ∏ s, (m s).factorial

/-- `m! > 0`, by `Nat.factorial_pos`. -/
theorem fac_pos (m : σ →₀ ℕ) : 0 < fac m :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- `(m + e_s)! = m! · (m_s + 1)`, by `Finset.mul_prod_erase` and `Nat.factorial_succ`. -/
theorem fac_add_single (m : σ →₀ ℕ) (s : σ) :
    fac (m + Finsupp.single s 1) = fac m * (m s + 1) := by
  unfold fac
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ (fun t => (m t).factorial) (Finset.mem_univ s)]
  have h : ∀ t ∈ (Finset.univ : Finset σ).erase s,
      ((m + Finsupp.single s 1 : σ →₀ ℕ) t).factorial = (m t).factorial := by
    intro t ht
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase ht), add_zero]
  rw [Finset.prod_congr rfl h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

/-- The Fischer inner product `⟪f, g⟫ = ∑_m m! · conj(f_m) · g_m`. -/
def fis (f g : MvPolynomial σ ℂ) : ℂ :=
  ∑ m ∈ f.support, (fac m : ℂ) * conj (coeff m f) * coeff m g

/-- `⟪f, g⟫` is the same sum over any finite set of exponents containing the support of `f`
(`Finset.sum_subset`). -/
theorem fis_eq_sum (f g : MvPolynomial σ ℂ) {S : Finset (σ →₀ ℕ)} (h : f.support ⊆ S) :
    fis f g = ∑ m ∈ S, (fac m : ℂ) * conj (coeff m f) * coeff m g := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

/-- `⟪f + g, h⟫ = ⟪f, h⟫ + ⟪g, h⟫`, by `fis_eq_sum` over `f.support ∪ g.support`. -/
theorem fis_add_left (f g h : MvPolynomial σ ℂ) : fis (f + g) h = fis f h + fis g h := by
  classical
  rw [fis_eq_sum (f + g) h (S := f.support ∪ g.support) support_add,
    fis_eq_sum f h Finset.subset_union_left, fis_eq_sum g h Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add, map_add]
  ring

/-- `⟪r f, g⟫ = conj(r) ⟪f, g⟫`, by `fis_eq_sum`. -/
theorem fis_smul_left (f g : MvPolynomial σ ℂ) (r : ℂ) : fis (r • f) g = conj r * fis f g := by
  rw [fis_eq_sum (r • f) g (S := f.support) (support_smul), fis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul, map_mul]
  ring

/-- `conj ⟪g, f⟫ = ⟪f, g⟫`, by `fis_eq_sum` over `f.support ∪ g.support`. -/
theorem fis_conj_symm (f g : MvPolynomial σ ℂ) : conj (fis g f) = fis f g := by
  classical
  rw [fis_eq_sum g f (S := f.support ∪ g.support) Finset.subset_union_right,
    fis_eq_sum f g (S := f.support ∪ g.support) Finset.subset_union_left, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, Complex.conj_natCast, Complex.conj_conj]
  ring

/-- `⟪f, f⟫ = ∑_m m! |f_m|²`, a real number (`Complex.normSq_eq_conj_mul_self`). -/
theorem fis_self (f : MvPolynomial σ ℂ) :
    fis f f = ((∑ m ∈ f.support, (fac m : ℝ) * Complex.normSq (coeff m f) : ℝ) : ℂ) := by
  rw [fis, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

/-- `re ⟪f, f⟫ ≥ 0`, by `fis_self`. -/
theorem fis_re_nonneg (f : MvPolynomial σ ℂ) : 0 ≤ RCLike.re (fis f f) := by
  rw [fis_self, RCLike.re_to_complex, Complex.ofReal_re]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

/-- `⟪f, f⟫ = 0` implies `f = 0`, by `fis_self`, `fac_pos` and
`Finset.sum_eq_zero_iff_of_nonneg`. -/
theorem fis_definite (f : MvPolynomial σ ℂ) (h : fis f f = 0) : f = 0 := by
  rw [fis_self, Complex.ofReal_eq_zero] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg (fac m)) (Complex.normSq_nonneg (coeff m f))).mp h
  ext m
  rw [coeff_zero]
  by_contra hm
  have h3 := h2 m (mem_support_iff.mpr hm)
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact (fac_pos m).ne' (by exact_mod_cast h4)
  · exact hm (Complex.normSq_eq_zero.mp h4)

/-- `⟪c x^n, g⟫ = n! conj(c) g_n`, by `fis_eq_sum` over `{n}`. -/
theorem fis_monomial_left (n : σ →₀ ℕ) (c : ℂ) (g : MvPolynomial σ ℂ) :
    fis (monomial n c) g = (fac n : ℂ) * conj c * coeff n g := by
  classical
  rw [fis_eq_sum _ g (S := {n}) (support_monomial_subset), Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

/-- **Multiplication by `x_s` and `∂/∂x_s` are adjoint:** `⟪x_s f, g⟫ = ⟪f, ∂g/∂x_s⟫`. By
additivity (`fis_add_left`) it suffices to take `f` a monomial; then `fis_monomial_left`,
`coeff_pderiv` and `fac_add_single`. -/
theorem fis_X_mul (s : σ) (f g : MvPolynomial σ ℂ) :
    fis (X s * f) g = fis f (pderiv s g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [X, monomial_mul, one_mul, fis_monomial_left, fis_monomial_left, coeff_pderiv,
      add_comm (Finsupp.single s 1) n, fac_add_single]
    push_cast
    ring
  | add p q hp hq =>
    rw [mul_add, fis_add_left, fis_add_left, hp, hq]

/-- `⟪∑_i F_i, g⟫ = ∑_i ⟪F_i, g⟫`, by `fis_add_left`. -/
theorem fis_sum_left {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial σ ℂ) (g : MvPolynomial σ ℂ) :
    fis (∑ i ∈ S, F i) g = ∑ i ∈ S, fis (F i) g := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, fis, support_zero, Finset.sum_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fis_add_left, ih]

/-- `⟪f, ∑_i G_i⟫ = ∑_i ⟪f, G_i⟫`, by `fis_sum_left` and `fis_conj_symm`. -/
theorem fis_sum_right {ι : Type*} (S : Finset ι) (f : MvPolynomial σ ℂ) (G : ι → MvPolynomial σ ℂ) :
    fis f (∑ i ∈ S, G i) = ∑ i ∈ S, fis f (G i) := by
  rw [← fis_conj_symm, fis_sum_left, map_sum]
  exact Finset.sum_congr rfl fun i _ => fis_conj_symm _ _

/-- `⟪∂f/∂x_s, g⟫ = ⟪f, x_s g⟫`, by `fis_X_mul` and `fis_conj_symm`. -/
theorem fis_pderiv_left (s : σ) (f g : MvPolynomial σ ℂ) :
    fis (pderiv s f) g = fis f (X s * g) := by
  rw [← fis_conj_symm, ← fis_X_mul, fis_conj_symm]

/-- The Fischer inner product as an `InnerProductSpace.Core` (`fis_conj_symm`, `fis_re_nonneg`,
`fis_add_left`, `fis_smul_left`, `fis_definite`). -/
@[instance_reducible]
def fisCore : InnerProductSpace.Core ℂ (MvPolynomial σ ℂ) where
  inner := fis
  conj_inner_symm := fis_conj_symm
  re_inner_nonneg := fis_re_nonneg
  add_left := fis_add_left
  smul_left := fis_smul_left
  definite := fis_definite

end Fischer

/-! ## Derivations that preserve ideals -/

section DerivIdeal

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A derivation that maps a generating set of an ideal into the ideal preserves the ideal
(`Submodule.span_induction`, `Derivation.leibniz`). -/
theorem deriv_mem_span (D : Derivation ℂ A A) (S : Set A)
    (hS : ∀ s ∈ S, D s ∈ Ideal.span S) : ∀ x ∈ Ideal.span S, D x ∈ Ideal.span S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b hb ihb =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ a ihb) (Ideal.mul_mem_right (D a) _ hb)

/-- A derivation that preserves `I` preserves `I^c` (induction on `c`,
`Submodule.mul_induction_on`, `Derivation.leibniz`). -/
theorem deriv_mem_pow (D : Derivation ℂ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I) :
    ∀ c : ℕ, ∀ x ∈ I ^ c, D x ∈ I ^ c := by
  intro c
  induction c with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ c ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul ha (hI b hb))
        (by rw [mul_comm b (D a)]; exact Ideal.mul_mem_mul (ih a ha) hb)
    · rw [map_add]
      exact add_mem ha hb

/-- A derivation that preserves `I` and vanishes on `g` preserves `I · (g)`
(`Ideal.mem_mul_span_singleton`, `Derivation.leibniz`). -/
theorem deriv_mem_mul_span (D : Derivation ℂ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I)
    (g : A) (hg : D g = 0) : ∀ x ∈ I * Ideal.span {g}, D x ∈ I * Ideal.span {g} := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.mp hx
  have e : D (z * g) = D z * g := by
    rw [Derivation.leibniz, hg, smul_zero, zero_add, smul_eq_mul, mul_comm g (D z)]
  rw [e]
  exact Ideal.mul_mem_mul (hI z hz) (Ideal.mem_span_singleton_self g)

/-- A derivation that preserves each `T e` preserves `⨆ e, T e` (`Submodule.iSup_induction`). -/
theorem deriv_mem_iSup (D : Derivation ℂ A A) (T : ℕ → Ideal A)
    (hT : ∀ e, ∀ x ∈ T e, D x ∈ T e) : ∀ x ∈ ⨆ e, T e, D x ∈ ⨆ e, T e := by
  intro x hx
  refine Submodule.iSup_induction (motive := fun x => D x ∈ ⨆ e, T e) T hx
    (fun e y hy => (le_iSup T e) (hT e y hy)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

end DerivIdeal

end

end Fischer

end UnionCorr
