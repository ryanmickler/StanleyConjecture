import StanleyConj.HookRibbonFiniteTransfer
import StanleyConj.HookRibbonInitialRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transfer from a basis on the face rows

Codex, *Finite transfer for the circular initial ideal*, unpublished
`hook-transfer/progress.md` at `bbcaac4`, §3, “Two finite matrices”. The
parameter matrix witnessing a basis on the face rows may depend on the cutoff.
The conclusion holds off the zero set of a nonzero polynomial.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset MvPolynomial Matrix

variable {E K ι : Type} [Field K] {d n : ℕ}

/-- A property of a matrix of coefficients holds wherever a single
nonzero polynomial in its entries is nonzero. -/
def Generically (P : Matrix (Fin d) E K → Prop) : Prop :=
  ∃ p : MvPolynomial (Fin d × E) K, p ≠ 0 ∧
    ∀ A : Matrix (Fin d) E K, eval (fun z => A z.1 z.2) p ≠ 0 → P A

variable {P Q : Matrix (Fin d) E K → Prop}

/-- Weaken the property without changing the polynomial. -/
theorem Generically.imp (h : Generically P) (f : ∀ A, P A → Q A) : Generically Q := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun A ha => f A (h A ha)⟩

/-- Two generic conditions can use the same coefficient matrix. -/
theorem Generically.and (h : Generically P) (g : Generically Q) :
    Generically (fun A => P A ∧ Q A) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,g⟩ := g
  refine ⟨p*q,mul_ne_zero hp hq,fun A ha => ?_⟩
  rw [map_mul] at ha
  exact ⟨h A (left_ne_zero_of_mul ha),g A (right_ne_zero_of_mul ha)⟩

/-- Finitely many generic conditions, including tests at different cutoffs,
hold off the zero set of the product of their witness polynomials. -/
theorem generically_forall [Fintype ι] {T : ι → Matrix (Fin d) E K → Prop}
    (h : ∀ i, Generically (T i)) : Generically (fun A => ∀ i, T i A) := by
  unfold Generically at h
  choose p hp ht using h
  refine ⟨∏ i, p i, prod_ne_zero_iff.mpr fun i _ => hp i, fun A ha i => ht i A ?_⟩
  rw [map_prod] at ha
  exact prod_ne_zero_iff.mp ha i (mem_univ i)

/-- A generic condition has a witness in the ground field if it is infinite. -/
theorem Generically.exists [Infinite K] (h : Generically P) : ∃ A, P A := by
  obtain ⟨p,hp,h⟩ := h
  by_contra! hn
  apply hp
  apply MvPolynomial.funext
  intro c
  rw [map_zero]
  exact by_contra fun hc => hn (Matrix.of fun i x => c (i,x)) (h _ hc)

variable [Fintype E]

/-- The product of the indicated powers of linear forms, using the rows
of the same coefficient matrix for all parameter exponents. -/
def formPower (A : Matrix (Fin d) E K) (α : Fin d →₀ ℕ) : MvPolynomial E K :=
  aeval (fun k => ∑ x : E, C (A k x) * X x) (monomial α (1 : K))

/-- Substitution at a monomial gives the corresponding product of powers. -/
theorem formPower_eq_prod (A : Matrix (Fin d) E K) (α : Fin d →₀ ℕ) :
    formPower A α = α.prod fun k t => (∑ x : E, C (A k x) * X x) ^ t := by
  rw [formPower, aeval_monomial, map_one, one_mul]

/-- A restriction monomial multiplied by a parameter monomial. -/
def parameterProduct (A : Matrix (Fin d) E K) (s : E →₀ ℕ) (α : Fin d →₀ ℕ) :=
  monomial s (1 : K) * formPower A α

/-- The total degree of a product is bounded by the sum of the shift
and the parameter degree, also for singular coefficient matrices. -/
theorem parameterProduct_degree (A : Matrix (Fin d) E K) (s : E →₀ ℕ) (α : Fin d →₀ ℕ) :
    (parameterProduct A s α).totalDegree ≤ s.degree + α.degree := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (totalDegree_monomial s (one_ne_zero : (1 : K) ≠ 0)).le
  rw [formPower_eq_prod, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  change _ ≤ ∑ i ∈ α.support, α i
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  have h : (∑ x : E, C (A i x) * X x).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro x _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  simpa using Nat.mul_le_mul_left (α i) h

variable [DecidableEq E] [Fintype ι] {Δ : Finset (Finset E)}
  {s : ι → E →₀ ℕ} {α : ι → Fin d →₀ ℕ}

/-- At the chosen cutoff the products are indexed by as many labels as
there are face monomials. For some coefficient matrix the corresponding
columns, restricted to face rows, are linearly independent. -/
def SpecialBasis (K : Type) [Field K] (Δ : Finset (Finset E)) (n : ℕ)
    (s : ι → E →₀ ℕ) (α : ι → Fin d →₀ ℕ) : Prop :=
  Fintype.card ι = (faceBall Δ n).card ∧
    ∃ A : Matrix (Fin d) E K, LinearIndependent K (fun j => fun r : faceBall Δ n =>
      coeff r.val (parameterProduct A (s j) (α j)))

/-- A bijective coefficient matrix on the face rows supplies the
special basis, even when the two index types differ. -/
theorem SpecialBasis.of_bijective (A : Matrix (Fin d) E K)
    (h : Function.Bijective (Matrix.of fun (r : faceBall Δ n) (i : ι) =>
      coeff r.val (parameterProduct A (s i) (α i))).mulVec) : SpecialBasis K Δ n s α := by
  let M := Matrix.of fun (r : faceBall Δ n) (i : ι) =>
    coeff r.val (parameterProduct A (s i) (α i))
  change Function.Bijective M.mulVec at h
  refine ⟨?_, A, Matrix.mulVec_injective_iff.mp h.1⟩
  have he := (LinearEquiv.ofBijective M.mulVecLin h).finrank_eq
  rwa [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at he

/-- The columns to adjoin to the parameter products, one for every
nonface monomial in the cutoff. -/
abbrev Nonface (Δ : Finset (Finset E)) (n : ℕ) :=
  ↥(degreeBall E n \ faceBall Δ n)

/-- Appending all nonfaces gives exactly the size of the full degree ball. -/
theorem SpecialBasis.card (h : SpecialBasis K Δ n s α) :
    Fintype.card (ι ⊕ Nonface Δ n) = (degreeBall E n).card := by
  rw [Fintype.card_sum, h.1, Fintype.card_coe, add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

/-- Every nonface label lies in the cutoff and its support fails
the face condition. -/
theorem nonface_spec (j : Nonface Δ n) :
    j.val.degree ≤ n ∧ j.val.support ∉ Δ := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp j.property
  exact ⟨mem_degreeBall.mp h,fun hs => h' (mem_filter.mpr ⟨h,hs⟩)⟩

variable {J : Type} [Fintype J]

/-- Coefficient matrix with a common index type for its rows and columns.
The first block consists of generic parameter products, the second of
polynomials with coefficients independent of the parameters. -/
def blockMatrix (e : (ι ⊕ J) ≃ ↥(degreeBall E n))
    (s : ι → E →₀ ℕ) (α : ι → Fin d →₀ ℕ) (t : J → MvPolynomial E K) :
    Matrix (ι ⊕ J) (ι ⊕ J) (MvPolynomial (Fin d × E) K) :=
  Matrix.of fun r => Sum.elim
    (fun i => coeff (e r).val (monomial (s i) 1 *
      (α i).prod fun k a => (genericForm K E k) ^ a))
    (fun j => C (coeff (e r).val (t j)))

omit [DecidableEq E] in
/-- Evaluating the entries gives the coefficients of the specialized
products and the original parameter-independent columns. -/
theorem eval_blockMatrix [DecidableEq ι] [DecidableEq J] (e : (ι ⊕ J) ≃ ↥(degreeBall E n))
    (t : J → MvPolynomial E K) (A : Matrix (Fin d) E K) (r j : ι ⊕ J) :
    (eval (fun z : Fin d × E => A z.1 z.2)).mapMatrix (blockMatrix e s α t) r j =
    coeff (e r).val (Sum.elim (fun i => parameterProduct A (s i) (α i)) t j) := by
  cases j with
  | inl i =>
    rw [Sum.elim_inl, parameterProduct, formPower_eq_prod]
    exact eval_coeff_genericColumn (fun z => A z.1 z.2) (s i) (e r).val (α i)
  | inr j => simp [blockMatrix]

/-- On a face row the appended monomials all vanish. Thus a relation
first vanishes on the product labels, and then on each nonface label. -/
theorem SpecialBasis.det [DecidableEq ι] (h : SpecialBasis K Δ n s α)
    (e : (ι ⊕ Nonface Δ n) ≃ ↥(degreeBall E n)) :
    (blockMatrix e s α (fun j => monomial j.val (1 : K))).det ≠ 0 := by
  obtain ⟨A,hA⟩ := h.2
  let M := blockMatrix e s α (fun j => monomial j.val (1 : K))
  let φ := eval (fun z : Fin d × E => A z.1 z.2)
  suffices hli : LinearIndependent K (φ.mapMatrix M).col by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hli)
    rw [← RingHom.map_det] at hunit
    exact fun hz => hunit.ne_zero ((congrArg φ hz).trans (map_zero φ))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have row (u : degreeBall E n) :
      (∑ i, c (.inl i) • coeff u.val (parameterProduct A (s i) (α i))) +
      (∑ j : Nonface Δ n, c (.inr j) • coeff u.val (monomial j.val (1 : K))) = 0 := by
    have hr := congrFun hc (e.symm u)
    simpa only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Matrix.col, Matrix.transpose_apply, M, φ, eval_blockMatrix, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply] using hr
  have hi : ∀ i, c (.inl i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hA (fun i => c (.inl i))
    funext u
    have hr := row ⟨u.val,(mem_filter.mp u.property).1⟩
    have he (j : Nonface Δ n) : j.val ≠ u.val := fun eq =>
      (mem_sdiff.mp j.property).2 (eq.symm ▸ u.property)
    have hz (j : Nonface Δ n) : coeff u.val (monomial j.val (1 : K)) = 0 := by
      rw [coeff_monomial, ite_eq_right (he j)]
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hz,
      smul_zero, sum_const_zero, add_zero] using hr
  rintro (i|j)
  · exact hi i
  · have hr := row ⟨j.val,(mem_sdiff.mp j.property).1⟩
    simp only [hi, zero_smul, sum_const_zero, zero_add, coeff_monomial] at hr
    rw [sum_eq_single j] at hr
    · simpa using hr
    · intro k _ hk
      rw [ite_eq_right (show k.val ≠ j.val from fun e => hk (Subtype.ext e)),smul_zero]
    · simp

omit [DecidableEq E] in
/-- Nonvanishing of the evaluated determinant implies independence
of the actual polynomials even before bounding their degrees. -/
theorem independent_of_eval [DecidableEq ι] [DecidableEq J]
    (e : (ι ⊕ J) ≃ ↥(degreeBall E n)) (t : J → MvPolynomial E K) (A : Matrix (Fin d) E K)
    (hA : eval (fun z : Fin d × E => A z.1 z.2) (blockMatrix e s α t).det ≠ 0) :
    LinearIndependent K (Sum.elim (fun i => parameterProduct A (s i) (α i)) t) := by
  rw [RingHom.map_det] at hA
  have hl := Matrix.linearIndependent_cols_of_det_ne_zero hA
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro c hc
  refine hl c ?_
  funext r
  have he := congrArg (coeff (e r).val) hc
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col,
    Matrix.transpose_apply, eval_blockMatrix, coeff_sum, coeff_smul, coeff_zero] using he

/-- A basis on face rows extends generically to an independent family in
the full polynomial space after adjoining any monic triangular lifts of
the nonfaces. No degree compatibility is needed for independence. -/
theorem SpecialBasis.transfer (h : SpecialBasis K Δ n s α) (m : MonomialOrder E)
    (t : Nonface Δ n → MvPolynomial E K)
    (ht : ∀ j, m.degree (t j) = j.val ∧ coeff j.val (t j) = 1) :
    Generically (fun A => LinearIndependent K
      (Sum.elim (fun i => parameterProduct A (s i) (α i)) t)) := by
  classical
  let e : (ι ⊕ Nonface Δ n) ≃ ↥(degreeBall E n) :=
    Fintype.equivOfCardEq (h.card.trans (Fintype.card_coe _).symm)
  refine ⟨(blockMatrix e s α t).det, ?_, ?_⟩
  · refine det_ne_zero_of_columns m (parameterWeight (Fin d) E) (fun r => (e r).val)
      (Sum.elim s (fun j => j.val)) ?_ (h.det e)
    rintro (i|j)
    · exact (hasShift_genericColumn (R := K) (s i) (α i)).columnTransfer m _
    · exact ColumnTransfer.of_monic m _ _ (ht j).1 (ht j).2
  · exact independent_of_eval e t

/-- Once all columns have degree at most the cutoff, independence and
the size of the degree ball identify their span with the whole filtration. -/
theorem SpecialBasis.span (h : SpecialBasis K Δ n s α) {v : ι ⊕ Nonface Δ n → MvPolynomial E K}
    (hli : LinearIndependent K v) (hd : ∀ j, v j ∈ restrictTotalDegree E K n) :
    Submodule.span K (Set.range v) = restrictTotalDegree E K n := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j,rfl⟩
    exact hd j
  · rw [finrank_span_eq_card hli, h.card, finrank_degreeBall]

end SymFun.HookRibbon.Circular.FiniteTransfer
