import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Finite transfer of a nonzero coefficient determinant

Codex, *Finite transfer for the circular initial ideal*, unpublished
`hook-transfer/progress.md`, §1, 26 December 2026. The row and column
weights allow comparison without subtracting in the weight monoid. The
generic parameters remain polynomial variables.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset MvPolynomial Matrix

variable {ι σ R Γ : Type*} [CommRing R]
  [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- Over any coefficient ring, a nonzero coefficient of the unit
polynomial must have exponent zero. -/
theorem exponent_of_one {d : σ →₀ ℕ} (hd : d ∈ (1 : MvPolynomial σ R).support) :
    d = 0 := by
  classical
  by_contra hn
  simp [mem_support_iff, coeff_one, Ne.symm hn] at hd

/-- A product of homogeneous entries has the sum of their shifted weights.
Replacing any entries by terms of strictly greater shifted weight changes
the product only in strictly greater weight. -/
theorem prod_weights (wt : (σ →₀ ℕ) →+ Γ) (row shift : ι → Γ)
    {f g : ι → MvPolynomial σ R}
    (hf : ∀ j, ∀ d ∈ (f j).support, wt d + shift j = row j)
    (hg : ∀ j, ∀ d ∈ (g j - f j).support, row j < wt d + shift j)
    (s : Finset ι) :
    (∀ d ∈ (∏ j ∈ s, f j).support, wt d + ∑ j ∈ s, shift j = ∑ j ∈ s, row j) ∧
    (∀ d ∈ ((∏ j ∈ s, g j) - ∏ j ∈ s, f j).support,
      ∑ j ∈ s, row j < wt d + ∑ j ∈ s, shift j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro d hd
      rw [prod_empty] at hd
      simp [exponent_of_one hd]
    · simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, sum_insert hj]
    constructor
    · intro d hd
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_mul _ _ hd)
      rw [map_add, add_add_add_comm, hf j x hx, ih.1 y hy]
    · intro d hd
      have split : g j * (∏ k ∈ s, g k) - f j * (∏ k ∈ s, f k) =
          (g j - f j) * (∏ k ∈ s, f k) +
            g j * ((∏ k ∈ s, g k) - ∏ k ∈ s, f k) := by
        rw [sub_mul, mul_sub, add_comm, sub_add_sub_cancel]
      rw [split] at hd
      rcases mem_union.mp (support_add hd) with h | h
      · obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_mul _ _ h)
        rw [map_add, add_add_add_comm, ih.1 y hy]
        exact add_lt_add_left (hg j x hx) _
      · obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_mul _ _ h)
        have lower : row j ≤ wt x + shift j := by
          have hx' : x ∈ (g j - f j + f j).support := by simpa using hx
          rcases mem_union.mp (support_add hx') with h₁ | h₁
          · exact (hg j x h₁).le
          · exact (hf j x h₁).ge
        rw [map_add, add_add_add_comm]
        exact add_lt_add_of_le_of_lt lower (ih.2 y hy)

variable [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι (MvPolynomial σ R)}

/-- A permutation uses each row exactly once. Hence the determinant of the
homogeneous matrix has a single shifted weight, and all coefficients of
the difference of determinants have strictly greater shifted weight. -/
theorem det_weights (wt : (σ →₀ ℕ) →+ Γ) (row shift : ι → Γ)
    (hA : ∀ i j, ∀ d ∈ (A i j).support, wt d + shift j = row i)
    (hB : ∀ i j, ∀ d ∈ (B i j - A i j).support, row i < wt d + shift j) :
    (∀ d ∈ A.det.support, wt d + ∑ j, shift j = ∑ i, row i) ∧
    (∀ d ∈ (B.det - A.det).support, ∑ i, row i < wt d + ∑ j, shift j) := by
  classical
  have term (π : Equiv.Perm ι) := prod_weights wt (row ∘ π) shift
    (f := fun j => A (π j) j) (g := fun j => B (π j) j)
    (fun j => hA (π j) j) (fun j => hB (π j) j) univ
  simp only [Function.comp_apply, Equiv.sum_comp] at term
  rw [det_apply, det_apply, ← sum_sub_distrib]
  constructor
  · intro d hd
    obtain ⟨π,_,hπ⟩ := mem_biUnion.mp (support_sum hd)
    exact (term π).1 d (support_smul hπ)
  · intro d hd
    obtain ⟨π,_,hπ⟩ := mem_biUnion.mp (support_sum hd)
    rw [← smul_sub] at hπ
    exact (term π).2 d (support_smul hπ)

/-- Every coefficient of the original determinant with nonzero value keeps
that value. This compares the coefficients after all sign cancellations. -/
theorem coeff_det_eq (wt : (σ →₀ ℕ) →+ Γ) (row shift : ι → Γ)
    (hA : ∀ i j, ∀ d ∈ (A i j).support, wt d + shift j = row i)
    (hB : ∀ i j, ∀ d ∈ (B i j - A i j).support, row i < wt d + shift j)
    {d : σ →₀ ℕ} (hd : d ∈ A.det.support) : coeff d B.det = coeff d A.det := by
  obtain ⟨same,higher⟩ := det_weights wt row shift hA hB
  have h : d ∉ (B.det - A.det).support := fun h => (higher d h).ne (same d hd).symm
  exact sub_eq_zero.mp ((coeff_sub σ d _ _).symm.trans (notMem_support_iff.mp h))

/-- Finite transfer of determinant nonvanishing. The original matrix has
entry weights given by a row weight and a column shift. Every correction
must have strictly higher shifted weight in its entry. The coefficient
ring may have zero divisors. -/
theorem det_ne_zero (wt : (σ →₀ ℕ) →+ Γ) (row shift : ι → Γ)
    (hA : ∀ i j, ∀ d ∈ (A i j).support, wt d + shift j = row i)
    (hB : ∀ i j, ∀ d ∈ (B i j - A i j).support, row i < wt d + shift j)
    (hdet : A.det ≠ 0) : B.det ≠ 0 := by
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hdet
  have h := coeff_det_eq wt row shift hA hB hd
  exact MvPolynomial.support_nonempty.mp ⟨d, mem_support_iff.mpr
    (h.symm ▸ mem_support_iff.mp hd)⟩

variable {τ : Type*}

/-- Specialization to a monomial order. For column `j`, the parameter
weight plus `shift j` is the row exponent. The only permitted changes
are constant additions in rows strictly below the shift in that order. -/
theorem det_ne_zero_of_triangular (m : MonomialOrder τ)
    (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)) (row shift : ι → τ →₀ ℕ)
    (hA : ∀ i j, ∀ d ∈ (A i j).support, wt d + shift j = row i)
    (hB : ∀ i j, B i j ≠ A i j → m.toSyn (row i) < m.toSyn (shift j) ∧
      ∃ c : R, B i j - A i j = C c)
    (hdet : A.det ≠ 0) : B.det ≠ 0 := by
  refine det_ne_zero (m.toSyn.toAddMonoidHom.comp wt) (m.toSyn ∘ row)
    (m.toSyn ∘ shift) (fun i j d hd => ?_) (fun i j d hd => ?_) hdet
  · exact (map_add m.toSyn _ _).symm.trans (congrArg m.toSyn (hA i j d hd))
  · have hne : B i j ≠ A i j := by
      intro he
      simp [he] at hd
    obtain ⟨lt,c,hc⟩ := hB i j hne
    rw [hc] at hd
    have ed : d = 0 := mem_singleton.mp (support_monomial_subset (s := 0) (a := c) hd)
    simpa only [ed, map_zero, zero_add, Function.comp_apply] using lt

/-- A column is either unchanged with the specified shifted weights, or
changes from the coefficient column of a single monomial to the column
of a monic polynomial with that leading monomial. Entries in the latter
case are constant in the parameter variables. -/
def ColumnTransfer (m : MonomialOrder τ) (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ))
    (row : ι → τ →₀ ℕ) (s : τ →₀ ℕ) (a b : ι → MvPolynomial σ R) : Prop :=
  ((∀ i, b i = a i) ∧ ∀ i, ∀ d ∈ (a i).support, wt d + s = row i) ∨
    ∃ f : MvPolynomial τ R, m.degree f = s ∧ coeff s f = 1 ∧
      (∀ i, a i = C (coeff (row i) (monomial s (1 : R)))) ∧
      (∀ i, b i = C (coeff (row i) f))

omit [Fintype ι] [DecidableEq ι] in
/-- The two coefficient columns of a monomial and a monic relation
with that leading exponent satisfy the transfer hypothesis. -/
theorem ColumnTransfer.of_monic (m : MonomialOrder τ)
    (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)) (row : ι → τ →₀ ℕ)
    {s : τ →₀ ℕ} {f : MvPolynomial τ R} (hf : m.degree f = s) (hc : coeff s f = 1) :
    ColumnTransfer m wt row s
      (fun i => C (coeff (row i) (monomial s (1 : R)))) (fun i => C (coeff (row i) f)) :=
  Or.inr ⟨f, hf, hc, fun _ => rfl, fun _ => rfl⟩

/-- Replacing any number of monomial columns by the corresponding monic
relations preserves nonvanishing, with the other columns homogeneous
after their respective shifts. Both matrices use the same row enumeration. -/
theorem det_ne_zero_of_columns (m : MonomialOrder τ)
    (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)) (row shift : ι → τ →₀ ℕ)
    (h : ∀ j, ColumnTransfer m wt row (shift j) (fun i => A i j) (fun i => B i j))
    (hdet : A.det ≠ 0) : B.det ≠ 0 := by
  classical
  refine det_ne_zero_of_triangular m wt row shift ?_ ?_ hdet
  · intro i j d hd
    rcases h j with hfix | ⟨f,_,_,ha,_⟩
    · exact hfix.2 i d hd
    · by_cases he : shift j = row i
      · simp only [ha i, coeff_monomial, ite_eq_left he, map_one] at hd
        rw [exponent_of_one hd, map_zero, zero_add, he]
      · simp [ha i, coeff_monomial, he] at hd
  · intro i j hne
    rcases h j with hfix | ⟨f,hf,hc,ha,hb⟩
    · exact (hne (hfix.1 i)).elim
    · dsimp only at ha hb
      have he : shift j ≠ row i := by
        intro he
        apply hne
        rw [ha i, hb i, ← he, hc, coeff_monomial, ite_eq_left rfl]
      rw [ha i, hb i, coeff_monomial, ite_eq_right he, map_zero, sub_zero]
      rw [ha i, hb i, coeff_monomial, ite_eq_right he, map_zero] at hne
      have hi : row i ∈ f.support := mem_support_iff.mpr (C_ne_zero.mp hne)
      refine ⟨lt_of_le_of_ne ?_ (fun e => he (m.toSyn.injective e.symm)), _, rfl⟩
      rw [← hf]
      exact MonomialOrder.le_degree hi

/-! ## Weights of the unchanged columns -/

/-- In the coefficient of the outer monomial of exponent `r`, every
parameter monomial has weight which gives `r` after adding `s`. -/
def HasShift (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)) (s : τ →₀ ℕ)
    (f : MvPolynomial τ (MvPolynomial σ R)) : Prop :=
  ∀ r, ∀ d ∈ (coeff r f).support, wt d + s = r

variable {wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)} {s t : τ →₀ ℕ}
  {f g : MvPolynomial τ (MvPolynomial σ R)}

/-- Shifts add under multiplication of polynomials with parameter coefficients. -/
theorem HasShift.mul (hf : HasShift wt s f) (hg : HasShift wt t g) :
    HasShift wt (s+t) (f*g) := by
  classical
  intro r d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨i,j⟩,hij,h⟩ := mem_biUnion.mp (support_sum hd)
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_mul _ _ h)
  rw [map_add, add_add_add_comm, hf i x hx, hg j y hy]
  exact mem_antidiagonal.mp hij

/-- The monomial multiplier in a lifted column provides its entire shift. -/
theorem hasShift_monomial (wt : (σ →₀ ℕ) →+ (τ →₀ ℕ)) (s : τ →₀ ℕ) :
    HasShift wt s (monomial s (1 : MvPolynomial σ R)) := by
  classical
  intro r d hd
  by_cases h : s = r
  · rw [coeff_monomial, ite_eq_left h] at hd
    rw [exponent_of_one hd, map_zero, zero_add, h]
  · simp [coeff_monomial,h] at hd

/-- Any power of a polynomial with zero shift has zero shift. -/
theorem HasShift.pow (hf : HasShift wt 0 f) (n : ℕ) : HasShift wt 0 (f ^ n) := by
  induction n with
  | zero => simpa [monomial_zero'] using (hasShift_monomial (R := R) wt 0)
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- A product of polynomials with zero shift has zero shift. -/
theorem HasShift.prod {κ : Type*} {p : κ → MvPolynomial τ (MvPolynomial σ R)}
    (hp : ∀ k, HasShift wt 0 (p k)) (S : Finset κ) :
    HasShift wt 0 (∏ k ∈ S, p k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [monomial_zero'] using (hasShift_monomial (R := R) wt 0)
  | @insert k S hk ih => simpa [prod_insert hk] using (hp k).mul ih

omit [Fintype ι] [DecidableEq ι] in
/-- An unchanged column of coefficients with the prescribed shift satisfies
the homogeneous alternative of the transfer theorem. -/
theorem HasShift.columnTransfer (hf : HasShift wt s f) (m : MonomialOrder τ)
    (row : ι → τ →₀ ℕ) :
    ColumnTransfer m wt row s (fun i => coeff (row i) f) (fun i => coeff (row i) f) :=
  Or.inl ⟨fun _ => rfl, fun i => hf (row i)⟩

variable {κ : Type*}

/-- The weight of a parameter exponent sums over the linear form index,
retaining the variable index. -/
def parameterWeight (κ τ : Type*) : ((κ × τ) →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom Prod.snd

/-- The linear form indexed by `k` has one independent coefficient per
outer variable. All columns use the same parameter ring. -/
def genericForm (R τ : Type*) [CommRing R] [Fintype τ] (k : κ) :
    MvPolynomial τ (MvPolynomial (κ × τ) R) :=
  ∑ x : τ, C (X (k,x)) * X x

/-- In a generic linear form, the weight of the parameter in each term
is exactly the exponent of its outer variable. -/
theorem hasShift_genericForm [Fintype τ] (k : κ) :
    HasShift (parameterWeight κ τ) 0 (genericForm R τ k) := by
  classical
  intro r d hd
  rw [genericForm, coeff_sum] at hd
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp (support_sum hd)
  rw [coeff_C_mul, coeff_X] at hx
  split at hx
  next he =>
    rw [mul_one] at hx
    have eq := mem_singleton.mp (support_monomial_subset (s := Finsupp.single (k,x) 1)
      (a := (1 : R)) hx)
    rw [eq, parameterWeight, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, add_zero]
    exact he
  next => simp at hx

/-- The coefficients of a monomial times powers of generic linear forms
have the monomial exponent as their shift. This includes the empty product. -/
theorem hasShift_genericColumn [Fintype τ] (s : τ →₀ ℕ) (α : κ →₀ ℕ) :
    HasShift (parameterWeight κ τ) s
      (monomial s 1 * α.prod fun k n => (genericForm R τ k) ^ n) := by
  have h := HasShift.prod (p := fun k => (genericForm R τ k) ^ α k)
    (wt := parameterWeight κ τ)
    (fun k => (hasShift_genericForm (R := R) (τ := τ) k).pow (α k)) α.support
  simpa only [add_zero, Finsupp.prod] using
    (hasShift_monomial (R := R) (parameterWeight κ τ) s).mul h

/-- Specializing a generic column entry gives the corresponding coefficient
of the monomial times the same powers of the specialized linear forms. -/
theorem eval_coeff_genericColumn [Fintype τ] (c : κ × τ → R)
    (s r : τ →₀ ℕ) (α : κ →₀ ℕ) :
    eval c (coeff r (monomial s 1 * α.prod fun k n => (genericForm R τ k) ^ n)) =
      coeff r (monomial s 1 * α.prod fun k n => (∑ x : τ, C (c (k,x)) * X x) ^ n) := by
  rw [← coeff_map]
  simp only [genericForm, map_mul, map_monomial, map_one, map_finsuppProd, map_pow,
    map_sum, map_C, eval_X, map_X]

/-- Over an infinite domain a finite collection of nonzero polynomial
determinants can be kept nonzero at a single choice of parameters.
The matrices may have different finite index types. -/
theorem exists_common_evaluation [IsDomain R] [Infinite R] [Fintype κ]
    {n : κ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (M : ∀ k, Matrix (n k) (n k) (MvPolynomial σ R)) (h : ∀ k, (M k).det ≠ 0) :
    ∃ x : σ → R, ∀ k, ((eval x).mapMatrix (M k)).det ≠ 0 := by
  classical
  have ne : (∏ k, (M k).det) ≠ 0 := prod_ne_zero_iff.mpr fun k _ => h k
  by_contra! hn
  apply ne
  apply MvPolynomial.funext
  intro x
  obtain ⟨k,hk⟩ := hn x
  rw [map_prod, map_zero]
  exact prod_eq_zero (mem_univ k) (by rw [RingHom.map_det, hk])

end SymFun.HookRibbon.Circular.FiniteTransfer
