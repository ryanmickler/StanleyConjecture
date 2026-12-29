import StanleyConj.UnionKernelSupport
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The union correspondence as a linear section of a Grassmannian: the statement

Let `S` be a local complex algebra. Fix a point over `S` of the chart of a diagram `λ` in the output
Hilbert scheme, and let `R` be its quotient of `S[x, y]`, which is free with the monomials of `λ` as
a basis. A pair of quotients of `R` of ranks `a` and `b` is given by matrices `P` and `Q` with right
inverses. For matrices `U` and `W` with `a` and `b` columns we compare two kinds of functions:

* `segrePlucker P Q` sends `(U, W)` to `det (P U) * det (Q W)`;
* `multiplicationDet p e f` sends `(U, W)` to `det [m_f U | W]`, where `m_f` is the matrix of
  multiplication by `f` in `R`.

Let `Γ` be the span of the functions of the second kind (`gammaSpan`). The proposition
`GrassmannianLinearSection` says that `Γ` is a direct summand of the module of all functions, free
of rank `(a + b).choose a`, and that the pair `(P, Q)` comes from the union correspondence if and
only if `segrePlucker P Q` lies in `Γ`. The kernels of `P` and `Q` are not assumed to be ideals.
`GrassmannianLinearSection_holds` in `UnionPluckerTheorem` proves it for algebras in `Type`.

Since `S` is local, each of its points of a Hilbert scheme lies in a monomial chart, and quotient
bundles over it are free. This is why matrices and charts suffice. The proof, two examples and the
deduction of an equality of schemes over the output Hilbert scheme are in
`notes/grojnowski_union/grassmannian_section.md`. That deduction is a written argument and is not
formalized.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr.Plucker
noncomputable section

variable {S : Type*} [CommRing S] {lam μ : YoungDiagram} {a b : ℕ}

/-- The output cells can be numbered by the `a + b` columns if and only if the output has size
`a + b`. -/
theorem nonempty_blockEquiv_iff :
    Nonempty (Cell lam ≃ Fin a ⊕ Fin b) ↔ lam.size = a + b := by
  rw [← Fintype.card_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  rfl

/-- The matrix `P` has a right inverse. Such a matrix gives a quotient of rank `a` of the free
module on the output cells. -/
def IsSplitQuotient (P : Matrix (Fin a) (Cell lam) S) : Prop :=
  ∃ U : Matrix (Cell lam) (Fin a) S, P * U = 1

/-- The pairs `(U, W)` of matrices whose columns are vectors in the output basis, with `a` columns
in `U` and `b` columns in `W`. -/
abbrev ColumnBlocks (lam : YoungDiagram) (a b : ℕ) (S : Type*) :=
  Matrix (Cell lam) (Fin a) S × Matrix (Cell lam) (Fin b) S

/-- The function that sends `(U, W)` to `det (P U) * det (Q W)`. It records the Plücker coordinates
of the two quotients, combined by the Segre embedding. -/
def segrePlucker (P : Matrix (Fin a) (Cell lam) S) (Q : Matrix (Fin b) (Cell lam) S)
    (uv : ColumnBlocks lam a b S) : S :=
  (P * uv.1).det * (Q * uv.2).det

/-- If `P` and `Q` have right inverses, the function `segrePlucker P Q` takes the value one. So it
spans a line, also over a ring with nilpotent elements. -/
theorem exists_segrePlucker_eq_one {P : Matrix (Fin a) (Cell lam) S}
    {Q : Matrix (Fin b) (Cell lam) S} (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q) :
    ∃ uv, segrePlucker P Q uv = 1 := by
  obtain ⟨U, hU⟩ := hP
  obtain ⟨V, hV⟩ := hQ
  exact ⟨(U, V), by simp [segrePlucker, hU, hV]⟩

/-- Changing the bases of the two quotients multiplies `segrePlucker P Q` by a unit, so it does not
change membership in a submodule. -/
theorem segrePlucker_mem_iff_of_isUnit
    (P : Matrix (Fin a) (Cell lam) S) (Q : Matrix (Fin b) (Cell lam) S)
    {A : Matrix (Fin a) (Fin a) S} {B : Matrix (Fin b) (Fin b) S}
    (hA : IsUnit A) (hB : IsUnit B) (L : Submodule S (ColumnBlocks lam a b S → S)) :
    segrePlucker (A * P) (B * Q) ∈ L ↔ segrePlucker P Q ∈ L := by
  have h : segrePlucker (A * P) (B * Q) = (A.det * B.det) • segrePlucker P Q := by
    funext uv
    simp only [segrePlucker, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.det_mul]
    ac_rfl
  rw [h]
  exact L.smul_mem_iff_of_isUnit
    (((Matrix.isUnit_iff_isUnit_det A).mp hA).mul ((Matrix.isUnit_iff_isUnit_det B).mp hB))

variable [Algebra ℂ S]

/-- The quotient of `S[x, y]` by the ideal of the chart point `p`. -/
abbrev ChartAlgebra (p : ChartRing lam →ₐ[ℂ] S) :=
  MvPolynomial (Fin 2) S ⧸ (chartFamilyEquiv lam p).1

/-- The monomial basis of `ChartAlgebra p`. The cell in row `i` and column `j` gives the class of
`x^j y^i`. -/
def monomialBasis (p : ChartRing lam →ₐ[ℂ] S) : Module.Basis (Cell lam) S (ChartAlgebra p) :=
  Module.Basis.mk (chartFamilyEquiv lam p).2.1 (chartFamilyEquiv lam p).2.2.ge

/-- The basis vector for a cell is the quotient class of its plane monomial. -/
theorem monomialBasis_apply (p : ChartRing lam →ₐ[ℂ] S) (c : Cell lam) :
    monomialBasis p c = Ideal.Quotient.mk (chartFamilyEquiv lam p).1 (cellMono c.1) :=
  Module.Basis.mk_apply _ _ _

/-- In the monomial basis, multiplication by the class of a polynomial `g` is the value of `g` at
the two commuting matrices of the chart point. -/
theorem leftMulMatrix_mk (p : ChartRing lam →ₐ[ℂ] S) (g : MvPolynomial (Fin 2) S) :
    Algebra.leftMulMatrix (monomialBasis p) (Ideal.Quotient.mk (chartFamilyEquiv lam p).1 g) =
      ChartBasis.ev (chartHomEquiv lam p).2 g := by
  have h : ChartBasis.ev (chartHomEquiv lam p).2 =
      (Algebra.leftMulMatrix (monomialBasis p)).comp
        (Ideal.Quotient.mkₐ S (chartFamilyEquiv lam p).1) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hd (d : Dir) := (ChartBasis.ev_dirVar (chartHomEquiv lam p).2 d).trans
      (ChartBasis.mulMat_eq_multMat (monomialBasis p) (monomialBasis_apply p)
        (chartHomEquiv lam p).2 rfl d)
    fin_cases i
    · exact hd .x
    · exact hd .y
  exact (AlgHom.congr_fun h g).symm

/-- The linear map from the output algebra to `S^a` given by the matrix `P` in the monomial basis.
The target is only a module. -/
def quotientMap (p : ChartRing lam →ₐ[ℂ] S) (P : Matrix (Fin a) (Cell lam) S) :
    ChartAlgebra p →ₗ[S] (Fin a → S) :=
  P.mulVecLin.comp (monomialBasis p).equivFun.toLinearMap

/-- If `P` has a right inverse, then `quotientMap p P` is surjective. -/
theorem IsSplitQuotient.surjective (p : ChartRing lam →ₐ[ℂ] S)
    {P : Matrix (Fin a) (Cell lam) S} (h : IsSplitQuotient P) :
    Function.Surjective (quotientMap p P) := by
  obtain ⟨U, hU⟩ := h
  intro v
  refine ⟨(monomialBasis p).equivFun.symm (U *ᵥ v), ?_⟩
  change P *ᵥ (monomialBasis p).equivFun _ = v
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- The chart point `q` represents the quotient given by `P`: the ideal of `q` in `S[x, y]` is the
inverse image of the kernel of `quotientMap p P`. This condition does not depend on the basis of the
target. -/
def MatchesQuotient (p : ChartRing lam →ₐ[ℂ] S) (P : Matrix (Fin a) (Cell lam) S)
    (q : ChartRing μ →ₐ[ℂ] S) : Prop :=
  ∀ g : MvPolynomial (Fin 2) S, g ∈ (chartFamilyEquiv μ q).1 ↔
    quotientMap p P (Ideal.Quotient.mk (chartFamilyEquiv lam p).1 g) = 0

/-- If `q` represents the quotient given by `P`, the output ideal is contained in the ideal of `q`.
-/
theorem MatchesQuotient.le {p : ChartRing lam →ₐ[ℂ] S} {P : Matrix (Fin a) (Cell lam) S}
    {q : ChartRing μ →ₐ[ℂ] S} (h : MatchesQuotient p P q) :
    (chartFamilyEquiv lam p).1 ≤ (chartFamilyEquiv μ q).1 := by
  intro g hg
  exact (h g).mpr (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero])

/-- If a chart point represents the quotient given by `P`, the kernel of `quotientMap p P` is closed
under multiplication by the output algebra. -/
theorem MatchesQuotient.mul_mem_ker {p : ChartRing lam →ₐ[ℂ] S}
    {P : Matrix (Fin a) (Cell lam) S} {q : ChartRing μ →ₐ[ℂ] S}
    (h : MatchesQuotient p P q) (r : ChartAlgebra p) {x : ChartAlgebra p}
    (hx : x ∈ LinearMap.ker (quotientMap p P)) :
    r * x ∈ LinearMap.ker (quotientMap p P) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, LinearMap.mem_ker]
  exact (h (f * g)).mp ((chartFamilyEquiv μ q).1.mul_mem_left f ((h g).mpr hx))

/-- The pair `(P, Q)` comes from the union correspondence. That is, there are chart points `p₁` and
`p₂` of lengths `a` and `b` that represent the two quotients, and the triple `(p₁, p₂, p)` satisfies
every equation in `unionIdeal`. The diagrams `μ` and `ν` of the input charts are not prescribed. The
equations hold in `S` itself, so the condition also applies where the two inputs meet. -/
def HasUnionInputs (p : ChartRing lam →ₐ[ℂ] S) (P : Matrix (Fin a) (Cell lam) S)
    (Q : Matrix (Fin b) (Cell lam) S) : Prop :=
  ∃ (μ ν : YoungDiagram) (p₁ : ChartRing μ →ₐ[ℂ] S) (p₂ : ChartRing ν →ₐ[ℂ] S),
    μ.size = a ∧ ν.size = b ∧ MatchesQuotient p P p₁ ∧ MatchesQuotient p Q p₂ ∧
    unionIdeal μ ν lam ≤ RingHom.ker
      (aeval (Isospectral.tripleFamilyCoordinates p p₁ p₂) : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] S)

/-- The function that sends `(U, W)` to `det [m_f U | W]`, where `m_f` is the matrix of
multiplication by `f` in the output algebra. The bijection `e` numbers the output cells by the
`a + b` columns, so that the matrix is square. -/
def multiplicationDet (p : ChartRing lam →ₐ[ℂ] S) (e : Cell lam ≃ Fin a ⊕ Fin b)
    (f : ChartAlgebra p) (uv : ColumnBlocks lam a b S) : S :=
  ((Matrix.fromCols (Algebra.leftMulMatrix (monomialBasis p) f * uv.1) uv.2).submatrix id e).det

/-- The span `Γ` over `S` of the functions `multiplicationDet p e f`, for all `f` in the output
algebra. -/
def gammaSpan (p : ChartRing lam →ₐ[ℂ] S) (e : Cell lam ≃ Fin a ⊕ Fin b) :
    Submodule S (ColumnBlocks lam a b S → S) :=
  Submodule.span S (Set.range (multiplicationDet p e))

/-- The span `Γ` does not depend on the numbering `e`. A different numbering multiplies all the
functions `multiplicationDet p e f` by the same sign. -/
theorem gammaSpan_eq (p : ChartRing lam →ₐ[ℂ] S) (e e' : Cell lam ≃ Fin a ⊕ Fin b) :
    gammaSpan p e = gammaSpan p e' := by
  have le (u v : Cell lam ≃ Fin a ⊕ Fin b) : gammaSpan p u ≤ gammaSpan p v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    let σ := u.trans v.symm
    have h : multiplicationDet p u f =
        ((Equiv.Perm.sign σ : ℤ) : S) • multiplicationDet p v f := by
      funext uv
      have hv : v ∘ σ = ⇑u := by funext i; simp [σ]
      simp only [Pi.smul_apply, smul_eq_mul, multiplicationDet, ← Matrix.det_permute' σ,
        Matrix.submatrix_submatrix, hv, Function.id_comp]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  exact le_antisymm (le e e') (le e' e)

/-- The span `Γ` is a direct summand of the module of all functions of `(U, W)`, and it has a basis
with `(a + b).choose a` elements. -/
def GammaSpanRank (p : ChartRing lam →ₐ[ℂ] S) (e : Cell lam ≃ Fin a ⊕ Fin b) : Prop :=
  IsComplemented (gammaSpan p e) ∧
    Nonempty (Module.Basis (Fin ((a + b).choose a)) S (gammaSpan p e))

/-- **The union correspondence is a linear section of a Grassmannian**, stated over local algebras.

Let `S` be a local commutative complex algebra, let `p` be a point over `S` of the chart of `λ`, and
let `a` and `b` be positive with `a + b = |λ|`. Then

* the span `Γ` is a direct summand of the module of all functions of `(U, W)`, and it is free of
  rank `(a + b).choose a`;
* for all matrices `P` and `Q` with right inverses, the pair `(P, Q)` comes from the union
  correspondence if and only if `segrePlucker P Q` lies in `Γ`.

The kernels of `P` and `Q` are not assumed to be ideals, and `S` may have nilpotent elements.
`GrassmannianLinearSection_holds` proves this for algebras in `Type`.

**Source.** *The union is a linear section of a relative Grassmannian*, unpublished note of this
project, 28 December 2026, theorem (1). The statement and the proof are in
`notes/grojnowski_union/grassmannian_section.md`. -/
def GrassmannianLinearSection : Prop :=
  ∀ (S : Type*) [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    (lam : YoungDiagram) (p : ChartRing lam →ₐ[ℂ] S) (a b : ℕ), 0 < a → 0 < b →
    ∀ e : Cell lam ≃ Fin a ⊕ Fin b, GammaSpanRank p e ∧
      ∀ (P : Matrix (Fin a) (Cell lam) S) (Q : Matrix (Fin b) (Cell lam) S),
        IsSplitQuotient P → IsSplitQuotient Q →
        (HasUnionInputs p P Q ↔ segrePlucker P Q ∈ gammaSpan p e)

end
end UnionCorr.Plucker
