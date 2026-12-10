import StanleyConj.WGAOpenDefs

/-!
# Lemma 5.1 of the algebraic window germ note: the linear algebra at one point

Proves the linear algebra at one point in the proof of Lemma 5.1 of `window_germ_algebraic.tex`
(version of 8 December 2026, ours, unpublished, called the note below; lines 692–708). The
statements are in `WGAOpenDefs.lean`. Throughout, `M .x`, `M .y` are commuting matrices on `ℂ^S`,
`e` is a bijection from the cells of `ν` to `S`, `v ∈ ℂ^S`, `N = mvOf M e v` is the matrix `M_v`
with rows reindexed by `e`, and `z_2` is a point of the chart space of `ν`. Here `M_v` is the
matrix whose column `b` is `m_b(X, Y) v`, `b ∈ B_ν`, `U_ν` is the chart of `H_{|ν|}` at `I_ν`
(the points with `IsChartPoint ν`), `I(z_2) = pointIdeal ν z_2` is the ideal of the point `z_2`,
and `X_ν(z_2)`, `Y_ν(z_2)` are its matrices of multiplication by `x` and `y` (`mulMat ν z_2`).
A point of `𝒜°_T` (`Window.Aset`) is a triple `(X, Y, z_2)` with `XY = YX`, `(X, Y)` cyclic,
`z_2 ∈ U_ν` and `I(z_2)` the annihilator of `ℂ^S`.

* `mvOf_intertwine`: if `z_2 ∈ U_ν` and `I(z_2)` is the annihilator of `ℂ^S`, then
  `X' N = N X_ν(z_2)` and `Y' N = N Y_ν(z_2)` for every `v`, where `X'`, `Y'` are `M .x`, `M .y`
  reindexed by `e`.
* `mvOf_det_ne_zero`: under the same hypotheses, `det N ≠ 0` for a cyclic vector `v`.
* `chart_of_intertwine`: conversely, if `det N ≠ 0` and `X' N = N X_ν(z_2)`, `Y' N = N Y_ν(z_2)`,
  then `z_2 ∈ U_ν`, `v` is cyclic, and `I(z_2)` is the annihilator of `ℂ^S`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open Window ChartBasis

open scoped Matrix

noncomputable section

namespace OpenPoint

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ## Evaluation of polynomials at a commuting pair -/

/-- For commuting matrices `A = M .x`, `B = M .y`, the evaluation at `(A, B)` of the monomial
`m_b = x^c y^r` of the cell `b = (r, c)` is `m_b(A, B) = A^c B^r`. -/
theorem evalHom_cellMono {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (b : ℕ × ℕ) :
    evalHom h (cellMono b) = cellPow M b := by
  rw [cellMono, map_mul, map_pow, map_pow, evalHom_X0, evalHom_X1]
  rfl

theorem evalHom_dirVar {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (d : Dir) :
    evalHom h (dirVar d) = M d := by
  cases d
  · exact evalHom_X0 h
  · exact evalHom_X1 h

/-- For commuting matrices the polynomials `f` with `f(X, Y) = 0` already form an ideal, the kernel
of the evaluation. -/
theorem span_eq_ker {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) :
    Ideal.span {f | evalPair (M .x) (M .y) f = 0} = RingHom.ker (evalHom h) := by
  rw [← Ideal.span_eq (RingHom.ker (evalHom h))]
  rfl

/-- `f(φ A, φ B) = φ(f(A, B))` for an isomorphism of algebras `φ`. -/
theorem evalPair_algEquiv {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : Matrix n n ℂ ≃ₐ[ℂ] Matrix m m ℂ) (A B : Matrix n n ℂ) (f : Plane) :
    evalPair (φ A) (φ B) f = φ (evalPair A B f) := by
  refine induction_on' f (fun d a => ?_) (fun p q hp hq => ?_)
  · rw [evalPair_monomial, evalPair_monomial, map_smul, map_mul, map_pow, map_pow]
  · rw [evalPair_add, evalPair_add, hp, hq, map_add]

/-- If `N A = A' N` and `N B = B' N`, then `N f(A, B) = f(A', B') N` for every polynomial `f`. -/
theorem evalPair_semiconj {n : Type*} [Fintype n] [DecidableEq n] {N A B A' B' : Matrix n n ℂ}
    (hA : SemiconjBy N A A') (hB : SemiconjBy N B B') (f : Plane) :
    N * evalPair A B f = evalPair A' B' f * N := by
  refine induction_on' f (fun d a => ?_) (fun p q hp hq => ?_)
  · rw [evalPair_monomial, evalPair_monomial, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact ((hA.pow_right (d 0)).mul_right (hB.pow_right (d 1))).eq
  · rw [evalPair_add, evalPair_add, Matrix.mul_add, Matrix.add_mul, hp, hq]

/-- The isomorphism of algebras `reindexAlgEquiv e.symm` sends `A` to `A.submatrix e e`. -/
theorem reindex_symm_apply {ν : YoungDiagram} (e : Cell ν ≃ S) (A : Matrix S S ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e.symm A = A.submatrix e e := by
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm]

omit [DecidableEq S] in
/-- `(Σ_i A_i) v = Σ_i A_i v`. -/
theorem sum_mulVec {ι : Type*} (s : Finset ι) (A : ι → Matrix S S ℂ) (v : S → ℂ) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-! ## From a point of `𝒜°_T` -/

/-- The entry `(b, c)` of `M_v` times a vector: `(N g)_b` is the component `e b` of
`(Σ_c g_c m_c(X, Y)) v`. -/
theorem mvOf_mulVec {ν : YoungDiagram} (M : Dir → Matrix S S ℂ) (e : Cell ν ≃ S) (v : S → ℂ)
    (g : Cell ν → ℂ) (b : Cell ν) :
    (mvOf M e v *ᵥ g) b = ((∑ c : Cell ν, g c • cellPow M c.1) *ᵥ v) (e b) := by
  rw [sum_mulVec, Finset.sum_apply]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, mvOf]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/- Proof (source). Note lines 695–697 and the referee's repair (lines 919–922). The note shows
$M_v^{-1}XM_v=X_\nu(z_2)$ at the points of $\mathcal A^\circ_T$ with $a_v\neq0$ through the
uniqueness of the chart point. It says (line 921) that the polynomials
$a_vX_\nu(z_2)-\operatorname{adj}(M_v)XM_v$ also vanish at the other points, by an argument of the
referee that it does not give. Departure: the proof here covers all points of
$\mathcal A^\circ_T$ at once and does not use the uniqueness. In TeX: for $c\in B_\nu$, the
relation
$x\,m_c-\sum_b X_\nu(z_2)_{bc}\,m_b\in I(z_2)$ (Haiman's chart, `dirVar_mul_mem`) and
$I(z_2)=\{f: f(X,Y)=0\}$ give $X\,m_c(X,Y)=\sum_b X_\nu(z_2)_{bc}\,m_b(X,Y)$. Applied to $v$, this
is the column $c$ of $X M_v=M_v X_\nu(z_2)$, for every $v$; the same holds for $Y$. -/
/-- At a point of `𝒜°_T`: `X' M_v = M_v X_ν(z_2)` and `Y' M_v = M_v Y_ν(z_2)` for every `v`, where
`X'`, `Y'` are `X`, `Y` reindexed by `e`. -/
theorem mvOf_intertwine {ν : YoungDiagram} {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y))
    {z2 : ChartVar ν → ℂ} (hz2 : IsChartPoint ν z2)
    (hann : pointIdeal ν z2 = Ideal.span {f | evalPair (M .x) (M .y) f = 0})
    (e : Cell ν ≃ S) (v : S → ℂ) (d : Dir) :
    (M d).submatrix e e * mvOf M e v = mvOf M e v * mulMat ν z2 d := by
  have key : ∀ c : Cell ν,
      M d * cellPow M c.1 = ∑ b : Cell ν, mulMat ν z2 d b c • cellPow M b.1 := by
    intro c
    have hmem := dirVar_mul_mem hz2 c d
    rw [hann, span_eq_ker h, RingHom.mem_ker, map_sub, map_mul, map_sum, evalHom_dirVar,
      evalHom_cellMono, sub_eq_zero] at hmem
    rw [hmem]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [C_mul', map_smul, evalHom_cellMono]
  ext b c
  have hl : ((M d).submatrix e e * mvOf M e v) b c = ((M d * cellPow M c.1) *ᵥ v) (e b) := by
    rw [Matrix.mul_apply, ← Matrix.mulVec_mulVec]
    simp only [Matrix.submatrix_apply, mvOf]
    simp only [Matrix.mulVec, dotProduct]
    exact Equiv.sum_comp e (fun k => M d (e b) k * (cellPow M c.1 *ᵥ v) k)
  have hr : (mvOf M e v * mulMat ν z2 d) b c =
      ((∑ b' : Cell ν, mulMat ν z2 d b' c • cellPow M b'.1) *ᵥ v) (e b) := by
    rw [Matrix.mul_apply, sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hl, hr, key c]

/-- If `f(X, Y) v = 0` for a cyclic vector `v` of a commuting pair, then `f(X, Y) = 0`. -/
theorem evalHom_eq_zero_of_cyclic {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y))
    {v : S → ℂ}
    (hv : Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (M .x ^ p.1 * M .y ^ p.2) *ᵥ v) = ⊤)
    {F : Plane} (hF : evalHom h F *ᵥ v = 0) : evalHom h F = 0 := by
  have hker : Set.range (fun p : ℕ × ℕ => (M .x ^ p.1 * M .y ^ p.2) *ᵥ v) ⊆
      LinearMap.ker (Matrix.toLin' (evalHom h F)) := by
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have hp : M .x ^ p.1 * M .y ^ p.2 = evalHom h (X 0 ^ p.1 * X 1 ^ p.2) := by
      rw [map_mul, map_pow, map_pow, evalHom_X0, evalHom_X1]
    rw [hp, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hF, Matrix.mulVec_zero]
  have htop := Submodule.span_le.mpr hker
  rw [hv, top_le_iff, LinearMap.ker_eq_top] at htop
  exact Matrix.toLin'.injective (htop.trans (map_zero _).symm)

/- Proof (source). Note lines 693–694: "The module $\mathbb C^S$ is isomorphic to $R/I(z_2)$, which
has the basis of the $m_b$, $b\in B_\nu$; for the image $v$ of $1$, $a_v(X,Y)\neq0$." In TeX: let
$v$ be a cyclic vector and $g\in\mathbb C^{B_\nu}$ with $M_vg=0$. For
$F:=\sum_cg_c\,m_c$ this says $F(X,Y)v=0$. Since $v$ is cyclic and $F(X,Y)$ commutes with $X$ and
$Y$, $F(X,Y)=0$, so $F\in I(z_2)$. The classes of the $m_c$ are linearly independent in
$R/I(z_2)$ (Haiman's chart, `chart_monomialBasis`), so $g=0$, and $\det M_v\neq0$. -/
/-- At a point of `𝒜°_T`: `det M_v ≠ 0` for a cyclic vector `v`. -/
theorem mvOf_det_ne_zero {ν : YoungDiagram} {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y))
    {z2 : ChartVar ν → ℂ} (hz2 : IsChartPoint ν z2)
    (hann : pointIdeal ν z2 = Ideal.span {f | evalPair (M .x) (M .y) f = 0})
    (e : Cell ν ≃ S) {v : S → ℂ}
    (hv : Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (M .x ^ p.1 * M .y ^ p.2) *ᵥ v) = ⊤) :
    (mvOf M e v).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hg0
  set F : Plane := ∑ c : Cell ν, g c • cellMono c.1 with hFdef
  have hFe : evalHom h F = ∑ c : Cell ν, g c • cellPow M c.1 := by
    rw [hFdef, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, evalHom_cellMono]
  have hF : evalHom h F *ᵥ v = 0 := by
    funext k
    obtain ⟨b, rfl⟩ := e.surjective k
    rw [hFe, ← mvOf_mulVec, hg]
    rfl
  have hmem : F ∈ pointIdeal ν z2 := by
    rw [hann, span_eq_ker h, RingHom.mem_ker]
    exact evalHom_eq_zero_of_cyclic h hv hF
  have hli := (chart_monomialBasis ν z2 hz2).1.1
  rw [Fintype.linearIndependent_iff] at hli
  funext c
  exact hli g (by rw [← mk_sum, Ideal.Quotient.eq_zero_iff_mem]; exact hmem) c

/-! ## To a point of `𝒜°_T` -/

/- Proof (source). Note lines 704–707: "At a point of $\mathcal A_T$ with $a_v\neq0$, dividing by
$a_v^2$ gives $X_\nu(z_2)=M_v^{-1}XM_v$ and $Y_\nu(z_2)=M_v^{-1}YM_v$. So $v$ is cyclic,
$X_\nu(z_2)$ and $Y_\nu(z_2)$ commute, that is $z_2\in U_\nu$, and $I(z_2)$ is the annihilator."
In TeX, with $N:=M_v$ invertible and $X N=N X_\nu(z_2)$, $Y N=N Y_\nu(z_2)$ (rows reindexed by $e$):
(i) $N X_\nu Y_\nu=XYN=YXN=NY_\nu X_\nu$, so $X_\nu Y_\nu=Y_\nu X_\nu$.
(ii) For $w\in\mathbb C^S$ put $g:=N^{-1}w$; then $w=\sum_cg_c\,m_c(X,Y)v$, so $v$ is cyclic.
(iii) $N f(X_\nu,Y_\nu)=f(X,Y)N$ for every $f\in R$, so $f(X,Y)=0$ exactly when
$f(X_\nu,Y_\nu)=0$, and $I(z_2)=\{f:f(X,Y)=0\}$. -/
/-- If `det M_v ≠ 0` and `X' M_v = M_v X_ν(z_2)`, `Y' M_v = M_v Y_ν(z_2)`, then `z_2 ∈ U_ν`, `v` is a
cyclic vector, and `I(z_2)` is the annihilator of `ℂ^S`. -/
theorem chart_of_intertwine {ν : YoungDiagram} {M : Dir → Matrix S S ℂ}
    (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S) {v : S → ℂ} {z2 : ChartVar ν → ℂ}
    (hdet : (mvOf M e v).det ≠ 0)
    (hint : ∀ d, (M d).submatrix e e * mvOf M e v = mvOf M e v * mulMat ν z2 d) :
    IsChartPoint ν z2 ∧ IsCyclicPair (M .x) (M .y) ∧
      pointIdeal ν z2 = Ideal.span {f | evalPair (M .x) (M .y) f = 0} := by
  set N := mvOf M e v with hNdef
  set φ : Matrix S S ℂ ≃ₐ[ℂ] Matrix (Cell ν) (Cell ν) ℂ := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hφ : ∀ A, φ A = A.submatrix e e := reindex_symm_apply e
  have hdetU : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  have hN : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr hdetU
  have hs : ∀ d, SemiconjBy N (mulMat ν z2 d) (φ (M d)) := fun d => by
    rw [SemiconjBy, hφ]
    exact (hint d).symm
  refine ⟨?_, ?_, ?_⟩
  · -- `X_ν(z_2)` and `Y_ν(z_2)` commute
    apply hN.mul_left_cancel
    have hxy : φ (M .x) * φ (M .y) = φ (M .y) * φ (M .x) := by
      rw [← map_mul, ← map_mul, h.eq]
    rw [← mul_assoc, (hs .x).eq, mul_assoc, (hs .y).eq, ← mul_assoc, hxy, mul_assoc,
      ← (hs .x).eq, ← mul_assoc, ← (hs .y).eq, mul_assoc]
  · -- `v` is cyclic
    refine ⟨v, ?_⟩
    rw [Submodule.eq_top_iff']
    intro w
    set g := N⁻¹ *ᵥ (w ∘ e) with hgdef
    have hg : N *ᵥ g = w ∘ e := by
      rw [hgdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetU, Matrix.one_mulVec]
    have hw : w = ∑ c : Cell ν, g c • (cellPow M c.1 *ᵥ v) := by
      funext k
      obtain ⟨b, rfl⟩ := e.surjective k
      have hb := congrFun hg b
      rw [hNdef, mvOf_mulVec, sum_mulVec] at hb
      simp only [Function.comp_apply] at hb
      rw [← hb]
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.smul_mulVec]
    rw [hw]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(c.1.2, c.1.1), rfl⟩
  · -- `I(z_2)` is the annihilator
    rw [pointIdeal]
    congr 1
    ext f
    simp only [Set.mem_setOf_eq]
    have hsf := evalPair_semiconj (hs .x) (hs .y) f
    rw [evalPair_algEquiv] at hsf
    constructor
    · intro hf
      rw [hf, Matrix.mul_zero] at hsf
      have h0 : φ (evalPair (M .x) (M .y) f) = 0 :=
        hN.mul_right_cancel (by rw [← hsf, Matrix.zero_mul])
      exact (map_eq_zero_iff φ φ.injective).mp h0
    · intro hf
      rw [hf, map_zero, Matrix.zero_mul] at hsf
      exact hN.mul_left_cancel (by rw [hsf, Matrix.mul_zero])

end OpenPoint

end

end WGA

end UnionCorr
