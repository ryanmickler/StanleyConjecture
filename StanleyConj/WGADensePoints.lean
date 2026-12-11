import StanleyConj.WGADenseDefs
import StanleyConj.UnionChartBasis

/-!
# Proposition 5.2 of the window germ note: a point of `𝔏°_T` from distinct points of the plane

Constructs a point of `𝔏°_T` from distinct points of the plane, as in the proof of Proposition 5.2
(`prop:dense`) of `window_germ_algebraic.tex` (called the note below): the determinants of the
matrices of the values of the `m_b`, `b ∈ B_ρ`, at `|ρ|` points are nonzero polynomials for
`ρ = μ, ν, λ` (as in the proof of Lemma 4.1), so there are `m + n` different points, the first `m`
with ideal `I_1 ∈ U_μ`, the last `n` with ideal `I_2 ∈ U_ν`, and all with ideal `I_1 ∩ I_2 ∈ U_λ`.
Here `U_ρ` is the chart of `H_{|ρ|}` at `I_ρ` (the points `z` with `IsChartPoint ρ z`), and
`𝔏°_T = unionSet μ ν lam` is the set of the chart points `(z_1, z_2, z_3)` of the triples
`(I_1, I_2, I_1 ∩ I_2)` with `I_1 + I_2 = ℂ[x, y]`.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished), proof of
Proposition 5.2, lines 740–745.

* `valMat P e`: the matrix of the values of the monomials `m_b`, `b ∈ B_ρ`, at points `P i`.
* `exists_interp`, `exists_inv_mod`, `monomialBasis_points`: if this matrix is invertible, every
  function on the points is the restriction of a combination of the `m_b`, a polynomial without
  zeros at the points is invertible modulo their ideal, and the `m_b` are a basis modulo their
  ideal.
* `vdmPoly_ne_zero`: the determinant of `valMat`, as a polynomial in the coordinates of the points,
  is not `0` (its coefficient of the monomial of the identity permutation is `1`).
* `exists_unionSet_point`: a point of `𝔏°_T` (`unionSet`) whose components `z_1`, `z_2` are the
  ideals of points `P_1`, `P_2` with invertible matrices of values and with `x`-coordinates of the
  points of `P_1` different from those of `P_2`. The last condition is used for the polynomial `h`
  of `PiDisOpen` (`WGADenseOpen.lean`) and is not in the note.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace DensePoints

noncomputable section

/-! ## Values of the monomials of a diagram at points -/

section Values

variable {ρ : YoungDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the values of the monomials of `ρ` at the points `P i`, `i ∈ ι`: the entry
`(i, j)` is `m_b(P i)` for the cell `b = e⁻¹(j)`. -/
def valMat (P : ι → Fin 2 → ℂ) (e : Cell ρ ≃ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => eval (P i) (cellMono (e.symm j).1)

omit [DecidableEq ι] in
/-- Evaluating a linear combination of cell monomials on the labelled points multiplies the
evaluation matrix by its coefficient vector. -/
theorem eval_sum_cellMono (P : ι → Fin 2 → ℂ) (e : Cell ρ ≃ ι) (c : Cell ρ → ℂ) (i : ι) :
    eval (P i) (∑ b : Cell ρ, c b • cellMono b.1) = (valMat P e *ᵥ (c ∘ e.symm)) i := by
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, valMat, Matrix.of_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply, smul_eval]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- If the matrix of values is invertible, every function on the points is the restriction of a
combination of the monomials of `ρ`. -/
theorem exists_interp (P : ι → Fin 2 → ℂ) (e : Cell ρ ≃ ι) (hV : (valMat P e).det ≠ 0)
    (t : ι → ℂ) : ∃ c : Cell ρ → ℂ, ∀ i, eval (P i) (∑ b : Cell ρ, c b • cellMono b.1) = t i := by
  refine ⟨((valMat P e)⁻¹ *ᵥ t) ∘ e, fun i => ?_⟩
  rw [eval_sum_cellMono P e]
  have h : (((valMat P e)⁻¹ *ᵥ t) ∘ e) ∘ e.symm = (valMat P e)⁻¹ *ᵥ t := by
    funext j
    simp
  rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV),
    Matrix.one_mulVec]

/-- A polynomial without zeros at the points is invertible modulo their vanishing ideal. -/
theorem exists_inv_mod (P : ι → Fin 2 → ℂ) (e : Cell ρ ≃ ι) (hV : (valMat P e).det ≠ 0)
    (f : Plane) (hf : ∀ i, eval (P i) f ≠ 0) :
    ∃ u : Plane, f * u - 1 ∈ MvPolynomial.vanishingIdeal ℂ (Set.range P) := by
  obtain ⟨c, hc⟩ := exists_interp P e hV (fun i => (eval (P i) f)⁻¹)
  refine ⟨∑ b : Cell ρ, c b • cellMono b.1, ?_⟩
  rw [mem_vanishingIdeal_iff]
  rintro _ ⟨i, rfl⟩
  rw [map_sub, map_mul, aeval_eq_eval, hc i, map_one, mul_inv_cancel₀ (hf i), sub_self]

/-- If the matrix of values is invertible, the monomials of `ρ` are a basis of `ℂ[x, y]` modulo the
vanishing ideal of the points. -/
theorem monomialBasis_points (P : ι → Fin 2 → ℂ) (e : Cell ρ ≃ ι) (hV : (valMat P e).det ≠ 0) :
    MonomialBasisOf ρ (MvPolynomial.vanishingIdeal ℂ (Set.range P)) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← ChartBasis.mk_sum, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff] at hg
    have h0 : valMat P e *ᵥ (g ∘ e.symm) = 0 := by
      funext i
      rw [← eval_sum_cellMono P e]
      exact hg _ ⟨i, rfl⟩
    have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hV h0) (e b)
    simpa using this
  · rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := exists_interp P e hV (fun i => eval (P i) f)
    have hf : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ (Set.range P)) f =
        ∑ b, c b • Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ (Set.range P)) (cellMono b.1) := by
      rw [← ChartBasis.mk_sum, Ideal.Quotient.eq, mem_vanishingIdeal_iff]
      rintro _ ⟨i, rfl⟩
      rw [map_sub, aeval_eq_eval, hc i, sub_self]
    rw [hf]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

end Values

/-! ## The generalized Vandermonde determinant is not the zero polynomial -/

section Vandermonde

variable {ρ : YoungDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of `valMat` as a polynomial in the coordinates `(i, a)` of the points: the
entry `(i, j)` is the monomial `m_b` in the coordinates of the point `i`, `b = e⁻¹(j)`. -/
def vdmPoly (e : Cell ρ ≃ ι) : MvPolynomial (ι × Fin 2) ℂ :=
  (Matrix.of fun i j => rename (fun a : Fin 2 => (i, a)) (cellMono (e.symm j).1)).det

/-- Evaluating the chart Vandermonde polynomial gives the determinant of the monomial evaluation
matrix at the labelled points. -/
theorem eval_vdmPoly (e : Cell ρ ≃ ι) (q : ι × Fin 2 → ℂ) :
    eval q (vdmPoly e) = (valMat (fun i a => q (i, a)) e).det := by
  rw [vdmPoly, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, valMat, eval_rename]
  rfl

/-- The exponent of the monomial `m_b` in the coordinates of the point `i`. -/
def vdmExp (i : ι) (b : Cell ρ) : ι × Fin 2 →₀ ℕ :=
  Finsupp.single (i, 0) b.1.2 + Finsupp.single (i, 1) b.1.1

omit [Fintype ι] [DecidableEq ι] in
/-- Embedding a cell monomial in one label block places its two exponents at that label. -/
theorem rename_cellMono (i : ι) (b : Cell ρ) :
    rename (fun a : Fin 2 => (i, a)) (cellMono (R := ℂ) b.1) = monomial (vdmExp i b) 1 := by
  rw [cellMono, map_mul, map_pow, map_pow, rename_X, rename_X, X_pow_eq_monomial,
    X_pow_eq_monomial, monomial_mul, one_mul, vdmExp]

/-- The exponent of the term of the permutation `σ` in the expansion of `vdmPoly e`. -/
def permExp (e : Cell ρ ≃ ι) (σ : Equiv.Perm ι) : ι × Fin 2 →₀ ℕ :=
  ∑ i, vdmExp (σ i) (e.symm i)

/-- The two exponents at a label in a permuted determinant monomial are the column and row of the
cell assigned by the inverse permutation. -/
theorem permExp_apply (e : Cell ρ ≃ ι) (σ : Equiv.Perm ι) (k : ι) :
    permExp e σ (k, 0) = (e.symm (σ.symm k)).1.2 ∧ permExp e σ (k, 1) = (e.symm (σ.symm k)).1.1 := by
  have key : ∀ a : Fin 2, permExp e σ (k, a) =
      vdmExp (σ (σ.symm k)) (e.symm (σ.symm k)) (k, a) := by
    intro a
    rw [permExp, Finsupp.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_single (σ.symm k) (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have hne : σ i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp only [vdmExp, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hne, false_and,
      if_false, add_zero]
  refine ⟨?_, ?_⟩
  · rw [key]
    simp [vdmExp, Finsupp.single_apply]
  · rw [key]
    simp [vdmExp, Finsupp.single_apply]

/-- A determinant term with the same exponent vector as the identity term must come from the
identity permutation. -/
theorem permExp_inj (e : Cell ρ ≃ ι) {σ : Equiv.Perm ι} (h : permExp e σ = permExp e 1) :
    σ = 1 := by
  have hk : ∀ k, σ.symm k = k := by
    intro k
    have h0 := (permExp_apply e σ k).1
    have h1 := (permExp_apply e σ k).2
    have h0' := (permExp_apply e 1 k).1
    have h1' := (permExp_apply e 1 k).2
    rw [h] at h0 h1
    rw [h0] at h0'
    rw [h1] at h1'
    simp only [Equiv.Perm.one_symm, Equiv.Perm.one_apply] at h0' h1'
    apply e.symm.injective
    exact Subtype.ext (Prod.ext h1' h0')
  ext k
  have := hk (σ k)
  rw [Equiv.symm_apply_apply] at this
  simp [← this]

/-- The coefficient of the monomial of the identity permutation in `vdmPoly e` is `1`. -/
theorem coeff_vdmPoly (e : Cell ρ ≃ ι) : coeff (permExp e 1) (vdmPoly e) = 1 := by
  have hdet : vdmPoly e = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • monomial (permExp e σ) 1 := by
    rw [vdmPoly, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [Matrix.of_apply, rename_cellMono, permExp, monomial_sum_one]
  rw [hdet, coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [Units.smul_def, coeff_monomial]
  · intro σ _ hσ
    rw [Units.smul_def, coeff_smul, coeff_monomial, if_neg fun h => hσ (permExp_inj e h),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/- Proof (source). Note lines 740–742 ("the determinants … are nonzero polynomials"). In TeX:
$\det\big(m_{e^{-1}(j)}(x_i,y_i)\big)_{i,j}=\sum_\sigma\operatorname{sgn}(\sigma)\prod_i
x_{\sigma(i)}^{c_i}y_{\sigma(i)}^{r_i}$, $(r_i,c_i)=e^{-1}(i)$. The term of $\sigma$ is a monomial,
and the exponents of $x_k$, $y_k$ in it are the coordinates of the cell $e^{-1}(\sigma^{-1}(k))$;
so different $\sigma$ give different monomials (`permExp_inj`), and the coefficient of the
monomial of $\sigma=1$ is $1$ (`coeff_vdmPoly`). -/
/-- The generalized Vandermonde determinant is not the zero polynomial. -/
theorem vdmPoly_ne_zero (e : Cell ρ ≃ ι) : vdmPoly e ≠ 0 := by
  intro h
  have := coeff_vdmPoly e
  rw [h, coeff_zero] at this
  exact zero_ne_one this

end Vandermonde

/-! ## A point of `𝔏°_T` -/

section Union

variable {μ ν lam : YoungDiagram}

/-- For `|λ| = |μ| + |ν|`, there are a bijection `B_λ ≃ B_μ ⊔ B_ν`, points `P_1` (one for each
cell of `μ`) and `P_2` (one for each cell of `ν`) with invertible
matrices of values for `μ`, `ν`, and `λ` (for all the points), and with the `x`-coordinates of the
points of `P_1` different from those of `P_2`. -/
theorem exists_points (hsize : lam.size = μ.size + ν.size) :
    ∃ (P1 : Cell μ → Fin 2 → ℂ) (P2 : Cell ν → Fin 2 → ℂ) (e : Cell lam ≃ Cell μ ⊕ Cell ν),
      (valMat P1 (Equiv.refl _)).det ≠ 0 ∧ (valMat P2 (Equiv.refl _)).det ≠ 0 ∧
      (valMat (Sum.elim P1 P2) e).det ≠ 0 ∧ ∀ i j, P1 i 0 ≠ P2 j 0 := by
  have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
    rw [Fintype.card_sum]
    have h1 : Fintype.card (Cell μ) = μ.size := Fintype.card_coe _
    have h2 : Fintype.card (Cell ν) = ν.size := Fintype.card_coe _
    have h3 : Fintype.card (Cell lam) = lam.size := Fintype.card_coe _
    omega
  let e : Cell lam ≃ Cell μ ⊕ Cell ν := Fintype.equivOfCardEq hcard
  let jl : Cell μ × Fin 2 → (Cell μ ⊕ Cell ν) × Fin 2 := fun p => (Sum.inl p.1, p.2)
  let jr : Cell ν × Fin 2 → (Cell μ ⊕ Cell ν) × Fin 2 := fun p => (Sum.inr p.1, p.2)
  let T : MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) ℂ :=
    rename jl (vdmPoly (Equiv.refl (Cell μ))) * rename jr (vdmPoly (Equiv.refl (Cell ν))) *
      vdmPoly e * ∏ i : Cell μ, ∏ j : Cell ν, (X (Sum.inl i, 0) - X (Sum.inr j, 0))
  have hjl : Function.Injective jl := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [jl, Prod.mk.injEq, Sum.inl.injEq] at h
    rw [h.1, h.2]
  have hjr : Function.Injective jr := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [jr, Prod.mk.injEq, Sum.inr.injEq] at h
    rw [h.1, h.2]
  have hT : T ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (vdmPoly_ne_zero e)) ?_
    · exact (map_ne_zero_iff _ (rename_injective jl hjl)).mpr (vdmPoly_ne_zero _)
    · exact (map_ne_zero_iff _ (rename_injective jr hjr)).mpr (vdmPoly_ne_zero _)
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Finset.prod_ne_zero_iff]
      intro j _ h
      have h' := sub_eq_zero.mp h
      have := X_injective h'
      simp at this
  obtain ⟨q, hq⟩ : ∃ q, eval q T ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hT (MvPolynomial.funext fun q => by rw [hall q, map_zero])
  simp only [T, map_mul, map_prod, map_sub, eval_X, eval_rename, eval_vdmPoly] at hq
  refine ⟨fun i a => q (Sum.inl i, a), fun j a => q (Sum.inr j, a), e, ?_, ?_, ?_, ?_⟩
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
  · have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hq)
    have hP : Sum.elim (fun i a => q (Sum.inl i, a)) (fun j a => q (Sum.inr j, a)) =
        fun k a => q (k, a) := by
      funext k a
      cases k <;> rfl
    rw [hP]
    exact h3
  · intro i j
    have h4 := right_ne_zero_of_mul hq
    rw [Finset.prod_ne_zero_iff] at h4
    have h5 := h4 i (Finset.mem_univ _)
    rw [Finset.prod_ne_zero_iff] at h5
    exact sub_ne_zero.mp (h5 j (Finset.mem_univ _))

/- Proof (source). Note lines 740–745. In TeX: the product of the three determinants of
`exists_points` (for $\mu$ at the first $m$ points, for $\nu$ at the last $n$, for $\lambda$ at
all $m+n$) and of the differences $x_i-x_j$ ($i$ among the first $m$ points, $j$ among the last
$n$) is a nonzero polynomial in the coordinates of the points (`vdmPoly_ne_zero`), so it is not $0$
at some points $P_1$, $P_2$. Let $I_1$, $I_2$, $I_Z$ be the vanishing ideals of $P_1$, $P_2$,
$P_1\cup P_2$. The monomials of $\mu$, $\nu$, $\lambda$ are bases of $R/I_1$, $R/I_2$, $R/I_Z$
(`monomialBasis_points`), so these are the ideals of points $z_1\in U_\mu$, $z_2\in U_\nu$,
$z_3\in U_\lambda$ (`chart_of_monomialBasis`). $I_Z=I_1\cap I_2$, and $I_1+I_2=R$: a combination
$F$ of the monomials of $\lambda$ with $F=0$ on $P_1$ and $F=1$ on $P_2$ exists
(`exists_interp`), and $1=F+(1-F)$ with $F\in I_1$, $1-F\in I_2$. The condition on the
$x$-coordinates is an addition to the note, used in `exists_piDis_hPoly`. -/
/-- **A point of `𝔏°_T`** (note lines 740–745). For `|λ| = |μ| + |ν|`, there is a point of
`𝔏°_T`, with the ideals of its components `z_1`, `z_2`
the vanishing ideals of points `P_1`, `P_2` with invertible matrices of values, and with the
`x`-coordinates of the points of `P_1` different from those of `P_2`. -/
theorem exists_unionSet_point (hsize : lam.size = μ.size + ν.size) :
    ∃ (z : TVar μ ν lam → ℂ) (P1 : Cell μ → Fin 2 → ℂ) (P2 : Cell ν → Fin 2 → ℂ),
      z ∈ unionSet μ ν lam ∧
      pointIdeal μ (comp1 z) = MvPolynomial.vanishingIdeal ℂ (Set.range P1) ∧
      pointIdeal ν (comp2 z) = MvPolynomial.vanishingIdeal ℂ (Set.range P2) ∧
      (valMat P1 (Equiv.refl _)).det ≠ 0 ∧ (valMat P2 (Equiv.refl _)).det ≠ 0 ∧
      ∀ i j, P1 i 0 ≠ P2 j 0 := by
  obtain ⟨P1, P2, e, h1, h2, h3, hx⟩ := exists_points hsize
  obtain ⟨z1, ⟨hz1, hI1⟩, -⟩ := chart_of_monomialBasis μ _ (monomialBasis_points P1 _ h1)
  obtain ⟨z2, ⟨hz2, hI2⟩, -⟩ := chart_of_monomialBasis ν _ (monomialBasis_points P2 _ h2)
  obtain ⟨z3, ⟨hz3, hI3⟩, -⟩ := chart_of_monomialBasis lam _ (monomialBasis_points _ _ h3)
  refine ⟨Sum.elim z1 (Sum.elim z2 z3), P1, P2, ⟨hz1, hz2, hz3, ?_, ?_⟩, hI1, hI2, h1, h2, hx⟩
  · show pointIdeal μ z1 ⊔ pointIdeal ν z2 = ⊤
    rw [hI1, hI2, Ideal.eq_top_iff_one]
    obtain ⟨c, hc⟩ := exists_interp (Sum.elim P1 P2) e h3 (Sum.elim 0 1)
    set F : Plane := ∑ b : Cell lam, c b • cellMono b.1
    have hF1 : F ∈ MvPolynomial.vanishingIdeal ℂ (Set.range P1) := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨i, rfl⟩
      exact hc (Sum.inl i)
    have hF2 : 1 - F ∈ MvPolynomial.vanishingIdeal ℂ (Set.range P2) := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨j, rfl⟩
      have := hc (Sum.inr j)
      simp only [Sum.elim_inr, Pi.one_apply] at this
      rw [map_sub, map_one, aeval_eq_eval, this, sub_self]
    have h1F : (1 : Plane) = F + (1 - F) := by ring
    rw [h1F]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hF1) (Ideal.mem_sup_right hF2)
  · show pointIdeal lam z3 = pointIdeal μ z1 ⊓ pointIdeal ν z2
    rw [hI1, hI2, hI3]
    ext f
    simp only [Ideal.mem_inf, mem_vanishingIdeal_iff, Set.forall_mem_range, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]

end Union

end

end DensePoints

end WGA

end UnionCorr
