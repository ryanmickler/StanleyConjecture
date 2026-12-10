import StanleyConj.WGADenseAlg
import StanleyConj.WGAChartStage1
import StanleyConj.WGAOpen

/-!
# Proposition 5.2 of the window germ note, step 2: `Π°` is irreducible

Proves that the set `Π°` is irreducible (`piOIrreducible`). The statement is `PiOIrreducible`
(`WGADenseDefs.lean`).

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), proof of Proposition 5.2 (`prop:dense`), second paragraph (lines 725–734), with
the irreducibility of nested Hilbert schemes of Gangopadhyay–Rasul–Sebastian, arXiv:2209.09003v2,
Theorem 3.8 (`WGANested.lean`).

## Notation

As in `WGAChartDefs.lean`: a point of `𝔸 = 𝔸_μ × 𝔸_PQ × gl_S² × 𝔸_ν` is `(z_1, P, Q, X, Y, z_2)`,
`U_ρ` is the chart of `H_{|ρ|}` at `I_ρ` (the points `z` with `IsChartPoint ρ z`), `I(z)` is
`pointIdeal ρ z`, and `X_ρ(z)`, `Y_ρ(z)` are `mulMat ρ z .x`, `mulMat ρ z .y`. The set
`𝒜°_T = Window.Aset` is that of Definition 1.1 (ii) of the note, `Π° = piOSet`, and
`𝒳^c = xcSet` is the set of the points with `det G ≠ 0`, `z_1 ∈ U_μ`, `ℰ = 0` and `XY = YX`. The
set `N = nestedSet μ lam` consists of the pairs `(z_1, z_3) ∈ U_μ × U_λ` with `I(z_3) ⊆ I(z_1)`, and
`Ψ = psiMap`, `Ψ'` are the maps of Proposition 2.4 (`WGAChartDefs.lean`).

## The parametrization of `Π°`

For a bijection `e : B_ν ≃ S` and `v ∈ ℂ^S`, and commuting `X`, `Y` on `ℂ^S` with `a_v = det M_v ≠ 0`
(`M_v = mvOf`, Lemma 5.1), the matrix `M_v⁻¹ X M_v` is `X_ν(ζ)` for the chart coordinates `ζ` given
by its entries (`zetaOf`, `mvOf_inv_conj`), and `ζ` is the point of `U_ν` whose ideal is the
annihilator of `ℂ^S` (`zetaOf_chart`, from `chart_of_intertwine`). At a point of `𝒜°_T`, `ζ = z_2`
(`zetaOf_eq_of_chart`, from `mvOf_intertwine`), so `ζ` does not depend on `v`.

`rhoV e v y` is the point `y` of `𝔸` with `z_2` replaced by `ζ`. The maps
`Φ_v = rhoV e v ∘ Ψ` from `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S` to `𝔸` have the denominators `det g · a_v(Ψ)`,
they map the points with `(z_1, z_3) ∈ N` at which the denominator is not `0` into `Π°`, every point
of `Π°` is of this form (it is `Φ_v(Ψ'(y))` for a cyclic vector `v`), and two of them agree where
both are defined. With `N × 𝔸_ν × gl_S` irreducible (from the cited `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`), the
general `DenseAlg.isIrrSet_of_cover` gives that `Π°` is irreducible.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace DenseChart

open Window OpenPoint DenseAlg

noncomputable section

/-! ## Linear algebra: the matrices `M_v⁻¹ X M_v` -/

section Shape

variable {S : Type*} [Fintype S] [DecidableEq S] {ν : YoungDiagram}

theorem cellPow_step {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (d : Dir)
    (c : ℕ × ℕ) : cellPow M (step d c) = M d * cellPow M c := by
  cases d
  · simp only [cellPow, step, pow_succ', mul_assoc]
  · simp only [cellPow, step, pow_succ']
    rw [← mul_assoc, ← (h.symm.pow_right c.2).eq, mul_assoc]

/-- The chart coordinates of `ν` given by the entries of `M_v⁻¹ X M_v` and `M_v⁻¹ Y M_v` (rows of
`M_v` indexed by `e`). -/
def zetaOf (M : Dir → Matrix S S ℂ) (e : Cell ν ≃ S) (v : S → ℂ) : ChartVar ν → ℂ :=
  fun w => ((mvOf M e v)⁻¹ * (M w.1.1).submatrix e e * mvOf M e v) w.1.2.1 w.1.2.2

/-- If `x m_c` (or `y m_c`) is the monomial of the cell `c' = step d c` of `ν`, the column `c` of
`X M_v` (or `Y M_v`) is the column `c'` of `M_v`. -/
theorem mvOf_shift {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    (v : S → ℂ) (d : Dir) (b c : Cell ν) (hc : step d c.1 ∈ ν.cells) :
    ((M d).submatrix e e * mvOf M e v) b c = mvOf M e v b ⟨step d c.1, hc⟩ := by
  have hl : ((M d).submatrix e e * mvOf M e v) b c = ((M d * cellPow M c.1) *ᵥ v) (e b) := by
    rw [Matrix.mul_apply, ← Matrix.mulVec_mulVec]
    simp only [Matrix.submatrix_apply, mvOf]
    simp only [Matrix.mulVec, dotProduct]
    exact Equiv.sum_comp e (fun k => M d (e b) k * (cellPow M c.1 *ᵥ v) k)
  rw [hl, ← cellPow_step h]
  rfl

/-- For `a_v ≠ 0`: `M_v⁻¹ X M_v = X_ν(ζ)` and `M_v⁻¹ Y M_v = Y_ν(ζ)` for `ζ = zetaOf M e v`. -/
theorem mvOf_inv_conj {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    (v : S → ℂ) (hdet : (mvOf M e v).det ≠ 0) (d : Dir) :
    (mvOf M e v)⁻¹ * (M d).submatrix e e * mvOf M e v = mulMat ν (zetaOf M e v) d := by
  have hU : IsUnit (mvOf M e v).det := isUnit_iff_ne_zero.mpr hdet
  ext b c
  by_cases hc : step d c.1 ∈ ν.cells
  · have key : ((mvOf M e v)⁻¹ * (M d).submatrix e e * mvOf M e v) b c =
        ((mvOf M e v)⁻¹ * mvOf M e v) b ⟨step d c.1, hc⟩ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [mvOf_shift h e v d k c hc]
    simp only [mulMat, dif_neg (not_not.mpr hc)]
    rw [key, Matrix.nonsing_inv_mul _ hU, Matrix.one_apply]
    by_cases h2 : b.1 = step d c.1
    · rw [if_pos (Subtype.ext h2), if_pos h2]
    · rw [if_neg fun h' => h2 (congrArg Subtype.val h'), if_neg h2]
  · simp only [mulMat, dif_pos hc]
    rfl

/-- For `a_v ≠ 0`: `X M_v = M_v X_ν(ζ)` and `Y M_v = M_v Y_ν(ζ)`. -/
theorem intertwine_zetaOf {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    (v : S → ℂ) (hdet : (mvOf M e v).det ≠ 0) (d : Dir) :
    (M d).submatrix e e * mvOf M e v = mvOf M e v * mulMat ν (zetaOf M e v) d := by
  rw [← mvOf_inv_conj h e v hdet d, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

/-- For `a_v ≠ 0`: `ζ ∈ U_ν`, the pair `(M .x, M .y)` has a cyclic vector (`IsCyclicPair`), and
`I(ζ)` is the annihilator of `ℂ^S`. -/
theorem zetaOf_chart {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    (v : S → ℂ) (hdet : (mvOf M e v).det ≠ 0) :
    IsChartPoint ν (zetaOf M e v) ∧ IsCyclicPair (M .x) (M .y) ∧
      pointIdeal ν (zetaOf M e v) = Ideal.span {f | evalPair (M .x) (M .y) f = 0} :=
  chart_of_intertwine h e hdet (intertwine_zetaOf h e v hdet)

/-- For `a_v ≠ 0`, `ζ` is the only point of `U_ν` whose ideal is the annihilator of `ℂ^S`. -/
theorem zetaOf_eq_of_chart {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    (v : S → ℂ) (hdet : (mvOf M e v).det ≠ 0) {z2 : ChartVar ν → ℂ} (hz2 : IsChartPoint ν z2)
    (hann : pointIdeal ν z2 = Ideal.span {f | evalPair (M .x) (M .y) f = 0}) :
    zetaOf M e v = z2 := by
  funext w
  have hi := mvOf_intertwine h hz2 hann e v w.1.1
  have h2 : (mvOf M e v)⁻¹ * (M w.1.1).submatrix e e * mvOf M e v = mulMat ν z2 w.1.1 := by
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have h3 := congrFun (congrFun h2 w.1.2.1) w.1.2.2
  simp only [mulMat, dif_pos w.2] at h3
  exact h3

/-- For `a_v ≠ 0` and `a_{v'} ≠ 0`, the two points `ζ` agree. -/
theorem zetaOf_eq {M : Dir → Matrix S S ℂ} (h : Commute (M .x) (M .y)) (e : Cell ν ≃ S)
    {v v' : S → ℂ} (hdet : (mvOf M e v).det ≠ 0) (hdet' : (mvOf M e v').det ≠ 0) :
    zetaOf M e v = zetaOf M e v' := by
  obtain ⟨hz', -, hI'⟩ := zetaOf_chart h e v' hdet'
  exact zetaOf_eq_of_chart h e v hdet hz' hI'

end Shape

/-! ## The maps `rhoV` on `𝔸` -/

section Rho

variable (μ ν lam : YoungDiagram)

/-- The point `y` of `𝔸` with `z_2` replaced by `zetaOf (X, Y) e v`. -/
def rhoV (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (y : AVar μ ν lam → ℂ) :
    AVar μ ν lam → ℂ
  | .inl u => y (.inl u)
  | .inr (.inl u) => y (.inr (.inl u))
  | .inr (.inr (.inl u)) => y (.inr (.inr (.inl u)))
  | .inr (.inr (.inr w)) => zetaOf (xyM μ ν lam y) e v w

/-- `a_v` on `𝔸`: the polynomial `aPoly e v` of Lemma 5.1 in the coordinates `(X, Y, z_2)`. -/
def aV (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) : MvPolynomial (AVar μ ν lam) ℂ :=
  rename (fun a => Sum.inr (Sum.inr a)) (aPoly e v)

variable {μ ν lam}

theorem eval_aV (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (y : AVar μ ν lam → ℂ) :
    eval y (aV μ ν lam e v) = (mvOf (xyM μ ν lam y) e v).det := by
  rw [aV, eval_rename, eval_aPoly]
  rfl

theorem piOSet_sub_xcSet {y : AVar μ ν lam → ℂ} (hy : y ∈ piOSet μ ν lam) :
    y ∈ xcSet μ ν lam :=
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩

/-- `rhoV e v` maps the points of `𝒳^c` with `a_v ≠ 0` into `Π°`. -/
theorem rhoV_mem {e : Cell ν ≃ Skew μ lam} {v : Skew μ lam → ℂ} {y : AVar μ ν lam → ℂ}
    (hy : y ∈ xcSet μ ν lam) (hdet : (mvOf (xyM μ ν lam y) e v).det ≠ 0) :
    rhoV μ ν lam e v y ∈ piOSet μ ν lam := by
  have hc : Commute (xyM μ ν lam y .x) (xyM μ ν lam y .y) := hy.2.2.2
  obtain ⟨hz, hcyc, hann⟩ := zetaOf_chart (M := xyM μ ν lam y) hc e v hdet
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hcyc, hz, hann⟩

/-- `rhoV e v` is the identity on the points of `Π°` with `a_v ≠ 0`. -/
theorem rhoV_self {e : Cell ν ≃ Skew μ lam} {v : Skew μ lam → ℂ} {y : AVar μ ν lam → ℂ}
    (hy : y ∈ piOSet μ ν lam) (hdet : (mvOf (xyM μ ν lam y) e v).det ≠ 0) :
    rhoV μ ν lam e v y = y := by
  obtain ⟨hc, -, hz2, hann⟩ := hy.2.2.2
  have hz : zetaOf (xyM μ ν lam y) e v = zTwo μ ν lam y :=
    zetaOf_eq_of_chart (M := xyM μ ν lam y) hc e v hdet hz2 hann
  funext a
  rcases a with u | u | u | w
  · rfl
  · rfl
  · rfl
  · exact congrFun hz w

/-- Two of the maps `rhoV` agree at a point of `𝒳^c` where both `a_v ≠ 0` and `a_{v'} ≠ 0`. -/
theorem rhoV_congr {e : Cell ν ≃ Skew μ lam} {v v' : Skew μ lam → ℂ} {y : AVar μ ν lam → ℂ}
    (hy : y ∈ xcSet μ ν lam) (hdet : (mvOf (xyM μ ν lam y) e v).det ≠ 0)
    (hdet' : (mvOf (xyM μ ν lam y) e v').det ≠ 0) :
    rhoV μ ν lam e v y = rhoV μ ν lam e v' y := by
  have hc : Commute (xyM μ ν lam y .x) (xyM μ ν lam y .y) := hy.2.2.2
  have hz := zetaOf_eq (M := xyM μ ν lam y) hc e hdet hdet'
  funext a
  rcases a with u | u | u | w
  · rfl
  · rfl
  · rfl
  · exact congrFun hz w

/-- `rhoV e v` has the denominator `a_v`: the coordinates other than `z_2` are coordinates of `y`,
and the coordinate `(d, b, c)` of `z_2` is `(adj(M_v) X M_v)_{bc} / a_v`. -/
theorem rhoV_isFrac (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) :
    IsFrac (aV μ ν lam e v) (rhoV μ ν lam e v) := by
  intro a
  rcases a with u | u | u | w
  · exact ⟨X (.inl u), 0, fun y _ => by simp [rhoV]⟩
  · exact ⟨X (.inr (.inl u)), 0, fun y _ => by simp [rhoV]⟩
  · exact ⟨X (.inr (.inr (.inl u))), 0, fun y _ => by simp [rhoV]⟩
  · refine ⟨rename (fun a => Sum.inr (Sum.inr a))
      (((mvMat e v).adjugate * (genXY μ ν lam w.1.1).submatrix e e * mvMat e v) w.1.2.1 w.1.2.2),
      1, fun y hy => ?_⟩
    rw [eval_aV] at hy ⊢
    rw [eval_rename]
    set z : ACoord μ ν lam → ℂ := y ∘ fun a => Sum.inr (Sum.inr a)
    have hmap : ((mvMat e v).adjugate * (genXY μ ν lam w.1.1).submatrix e e * mvMat e v).map
        (eval z) = (mvOf (xyM μ ν lam y) e v).adjugate * (xyM μ ν lam y w.1.1).submatrix e e *
          mvOf (xyM μ ν lam y) e v := by
      rw [Matrix.map_mul, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
        RingHom.mapMatrix_apply, map_mvMat, ← Matrix.submatrix_map, map_genXY]
      rfl
    have hentry := congrFun (congrFun hmap w.1.2.1) w.1.2.2
    rw [Matrix.map_apply] at hentry
    rw [hentry]
    show ((mvOf (xyM μ ν lam y) e v)⁻¹ * (xyM μ ν lam y w.1.1).submatrix e e *
      mvOf (xyM μ ν lam y) e v) w.1.2.1 w.1.2.2 * (mvOf (xyM μ ν lam y) e v).det ^ 1 = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, pow_one]
    field_simp

end Rho

/-! ## The irreducible set `N × 𝔸_ν × gl_S` and the map `Ψ` -/

section Domain

variable {μ ν lam : YoungDiagram}

variable (μ ν lam) in
/-- The coordinates `((z_1, z_3), (z_2, g - 1))` of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S`, reordered. -/
def lvarEquiv :
    (ChartVar μ ⊕ ChartVar lam) ⊕ (ChartVar ν ⊕ (Skew μ lam × Skew μ lam)) ≃ LVar μ ν lam where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr c) => .inl (.inr (.inr c))
    | .inr (.inl b) => .inl (.inr (.inl b))
    | .inr (.inr p) => .inr p
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr (.inl b)) => .inr (.inl b)
    | .inl (.inr (.inr c)) => .inl (.inr c)
    | .inr p => .inr (.inr p)
  left_inv := by
    intro x
    rcases x with (a | c) | (b | p) <;> rfl
  right_inv := by
    intro x
    rcases x with (a | b | c) | p <;> rfl

variable (μ ν lam) in
/-- The set `N × 𝔸_ν × gl_S`: the points `(z_1, z_2, z_3, g)` with `(z_1, z_3) ∈ N`. -/
def nestW : Set (LVar μ ν lam → ℂ) :=
  {x | Sum.elim (zOneL μ ν lam x) (zThreeL μ ν lam x) ∈ nestedSet μ lam}

/-- For `μ ⊆ λ`, `(0, 0) ∈ μ` and `|μ| < |λ|`, the set `N × 𝔸_ν × gl_S` (`nestW μ ν lam`) is
irreducible, from the cited `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`. -/
theorem isIrrSet_nestW (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (hlt : μ.size < lam.size) :
    IsIrrSet (nestW μ ν lam) := by
  have h1 : IsIrrSet (nestedSet μ lam) :=
    gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds μ lam hle ((YoungDiagram.mem_cells _).mp h0) hlt
  have h2 := isIrrSet_comp_equiv
    (isIrrSet_prod (τ := ChartVar ν ⊕ (Skew μ lam × Skew μ lam)) h1) (lvarEquiv μ ν lam)
  have hW : nestW μ ν lam =
      {x | x ∘ (lvarEquiv μ ν lam) ∈ {w | w ∘ Sum.inl ∈ nestedSet μ lam}} := by
    ext x
    simp only [nestW, Set.mem_setOf_eq]
    rw [show (x ∘ (lvarEquiv μ ν lam)) ∘ Sum.inl = Sum.elim (zOneL μ ν lam x) (zThreeL μ ν lam x)
      from funext fun a => by cases a <;> rfl]
  rw [hW]
  exact h2

/-- `Ψ` has the denominator `det g` (`ChartIso`, third part). -/
theorem psi_isFrac (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) :
    IsFrac (psiDen μ ν lam) (psiMap μ ν lam) := by
  intro w
  obtain ⟨f, k, hf⟩ := (chartIso μ ν lam hle h0).2.2.1 w
  refine ⟨f, k, fun x hx => ?_⟩
  rw [ChartNum.eval_psiDen] at hx ⊢
  rw [hf x hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

end Domain

/-! ## `Π°` is irreducible -/

/- Proof (source). Note, proof of Proposition 5.2, second paragraph (lines 725–734), and
Proposition 2.3 (`prop:nested`, `nestedChart`). In TeX:

Let $N\subset U_\mu\times U_\lambda$ be the set of the pairs $(z_1,z_3)$ with
$I(z_3)\subset I(z_1)$; $N$ is irreducible (cited, `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`), hence so is
$W:=N\times\mathbb A_\nu\times\mathfrak{gl}_S$ (`isIrrSet_prod`, `isIrrSet_comp_equiv`). Fix a
bijection $e\colon B_\nu\to S$. For $v\in\mathbb C^S$ and $y\in\mathbb A$ let $\rho_v(y)$ be $y$
with $z_2$ replaced by the chart coordinates of $M_v^{-1}XM_v$, $M_v^{-1}YM_v$, where
$M_v=M_v(X,Y)$; its coordinates are polynomials divided by $a_v=\det M_v$. Put
$\Phi_v:=\rho_v\circ\Psi$, with the denominator $D_v:=\det g\cdot a_v(\Psi)\det g^{K}$
(`IsFrac.comp`; $\Psi$ has the denominator $\det g$ by Proposition 2.4).
(a) If $x\in W$ and $D_v(x)\neq0$, then $x$ lies in the domain of Proposition 2.3(ii), so
$y:=\Psi(x)\in\mathcal X^{\rm c}$: $\det G(y)\neq0$, $z_1\in U_\mu$, $\mathcal E(y)=0$, $XY=YX$.
Since $a_v(X,Y)\neq0$, $M_v^{-1}XM_v=X_\nu(\zeta)$ and $M_v^{-1}YM_v=Y_\nu(\zeta)$ for the
$\zeta$ above (the column $c$ of $XM_v$ is the column $xc$ of $M_v$ when $xc\in B_\nu$), and then
$\zeta\in U_\nu$, $v$ is cyclic and $I(\zeta)$ is the annihilator (`chart_of_intertwine`). So
$\Phi_v(x)\in\Pi^\circ$.
(b) If $y\in\Pi^\circ$, then $y\in\mathcal X^{\rm c}$, $x:=\Psi'(y)\in W$ and $\Psi(x)=y$
(Proposition 2.3(ii)). For a cyclic vector $v$, $a_v(y)\neq0$ (Lemma 5.1), and
$XM_v=M_vX_\nu(z_2)$, $YM_v=M_vY_\nu(z_2)$ (`mvOf_intertwine`), so $\rho_v(y)=y$ and
$\Phi_v(x)=y$ with $D_v(x)\neq0$.
(c) Let $x\in W$ with $D_v(x)\neq0$ and $D_{v'}(x)\neq0$, and let $\zeta$, $\zeta'$ be the
points of (a) for $v$ and $v'$. Both lie in $U_\nu$ and have the annihilator as ideal; the
argument of (b) with $z_2:=\zeta'$ gives $M_v^{-1}XM_v=X_\nu(\zeta')$, so $\zeta=\zeta'$
(`zetaOf_eq`) and $\Phi_v(x)=\Phi_{v'}(x)$.
Then $\Pi^\circ$ is irreducible (`isIrrSet_of_cover`): if $fg$ vanishes on $\Pi^\circ$ while
$f(\Phi_v(x_1))\neq0$ and $g(\Phi_{v'}(x_2))\neq0$, then the numerators $F_v$, $G_{v'}$ of
$f\circ\Phi_v$, $g\circ\Phi_{v'}$ satisfy: $F_vG_{v'}D_vD_{v'}$ vanishes on $W$ by (a) and (c),
while none of the four factors vanishes on $W$.

Departure: the note says that $\Psi'$ is a homeomorphism from $\Pi^\circ$ onto $N'\times\GL_S$ and
that $N'\times\GL_S$ is irreducible. Here no homeomorphism is formed: the maps $\Phi_v$, defined on
the open subsets $D_v\neq0$ of $W$, whose images cover $\Pi^\circ$, are used directly, with
irreducibility in the form `IsIrrSet`. The set $N'$ of the note is the union over $v$ of the points of $N$ with
$a_v\neq0$. -/
/-- **`Π°` is irreducible** (proof of Proposition 5.2, second paragraph). -/
theorem piOIrreducible : PiOIrreducible := by
  intro μ ν lam hle h0 hsize hlt
  obtain ⟨e⟩ := nonempty_cellEquiv hle hsize
  have hNC := nestedChart μ ν lam hle h0
  have hcomp := fun v : Skew μ lam → ℂ => (psi_isFrac (ν := ν) hle h0).comp (rhoV_isFrac e v)
  choose E K hE hfrac using hcomp
  -- the denominator `D_v = det g · E_v` is not `0` exactly when `det g ≠ 0` and `a_v(Ψ) ≠ 0`
  have hD : ∀ v x, eval x (psiDen μ ν lam * E v) ≠ 0 ↔
      (gOf μ ν lam x).det ≠ 0 ∧ (mvOf (xyM μ ν lam (psiMap μ ν lam x)) e v).det ≠ 0 := by
    intro v x
    rw [map_mul, ← ChartNum.eval_psiDen, ← eval_aV]
    constructor
    · intro h
      have hg := left_ne_zero_of_mul h
      refine ⟨hg, fun ha => right_ne_zero_of_mul h ?_⟩
      rw [← hE v x hg, ha, zero_mul]
    · rintro ⟨hg, ha⟩
      rw [← hE v x hg]
      exact mul_ne_zero hg (mul_ne_zero ha (pow_ne_zero _ hg))
  refine isIrrSet_of_cover (isIrrSet_nestW hle h0 hlt) (fun v => psiDen μ ν lam * E v)
    (fun v => rhoV μ ν lam e v ∘ psiMap μ ν lam) hfrac ?_ ?_ ?_
  · intro v x hx hDx
    obtain ⟨hg, ha⟩ := (hD v x).mp hDx
    exact rhoV_mem (hNC.2.1 x ⟨hx, hg⟩).1 ha
  · intro y hy
    obtain ⟨hxN, hxy⟩ := hNC.2.2.1 y (piOSet_sub_xcSet hy)
    obtain ⟨hc, hcyc, hz2, hann⟩ := hy.2.2.2
    obtain ⟨v, hv⟩ := hcyc
    have ha : (mvOf (xyM μ ν lam y) e v).det ≠ 0 :=
      mvOf_det_ne_zero (M := xyM μ ν lam y) hc hz2 hann e hv
    refine ⟨v, psiInv μ ν lam y, hxN.1, (hD v _).mpr ⟨hxN.2, by rw [hxy]; exact ha⟩, ?_⟩
    show rhoV μ ν lam e v (psiMap μ ν lam (psiInv μ ν lam y)) = y
    rw [hxy]
    exact rhoV_self hy ha
  · intro v v' x hx hDx hDx'
    obtain ⟨hg, ha⟩ := (hD v x).mp hDx
    obtain ⟨-, ha'⟩ := (hD v' x).mp hDx'
    exact rhoV_congr (hNC.2.1 x ⟨hx, hg⟩).1 ha ha'

end

end DenseChart

end WGA

end UnionCorr
