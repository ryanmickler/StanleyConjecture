import StanleyConj.WGAEmptyNum

/-!
# The algebraic window germ theorem for `μ = ∅` (note §7)

Proves `windowGermTCw_empty`: the statement `WGA.WindowGermTCw` (`GenWindowGerm.lean`) holds
for every triple `(∅, ν; λ)` with `|λ| = |ν|`, in the form `WGA.WindowGermTCwAt ⊥ ν lam`
(`GenWindowGerm.lean`). With `windowGermTCw_of_nonempty`, `WindowGermTCw` follows from its case
`μ ≠ ∅` (the cell `(0, 0)` lies in `μ`).

The files:
* `WGAEmptyDefs.lean`: the space `𝔸 = ℂ^S × gl_S² × 𝔸_ν`, the maps `Ψ`, `Ψ'` and
  their numerators;
* `WGAEmptyChart.lean`: `Ψ` and `Ψ'` are inverse bijections between `𝔏°_T × GL_S` and the points
  of `𝒜°_T × ℂ^S` with `det G ≠ 0`;
* `WGAEmptyNum.lean`: evaluations, base points and degrees of the numerators;
* this file: the four identities of `tcEquiv_of_fracMaps` (`WGAChartGen.lean`), the isomorphism
  of tangent cones, the character of the free factor, and the theorem.

There is no outside input: every step is a polynomial identity, linear algebra, or the description
of Haiman's charts in `UnionChart.lean`.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), §7 (`sec:empty`, lines 805–822), the case `μ = ∅`.

## Notation

`S = B_λ` is the set of the boxes of `λ/∅`, `ι : F ≃ S` a bijection, `d(k) = cellWt k`, and `𝕋` the
torus with the characters `ε₁`, `ε₂`. `𝔏_T` is the union correspondence in the chart at `I_T`, with
ideal `unionIdeal ⊥ ν lam`, and `𝔏°_T = unionSet ⊥ ν lam`. `𝒜_T` is the closure of
`𝒜°_T = Window.Aset ⊥ ν lam`, with ideal `Aideal ⊥ ν lam`, `a_T = (X_T, Y_T, 0)` is its base point
and `e_0 = e_{(0,0)}`. The ideal `I` of `𝔏_T × gl_S`, in the coordinates `(z, g - 1)`, and the ideal
`I'` of `𝒜_T × ℂ^S`, in the coordinates `(X - X_T, Y - Y_T, z_2, v - e_0)`, are the extensions of
these ideals along `rename Sum.inl`. The map `Ψ` is `N / D` with the numerators `N = psiENum` and
the denominator `D = det g` (`psiDen`), and `Ψ'` is `N' / D'` with `N' = psiEInvNum` and
`D' = det G` (`psiEInvDen`). For a polynomial `f` and `k ∈ ℕ`, `homFrac N D k f` is
`Σ_{j ≤ k} D^{k-j} f_j(N)`, with `f_j` the homogeneous component of degree `j` of `f`. For
`k ≥ deg f` its value at a point with `D ≠ 0` is `D^k f(N/D)`.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace Empty

open Window

noncomputable section

/-! ## Evaluations of the composites -/

section Identities

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

theorem eval_homFrac_psiE (x : LVar ⊥ ν lam → ℂ) (hx : (gOf ⊥ ν lam x).det ≠ 0) (k : ℕ)
    (g : MvPolynomial (EVar ν lam F) ℂ) (hk : g.totalDegree ≤ k) :
    eval x (homFrac (psiENum ι) (psiDen ⊥ ν lam) k g) =
      (gOf ⊥ ν lam x).det ^ k * eval (psiE ι x) g := by
  rw [eval_homFrac _ _ k g hk x (by rwa [ChartNum.eval_psiDen]), ChartNum.eval_psiDen]
  have e : (fun w => eval x (psiENum ι w) / (gOf ⊥ ν lam x).det) = psiE ι x := by
    funext w
    rw [eval_psiENum, psiENumR_eq ι x hx]
    field_simp
  rw [e]

theorem eval_homFrac_psiEInv (y : EVar ν lam F → ℂ) (hy : (gE ι y).det ≠ 0) (k : ℕ)
    (f : MvPolynomial (LVar ⊥ ν lam) ℂ) (hk : f.totalDegree ≤ k) :
    eval y (homFrac (psiEInvNum ι) (psiEInvDen ι) k f) =
      (gE ι y).det ^ k * eval (psiEInv ι y) f := by
  rw [eval_homFrac _ _ k f hk y (by rwa [eval_psiEInvDen]), eval_psiEInvDen]
  have e : (fun v => eval y (psiEInvNum ι v) / (gE ι y).det) = psiEInv ι y := by
    funext v
    rw [eval_psiEInvNum, psiEInvNumR_eq ι y hy]
    field_simp
  rw [e]

theorem sum_elim_eq (y : EVar ν lam F → ℂ) :
    Sum.elim (fun a => y (.inl a)) (fun j => y (.inr j)) = y := by
  funext w
  rcases w with a | j <;> rfl

/-! ## The four identities -/

/-- **The pull-back along `Ψ` of `I'`, cleared of denominators, lies in `I`.** For `g ∈ I'` of
total degree `k`, the polynomial `D · homFrac N D k g` lies in `I`. This is the statement that `Ψ`
maps `𝔏°_T × GL_S` into `𝒜°_T × ℂ^S`, written with the numerators. -/
theorem hfwd (g : MvPolynomial (EVar ν lam F) ℂ)
    (hg : g ∈ (Aideal ⊥ ν lam).map (rename Sum.inl)) :
    psiDen ⊥ ν lam * homFrac (psiENum ι) (psiDen ⊥ ν lam) g.totalDegree g ∈
      (unionIdeal ⊥ ν lam).map (rename Sum.inl) := by
  apply ChartNum.mem_I_of
  intro x hx
  rw [map_mul, ChartNum.eval_psiDen]
  by_cases hd : (gOf ⊥ ν lam x).det = 0
  · rw [hd, zero_mul]
  · rw [eval_homFrac_psiE ι x hd _ g le_rfl, ← sum_elim_eq (psiE ι x),
      eval_eq_zero_of_mem_map_rename_inl (Aset ⊥ ν lam) g hg (psiE_mem_Aset ι x hx hd),
      mul_zero, mul_zero]

/-- **The pull-back along `Ψ'` of `I`, cleared of denominators, lies in `I'`.** For `f ∈ I` of
total degree `k`, the polynomial `D' · homFrac N' D' k f` lies in `I'`. This is the statement that
`Ψ'` maps the points of `𝒜°_T × ℂ^S` with `det G ≠ 0` into `𝔏°_T × GL_S`, written with the
numerators. -/
theorem hbwd (f : MvPolynomial (LVar ⊥ ν lam) ℂ)
    (hf : f ∈ (unionIdeal ⊥ ν lam).map (rename Sum.inl)) :
    psiEInvDen ι * homFrac (psiEInvNum ι) (psiEInvDen ι) f.totalDegree f ∈
      (Aideal ⊥ ν lam).map (rename Sum.inl) := by
  apply mem_map_rename_inl_vanishing
  intro z hz w
  rw [map_mul, eval_psiEInvDen]
  by_cases hd : (gE ι (Sum.elim z w)).det = 0
  · rw [hd, zero_mul]
  · rw [eval_homFrac_psiEInv ι _ hd _ f le_rfl,
      ChartNum.eval_of_mem_I_unionSet ⊥ ν lam hf _ (psiEInv_mem_unionSet ι _ hz hd),
      mul_zero, mul_zero]

/-- **`Ψ' ∘ Ψ = id` on `𝔏_T × GL_S`, cleared of denominators.** For a coordinate `v` of
`𝔏_T × gl_S` and `k` at least the total degrees of `N'_v` and of `D'`, the polynomial
`D · (homFrac N D k N'_v - v · homFrac N D k D')` lies in `I`. -/
theorem hcomp_mem (v : LVar ⊥ ν lam) (k : ℕ) (hk1 : (psiEInvNum ι v).totalDegree ≤ k)
    (hk2 : (psiEInvDen (ν := ν) ι).totalDegree ≤ k) :
    psiDen ⊥ ν lam * (homFrac (psiENum ι) (psiDen ⊥ ν lam) k (psiEInvNum ι v) -
      X v * homFrac (psiENum ι) (psiDen ⊥ ν lam) k (psiEInvDen ι)) ∈
      (unionIdeal ⊥ ν lam).map (rename Sum.inl) := by
  apply ChartNum.mem_I_of
  intro x _
  rw [map_mul, ChartNum.eval_psiDen]
  by_cases hd : (gOf ⊥ ν lam x).det = 0
  · rw [hd, zero_mul]
  · have hG : (gE ι (psiE ι x)).det ≠ 0 := by rwa [gE_psiE ι x hd]
    rw [map_sub, map_mul, eval_X, eval_homFrac_psiE ι x hd _ _ hk1,
      eval_homFrac_psiE ι x hd _ _ hk2, eval_psiEInvNum, eval_psiEInvDen,
      psiEInvNumR_eq ι _ hG, psiEInv_psiE ι x hd]
    ring

/-- **`Ψ' ∘ Ψ = id`, in the form of `tcEquiv_of_fracMaps`.** For every coordinate `v` of
`𝔏_T × gl_S` there are `k`, at least the total degrees of `N'_v` and of `D'`, and a polynomial `u`
with `u(0) ≠ 0` such that `u · (homFrac N D k N'_v - v · homFrac N D k D')` lies in `I`. -/
theorem hcomp (v : LVar ⊥ ν lam) :
    ∃ k : ℕ, (psiEInvNum ι v).totalDegree ≤ k ∧ (psiEInvDen (ν := ν) ι).totalDegree ≤ k ∧
      ∃ u : MvPolynomial (LVar ⊥ ν lam) ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac (psiENum ι) (psiDen ⊥ ν lam) k (psiEInvNum ι v) -
          X v * homFrac (psiENum ι) (psiDen ⊥ ν lam) k (psiEInvDen ι)) ∈
          (unionIdeal ⊥ ν lam).map (rename Sum.inl) :=
  ⟨max (psiEInvNum ι v).totalDegree (psiEInvDen (ν := ν) ι).totalDegree,
    le_max_left _ _, le_max_right _ _, psiDen ⊥ ν lam,
    by rw [ChartNum.constantCoeff_psiDen]; exact one_ne_zero,
    hcomp_mem ι v _ (le_max_left _ _) (le_max_right _ _)⟩

/-- **`Ψ ∘ Ψ' = id` on `𝒜_T × ℂ^S`, cleared of denominators.** For a coordinate `w` of
`𝒜_T × ℂ^S` and `k` at least the total degrees of `N_w` and of `D`, the polynomial
`D' · (homFrac N' D' k N_w - w · homFrac N' D' k D)` lies in `I'`. -/
theorem hcomp'_mem (w : EVar ν lam F) (k : ℕ) (hk1 : (psiENum ι w).totalDegree ≤ k)
    (hk2 : (psiDen ⊥ ν lam).totalDegree ≤ k) :
    psiEInvDen ι * (homFrac (psiEInvNum ι) (psiEInvDen ι) k (psiENum ι w) -
      X w * homFrac (psiEInvNum ι) (psiEInvDen ι) k (psiDen ⊥ ν lam)) ∈
      (Aideal ⊥ ν lam).map (rename Sum.inl) := by
  apply mem_map_rename_inl_vanishing
  intro z hz w'
  rw [map_mul, eval_psiEInvDen]
  by_cases hd : (gE ι (Sum.elim z w')).det = 0
  · rw [hd, zero_mul]
  · have hc : xyE (Sum.elim z w') .x * xyE (Sum.elim z w') .y =
        xyE (Sum.elim z w') .y * xyE (Sum.elim z w') .x := hz.1
    have hg : (gOf ⊥ ν lam (psiEInv ι (Sum.elim z w'))).det ≠ 0 := by rwa [gOf_psiEInv]
    rw [map_sub, map_mul, eval_X, eval_homFrac_psiEInv ι _ hd _ _ hk1,
      eval_homFrac_psiEInv ι _ hd _ _ hk2, eval_psiENum, ChartNum.eval_psiDen,
      psiENumR_eq ι _ hg, psiE_psiEInv ι _ hc hd, gOf_psiEInv]
    ring

/-- **`Ψ ∘ Ψ' = id`, in the form of `tcEquiv_of_fracMaps`.** For every coordinate `w` of
`𝒜_T × ℂ^S` there are `k`, at least the total degrees of `N_w` and of `D`, and a polynomial `u` with
`u(0) ≠ 0` such that `u · (homFrac N' D' k N_w - w · homFrac N' D' k D)` lies in `I'`. -/
theorem hcomp' (w : EVar ν lam F) :
    ∃ k : ℕ, (psiENum ι w).totalDegree ≤ k ∧ (psiDen ⊥ ν lam).totalDegree ≤ k ∧
      ∃ u : MvPolynomial (EVar ν lam F) ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac (psiEInvNum ι) (psiEInvDen ι) k (psiENum ι w) -
          X w * homFrac (psiEInvNum ι) (psiEInvDen ι) k (psiDen ⊥ ν lam)) ∈
          (Aideal ⊥ ν lam).map (rename Sum.inl) :=
  ⟨max (psiENum ι w).totalDegree (psiDen ⊥ ν lam).totalDegree,
    le_max_left _ _, le_max_right _ _, psiEInvDen ι,
    by rw [constantCoeff_psiEInvDen]; exact one_ne_zero,
    hcomp'_mem ι w _ (le_max_left _ _) (le_max_right _ _)⟩

end Identities

/-! ## The tangent cones -/

/- Proof (source). Note §7, lines 813–822: "As in Proposition 2.4, `𝔏_T × GL_S ≅ (ℂ^S × 𝒜_T) ∩ D_G`,
with `(0, 1) ↦ (e_0, a_T)`. This gives Theorem 1.2 with the free factor `ℂ^S`." In TeX:

Let $I$ be the ideal of $\mathfrak L_T \times \mathfrak{gl}_S$ in the coordinates $(z, g - 1)$ and
$I'$ the ideal of $\mathcal A_T \times \mathbb C^S$ in the coordinates $(X - X_T, Y - Y_T, z_2,
v - e_0)$. Write $\Psi = N/D$ with $D = \det g$ and $\Psi' = N'/D'$ with $D' = \det G$, where the
inverses are replaced by adjugates. Then $D(0) = D'(0) = 1$ ($G(e_0, X_T, Y_T) = 1$, because
$m_b(X_T, Y_T) e_0 = e_b$), $N(0) = 0$ because $\Psi(0, 1) = (e_0, a_T)$, and $N'(0) = 0$ because
$\Psi'(e_0, a_T) = (0, 1)$. For $g \in I'$ of total degree $k$, $D \cdot D^k g(N/D)$ vanishes on
$\mathfrak L^\circ_T \times \mathfrak{gl}_S$: where $D = 0$ because of the factor $D$, and where
$D \ne 0$ it is $D^{k+1} g(\Psi)$ with $\Psi \in \mathcal A^\circ_T \times \mathbb C^S$. So it lies
in $I$. For $f \in I$, $D' \cdot D'^k f(N'/D')$ vanishes on $\mathcal A^\circ_T \times \mathbb C^S$
in the same way, because $\Psi'$ maps the points with $\det G \ne 0$ into
$\mathfrak L^\circ_T \times \mathrm{GL}_S$; so it lies in $I'$. The identities
$\Psi' \circ \Psi = \mathrm{id}$ and $\Psi \circ \Psi' = \mathrm{id}$, multiplied by powers of
$D$ and $D'$, lie in $I$ and $I'$. By the statement on tangent cones under maps with denominators
(`tcEquiv_of_fracMaps`), the two linear parts induce mutually inverse isomorphisms of the
quotients by the tangent cone ideals, and the isomorphism sends the coordinate $v$ to the class of
the linear part of $N'_v$. That linear part is homogeneous of the degree of $v$ for $\mathbb T$ and of total degree
$1$, because $N'_v$ is homogeneous for $\mathbb T$ of the degree of $v$: the entries of $X$, $Y$,
$v$, $G$, $\operatorname{adj} G$ in the places $(k, l)$, $k$ have the degrees
$\varepsilon_d + d(l) - d(k)$, $-d(k)$, $d(l) - d(k)$, $d(l) - d(k)$.

Departures from the note. The note passes through the isomorphism of varieties
$\mathfrak L_T \times \mathrm{GL}_S \cong (\mathbb C^S \times \mathcal A_T) \cap D_G$, the density
of the points with $(X, Y, z_2) \in \mathcal A^\circ_T$, and the induced isomorphism of graded
rings. The Lean proof works with the maps with denominators and the tangent cone ideals directly,
as `chartTC_of_nested` does for $\mu \ne \varnothing$. It uses the bijection only at the points of
$\mathfrak L^\circ_T \times \mathrm{GL}_S$ and of $\mathcal A^\circ_T \times \mathbb C^S$ with
$\det G \ne 0$. At the other points the factor $D$, respectively $D'$, is $0$, and
$D(0) = D'(0) = 1$, so no density statement is needed: $I'$ is the ideal of the polynomials that
vanish on $\mathcal A^\circ_T \times \mathbb C^S$, which is the ideal of its closure. -/
/-- **`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_{(e_0, a_T)}(ℂ^S × 𝒜_T)` for `μ = ∅`** (note §7), for tangent
cone ideals: an isomorphism that sends each coordinate to the class of a linear form, homogeneous
for `𝕋` and the total degree, with the degrees `-d(ι j)` on the coordinates of `ℂ^S`. -/
theorem tcEquiv_empty (ν lam : YoungDiagram) {F : Type} (ι : F ≃ Skew ⊥ lam) :
    ∃ e : (MvPolynomial (LVar ⊥ ν lam) ℂ ⧸
          tangentConeIdeal ((unionIdeal ⊥ ν lam).map (rename Sum.inl))) ≃ₐ[ℂ]
        (MvPolynomial (EVar ν lam F) ℂ ⧸
          tangentConeIdeal ((Aideal ⊥ ν lam).map (rename Sum.inl))),
      IsLinearIso e ∧
      IsEquivariant (refineW TBasis.deg (lWt ⊥ ν lam))
        (refineW TBasis.deg (wE ι)) e := by
  obtain ⟨e, he⟩ := tcEquiv_of_fracMaps ((unionIdeal ⊥ ν lam).map (rename Sum.inl))
    ((Aideal ⊥ ν lam).map (rename Sum.inl)) (psiENum ι) (psiDen ⊥ ν lam) (psiEInvNum ι)
    (psiEInvDen ι) (ChartNum.constantCoeff_psiDen ⊥ ν lam) (constantCoeff_psiEInvDen ι)
    (constantCoeff_psiENum ι) (constantCoeff_psiEInvNum ι)
    (fun g hg => ⟨psiDen ⊥ ν lam, by rw [ChartNum.constantCoeff_psiDen]; exact one_ne_zero,
      hfwd ι g hg⟩)
    (fun f hf => ⟨psiEInvDen ι, by rw [constantCoeff_psiEInvDen]; exact one_ne_zero,
      hbwd ι f hf⟩)
    (hcomp ι) (hcomp' ι)
  refine ⟨e, fun v => ⟨_, homogeneousComponent_isHomogeneous 1 _, he v⟩,
    fun v => ⟨_, ?_, he v⟩⟩
  exact ChartNum.homogeneousComponent_one_refine (wE ι) (psiEInvNum_isWeightedHomogeneous ι v)

/-! ## The character of the free factor -/

/-- The involution `conj` of characters sends `e^w` to `e^{-w}`. -/
theorem conj_ex' (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex, Finsupp.mapDomain_single]

/-- The involution `conj` of characters commutes with finite sums. -/
theorem conj_sum' {κ : Type*} (s : Finset κ) (g : κ → Char) :
    conj (∑ i ∈ s, g i) = ∑ i ∈ s, conj (g i) :=
  map_sum (AddMonoidHom.mk' conj (AddMonoidAlgebra.mapDomain_add _)) g s

/- Proof (source). Note §7, last sentence: "the free factor `ℂ^S`, whose coordinates have the
degrees `-d(k)`: formula (1.1) for `μ = ∅`." In TeX: for $\mu = \varnothing$,
$\sum_{b \in B_\mu}(e^{U_b} + e^{-L_b}) = 0$ and $Q_\mu = 0$, so (1.1) is $\operatorname{conj}(Q_S)
= \sum_{k \in S} e^{-d(k)}$ with $S = B_\lambda$. The coordinate $j$ of the free factor has the
degree $-d(\iota(j))$, and $\iota$ is a bijection onto $S$. -/
/-- **The character of the free factor for `μ = ∅`**: the degrees `-d(ι j)` are the exponents of
formula (1.1) of the note, `ch(T_∅) + (1 - (1-u)(1-v) Q_∅) conj(Q_S) = conj(Q_S)`. -/
theorem sum_ex_lE (lam : YoungDiagram) {F : Type} [Fintype F] (ι : F ≃ Skew ⊥ lam) :
    ∑ j, ex (lE ι j) = tanChar ⊥ +
      (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar (⊥ : YoungDiagram).cells) *
        conj (qChar (lam.cells \ (⊥ : YoungDiagram).cells)) := by
  have ht : tanChar ⊥ = 0 := by
    rw [tanChar, YoungDiagram.cells_bot, Finset.sum_empty]
  have hq : qChar (⊥ : YoungDiagram).cells = 0 := by
    rw [qChar, YoungDiagram.cells_bot, Finset.sum_empty]
  calc ∑ j, ex (lE ι j) = ∑ k : Skew ⊥ lam, ex (-cellWt k.1) :=
        Equiv.sum_comp ι (fun k : Skew ⊥ lam => ex (-cellWt k.1))
    _ = ∑ c ∈ lam.cells \ (⊥ : YoungDiagram).cells, ex (-cellWt c) :=
        Finset.sum_coe_sort _ (fun c => ex (-cellWt c))
    _ = conj (qChar (lam.cells \ (⊥ : YoungDiagram).cells)) := by
        rw [qChar, conj_sum']
        simp only [conj_ex']
    _ = _ := by
        rw [ht, hq]
        ring

/-! ## The theorem -/

/- Proof (source). Note §7 (lines 805–822), Theorem 1.2 for $\mu = \varnothing$. In TeX: here
$2|\mu| + |\nu| = |\nu| = |\lambda| = |S|$, so there is a bijection
$\iota : \{0, \dots, 2|\mu| + |\nu| - 1\} \to S$. By `tcEquiv_empty` for this $\iota$, the tangent
cone of $\mathfrak L_T \times \mathrm{GL}_S$ at $(0, 1)$ and the tangent cone of
$\mathcal A_T \times \mathbb C^{2|\mu| + |\nu|}$ at $(a_T, 0)$ have isomorphic coordinate rings, by
an isomorphism homogeneous for $\mathbb T$ and the total degree, where the coordinate $j$ of the
free factor has the degree $L_j = -d(\iota(j))$. The degree $L_j$ has no component of total
degree, and $\sum_j e^{L_j}$ is (1.1) for $\mu = \varnothing$ (`sum_ex_lE`). -/
/-- **The window germ theorem for `μ = ∅`** (note §7): `WindowGermTCw` for the triples
`(∅, ν; λ)`. -/
theorem windowGermTCwAt_empty (ν lam : YoungDiagram)
    (hs : lam.size = (⊥ : YoungDiagram).size + ν.size) : WindowGermTCwAt ⊥ ν lam := by
  have h0 : (⊥ : YoungDiagram).size = 0 := by
    rw [YoungDiagram.size, YoungDiagram.cells_bot, Finset.card_empty]
  have hcard : Fintype.card (Fin (2 * (⊥ : YoungDiagram).size + ν.size)) =
      Fintype.card (Skew ⊥ lam) := by
    rw [Fintype.card_fin, Fintype.card_coe, YoungDiagram.cells_bot, Finset.sdiff_empty]
    rw [h0] at hs ⊢
    rw [YoungDiagram.size] at hs
    omega
  let ι := Fintype.equivOfCardEq hcard
  obtain ⟨e, -, he⟩ := tcEquiv_empty ν lam ι
  refine ⟨lE ι, e, fun j => ?_, sum_ex_lE lam ι, he⟩
  simp [lE, cellWt]

/-- **The window germ theorem for `μ = ∅`**, as the instance `μ := ⊥` of `WindowGermTCw`. -/
theorem windowGermTCw_empty : ∀ ν lam : YoungDiagram, (⊥ : YoungDiagram) ≤ lam →
    lam.size = (⊥ : YoungDiagram).size + ν.size → WindowGermTCwAt ⊥ ν lam :=
  fun ν lam _ hs => windowGermTCwAt_empty ν lam hs

/- Proof (source). Not a step of the note; the case split of its Sections 2–6 ($\mu \ne
\varnothing$) and Section 7 ($\mu = \varnothing$). In TeX: a Young diagram $\mu$ either contains
the cell $(0, 0)$, or it has no cell, because every cell $(i, j)$ of $\mu$ gives $(0, 0) \in \mu$.
In the first case the hypothesis applies, in the second $\mu = \varnothing$ and
`windowGermTCw_empty` applies. -/
/-- **`WindowGermTCw` from its case `μ ≠ ∅`**: the case `μ = ∅` is `windowGermTCw_empty`. -/
theorem windowGermTCw_of_nonempty
    (h : ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells →
      lam.size = μ.size + ν.size → WindowGermTCwAt μ ν lam) :
    WindowGermTCw := by
  rw [windowGermTCw_iff]
  intro μ ν lam hle hs
  by_cases h0 : (0, 0) ∈ μ.cells
  · exact h μ ν lam hle h0 hs
  · have hμ : μ = ⊥ := by
      apply YoungDiagram.ext
      rw [YoungDiagram.cells_bot, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, j⟩ hc
      exact h0 (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hc)
    subst hμ
    exact windowGermTCw_empty ν lam hle hs

end

end Empty

end WGA

end UnionCorr
