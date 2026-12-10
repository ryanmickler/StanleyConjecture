import StanleyConj.WGAChartTC

/-!
# Proposition 2.4, `Ψ : 𝔏_T × GL_S → Π ∩ D_G` (`ChartIso`)

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), Proposition 2.4 (lines 306–334), derived from Proposition 2.3
(`NestedChart`, a hypothesis of `chartIso_of_nested`). The polynomial identities are those of
`WGAChartTC.lean` (`hfwd`, `hbwd`, `hcomp_mem`, `hcomp'_mem`) and one more, `hdet_mem`
(`G ∘ Ψ = g`, so `det G ∘ Ψ = det g`). They vanish on `𝔏°_T × gl_S`, respectively at the points
`y - p`, `y ∈ Π°_dis`, so they lie in the ideals, and therefore vanish on the closures.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

namespace ChartNum

/-! ## Characters of the torus at weighted homogeneous polynomials -/

theorem chiU_nsmul (γ : TBasis →₀ ℤ) (n : ℕ) (τ : TBasis → ℂˣ) :
    (AidealAux.chiU (n • γ) τ : ℂ) = (AidealAux.chiU γ τ : ℂ) ^ n := by
  induction n with
  | zero => simp [AidealAux.chiU_zero]
  | succ n ih => rw [succ_nsmul, AidealAux.chiU_add, Units.val_mul, ih, pow_succ]

theorem chiU_sum {σ : Type*} (d : σ →₀ ℕ) (w : σ → TBasis →₀ ℤ) (τ : TBasis → ℂˣ) :
    (AidealAux.chiU (Finsupp.weight w d) τ : ℂ) =
      d.prod fun i c => (AidealAux.chiU (w i) τ : ℂ) ^ c := by
  classical
  rw [Finsupp.weight_apply]
  unfold Finsupp.sum Finsupp.prod
  suffices h : ∀ s : Finset σ, (AidealAux.chiU (∑ i ∈ s, d i • w i) τ : ℂ) =
      ∏ i ∈ s, (AidealAux.chiU (w i) τ : ℂ) ^ d i from h d.support
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AidealAux.chiU_zero]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AidealAux.chiU_add, Units.val_mul, ih,
      chiU_nsmul]

/-- The value at `τ · z` of a polynomial `f` of degree `m` is `χ_m(τ) f(z)`. -/
theorem eval_torusAct_of_hom {σ : Type*} (w : σ → TBasis →₀ ℤ) (τ : TBasis → ℂˣ) (z : σ → ℂ)
    {f : MvPolynomial σ ℂ} {m : TBasis →₀ ℤ} (hf : IsWeightedHomogeneous w f m) :
    eval (AidealAux.torusAct w τ z) f = (AidealAux.chiU m τ : ℂ) * eval z f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval_monomial, eval_monomial]
  have hw : Finsupp.weight w d = m := hf (mem_support_iff.mp hd)
  simp only [AidealAux.torusAct, mul_pow, Finsupp.prod_mul]
  rw [← hw, chiU_sum]
  ring

variable {μ ν lam : YoungDiagram}

theorem psiDen_isWeightedHomogeneous :
    IsWeightedHomogeneous (lWt μ ν lam) (psiDen μ ν lam) 0 :=
  GrMat.det (grMat_gOf μ ν lam)

variable (hN : NestedChart) (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
include hN h h0

/-- For `k` at least the total degree of `det G`, the polynomial
`det g · ((det g)^k · det G(Ψ) - (det g)^{k+1})` (with `(det g)^k · det G(Ψ)` the polynomial
`homFrac psiNum psiDen k psiInvDen`) lies in the ideal of `𝔏_T × gl_S`. This is the identity
`det G ∘ Ψ = det g` on `𝔏°_T × GL_S`, multiplied by the denominators. -/
theorem hdet_mem (k : ℕ) (hk : (psiInvDen μ ν lam).totalDegree ≤ k) :
    psiDen μ ν lam * (homFrac (psiNum μ ν lam) (psiDen μ ν lam) k (psiInvDen μ ν lam) -
      psiDen μ ν lam ^ (k + 1)) ∈ (unionIdeal μ ν lam).map (rename Sum.inl) := by
  apply mem_I_of
  intro x hx
  rw [map_mul, eval_psiDen]
  by_cases hd : (gOf μ ν lam x).det = 0
  · rw [hd, zero_mul]
  · have hxU : x ∈ unionGL μ ν lam := ⟨hx, hd⟩
    have hG : gM μ ν lam (psiMap μ ν lam x) = gOf μ ν lam x := by
      rw [← gOf_psiInv, psiInv_psi hN h h0 hxU]
    rw [map_sub, map_pow, eval_homFrac_psi x hd _ _ hk, eval_psiInvDen, sub_add_aPt, hG,
      eval_psiDen]
    ring

/-- `Ψ` maps `𝔏_T × GL_S` into `Π ∩ D_G`, and `Ψ' ∘ Ψ = id` there. -/
theorem psi_closure {x : LVar μ ν lam → ℂ} (hx : x ∈ unionClosGL μ ν lam) :
    psiMap μ ν lam x ∈ piClosDG μ ν lam ∧ psiInv μ ν lam (psiMap μ ν lam x) = x := by
  obtain ⟨hxI, hd⟩ := hx
  have hz : ∀ G ∈ (unionIdeal μ ν lam).map (rename Sum.inl), eval x G = 0 :=
    fun G hG => eval_of_mem_I μ ν lam hG x hxI
  -- `det G(Ψ x) = det g`
  have hdetG : (gM μ ν lam (psiMap μ ν lam x)).det = (gOf μ ν lam x).det := by
    have e := hz _ (hdet_mem hN h h0 _ le_rfl)
    rw [map_mul, map_sub, map_pow, eval_psiDen, eval_homFrac_psi x hd _ _ le_rfl,
      eval_psiInvDen, sub_add_aPt] at e
    have e2 : (gOf μ ν lam x).det ^ ((psiInvDen μ ν lam).totalDegree + 1) *
        ((gM μ ν lam (psiMap μ ν lam x)).det - (gOf μ ν lam x).det) = 0 := by
      rw [← e]
      ring
    have hp : (gOf μ ν lam x).det ^ ((psiInvDen μ ν lam).totalDegree + 1) ≠ 0 := pow_ne_zero _ hd
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hp)
  have hdG : (gM μ ν lam (psiMap μ ν lam x)).det ≠ 0 := by rw [hdetG]; exact hd
  refine ⟨⟨fun f hf => ?_, hdG⟩, ?_⟩
  · have hg : Window.transl (aPt μ ν lam) f ∈ (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)) :=
      Ideal.mem_map_of_mem _ hf
    have e := hz _ (hfwd hN h h0 _ hg)
    rw [map_mul, eval_psiDen, eval_homFrac_psi x hd _ _ le_rfl, eval_transl, sub_add_aPt] at e
    have hp : (gOf μ ν lam x).det * (gOf μ ν lam x).det ^
        (Window.transl (aPt μ ν lam) f).totalDegree ≠ 0 := mul_ne_zero hd (pow_ne_zero _ hd)
    rw [← mul_assoc] at e
    exact (mul_eq_zero.1 e).resolve_left hp
  · funext v
    set k := max (psiInvNum μ ν lam v).totalDegree (psiInvDen μ ν lam).totalDegree
    have e := hz _ (hcomp_mem hN h h0 v k (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_sub, map_mul, eval_X, eval_psiDen, eval_homFrac_psi x hd _ _ (le_max_left _ _),
      eval_homFrac_psi x hd _ _ (le_max_right _ _), eval_psiInvNum, eval_psiInvDen, sub_add_aPt,
      psiInvNumR_eq μ ν lam _ hdG] at e
    have e2 : ((gOf μ ν lam x).det * (gOf μ ν lam x).det ^ k *
        (gM μ ν lam (psiMap μ ν lam x)).det) *
        (psiInv μ ν lam (psiMap μ ν lam x) v - x v) = 0 := by
      rw [← e]
      ring
    have hp : (gOf μ ν lam x).det * (gOf μ ν lam x).det ^ k *
        (gM μ ν lam (psiMap μ ν lam x)).det ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hd)) hdG
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hp)

/-- `Ψ'` maps `Π ∩ D_G` into `𝔏_T × GL_S`, and `Ψ ∘ Ψ' = id` there. -/
theorem psiInv_closure {y : AVar μ ν lam → ℂ} (hy : y ∈ piClosDG μ ν lam) :
    psiInv μ ν lam y ∈ unionClosGL μ ν lam ∧ psiMap μ ν lam (psiInv μ ν lam y) = y := by
  obtain ⟨hyI, hd⟩ := hy
  have hz : ∀ H ∈ (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)),
      eval (fun w => y w - aPt μ ν lam w) H = 0 :=
    fun H hH => eval_of_mem_piI μ ν lam hH y hyI
  have hd' : (gM μ ν lam (fun w => (y w - aPt μ ν lam w) + aPt μ ν lam w)).det ≠ 0 := by
    rw [sub_add_aPt]
    exact hd
  have hg : (gOf μ ν lam (psiInv μ ν lam y)).det ≠ 0 := by rw [gOf_psiInv]; exact hd
  refine ⟨⟨fun f hf => ?_, hg⟩, ?_⟩
  · have hf' : rename (Sum.inl : TVar μ ν lam → LVar μ ν lam) f ∈
        (unionIdeal μ ν lam).map (rename Sum.inl) := Ideal.mem_map_of_mem _ hf
    have e := hz _ (hbwd hN h h0 _ hf')
    rw [eval_homFrac_psiInv _ hd' _ _ le_rfl, sub_add_aPt, eval_rename] at e
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hd)
  · funext w
    set k := max (psiNum μ ν lam w).totalDegree (psiDen μ ν lam).totalDegree
    have e := hz _ (hcomp'_mem hN h h0 w k (le_max_left _ _) (le_max_right _ _))
    rw [map_sub, map_mul, eval_X, eval_homFrac_psiInv _ hd' _ _ (le_max_left _ _),
      eval_homFrac_psiInv _ hd' _ _ (le_max_right _ _), sub_add_aPt, eval_psiNum, eval_psiDen,
      psiNumR_eq μ ν lam _ hg, gOf_psiInv] at e
    have e2 : ((gM μ ν lam y).det ^ k * (gM μ ν lam y).det) *
        (psiMap μ ν lam (psiInv μ ν lam y) w - y w) = 0 := by
      rw [← e]
      ring
    have hp : (gM μ ν lam y).det ^ k * (gM μ ν lam y).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hd) hd
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hp)

omit hN h h0 in
/-- On the points with `det g ≠ 0`, `Ψ` is equivariant for `𝕋`: `Ψ(τ · x) = τ · Ψ(x)`, for the
degrees `lWt` on the source and `aWt` on the target. -/
theorem psiMap_torusAct (τ : TBasis → ℂˣ) (x : LVar μ ν lam → ℂ)
    (hx : (gOf μ ν lam x).det ≠ 0) :
    psiMap μ ν lam (AidealAux.torusAct (lWt μ ν lam) τ x) =
      AidealAux.torusAct (aWt μ ν lam) τ (psiMap μ ν lam x) := by
  set x' := AidealAux.torusAct (lWt μ ν lam) τ x
  have hD : (gOf μ ν lam x').det = (gOf μ ν lam x).det := by
    rw [← eval_psiDen, ← eval_psiDen, eval_torusAct_of_hom _ τ x psiDen_isWeightedHomogeneous,
      AidealAux.chiU_zero, Units.val_one, one_mul]
  have hx' : (gOf μ ν lam x').det ≠ 0 := by rw [hD]; exact hx
  funext w
  have e : (gOf μ ν lam x').det * (psiMap μ ν lam x' w - aPt μ ν lam w) =
      (AidealAux.chiU (aWt μ ν lam w) τ : ℂ) *
        ((gOf μ ν lam x).det * (psiMap μ ν lam x w - aPt μ ν lam w)) := by
    rw [← psiNumR_eq μ ν lam x' hx', ← psiNumR_eq μ ν lam x hx, ← eval_psiNum, ← eval_psiNum,
      eval_torusAct_of_hom _ τ x (psiNum_isWeightedHomogeneous μ ν lam w)]
  have hp : (AidealAux.chiU (aWt μ ν lam w) τ : ℂ) * aPt μ ν lam w = aPt μ ν lam w := by
    by_cases hw : aPt μ ν lam w = 0
    · rw [hw, mul_zero]
    · rw [aWt_eq_zero_of_aPt_ne_zero μ ν lam w hw, AidealAux.chiU_zero, Units.val_one, one_mul]
  rw [hD] at e
  have e2 : psiMap μ ν lam x' w - aPt μ ν lam w =
      (AidealAux.chiU (aWt μ ν lam w) τ : ℂ) * (psiMap μ ν lam x w - aPt μ ν lam w) := by
    apply mul_left_cancel₀ hx
    rw [e]
    ring
  show psiMap μ ν lam x' w = (AidealAux.chiU (aWt μ ν lam w) τ : ℂ) * psiMap μ ν lam x w
  rw [mul_sub, hp] at e2
  linear_combination e2

end ChartNum

open ChartNum

/- Proof (source). Note, Proposition 2.4 (lines 306–334). In TeX:

$\Psi(0, 1) = p$: at $(z_1, z_2, z_3, g) = (0, 0, 0, 1)$, $\pi_S(0) = 0$ and $X_\lambda(0)$ has the
blocks $X_T$ and $\widetilde P_T$. $\Psi'(p) = (0, 1)$: at $p$ the matrices $\mathbf X$, $\mathbf Y$
are $X_\lambda(0)$, $Y_\lambda(0)$ in the order $S$, $B_\mu$, so $w_b = e_b$ and $\Omega(p) = 1$.
The coordinates of $\Psi$ and $\Psi'$ are polynomials divided by $\det g$ and $\det G = \det\Omega$
($g^{-1} = \operatorname{adj} g/\det g$, $\Omega^{-1} = \operatorname{adj}\Omega/\det\Omega$).

A polynomial that vanishes on $\mathfrak L^\circ_T \times \mathfrak{gl}_S$ vanishes on its closure
$\mathfrak L_T \times \mathfrak{gl}_S$. The identities $G \circ \Psi = g$ and
$\Psi' \circ \Psi = \mathrm{id}$, multiplied by powers of $\det g$, and $g(\Psi)$ for $g$ in the
ideal of $\Pi$, hold on $\mathfrak L^\circ_T \times \mathrm{GL}_S$ by Proposition 2.3 (ii), (iv),
hence on $\mathfrak L_T \times \mathrm{GL}_S$. So $\Psi(\mathfrak L_T \times \mathrm{GL}_S)
\subset \Pi \cap D_G$ and $\Psi' \circ \Psi = \mathrm{id}$ there. In the same way, a polynomial that
vanishes on $\Pi^\circ_{\rm dis}$ vanishes on $\Pi$, and $\Psi'(\Pi \cap D_G) \subset
\mathfrak L_T \times \mathrm{GL}_S$, $\Psi \circ \Psi' = \mathrm{id}$ there. The last coordinates
of $\Psi'(y)$ are those of $G(y)$, so $\Psi'(y) \in \mathrm{GL}_S$ for $y \in D_G$.

Equivariance: the numerators of $\Psi - p$ are homogeneous of the degrees of the coordinates of
$\mathbb A$ and $\det g$ has degree $0$ (note lines 328–333), so
$\Psi(\tau x) - p = \chi(\tau)(\Psi(x) - p)$ coordinatewise, and $p$ is $0$ in the coordinates of
nonzero degree. Then $0 \in \mathfrak L_T$ exactly when $p \in \Pi$, by the inclusions at $(0, 1)$
and at $p$.

The note states the isomorphism of varieties and uses it to compare local rings. The Lean
statement has no coordinate rings or localizations: "isomorphism of varieties" is written as the
regularity of the coordinates of $\Psi$, $\Psi'$ on $D_g$, $D_G$ and the two inclusions of zero
sets with the two composites equal to the identity. The closure argument is the membership of the
polynomial identities in the vanishing ideals (`WGAChartTC.lean`). -/
/-- **Proposition 2.4 from Proposition 2.3**: `NestedChart` implies `ChartIso`, that is `Ψ` and
`Ψ'` are mutually inverse maps between `𝔏_T × GL_S` and `Π ∩ D_G`, with `Ψ(0, 1) = p`, `Ψ`
equivariant for `𝕋`, and `0 ∈ 𝔏_T` exactly when `p ∈ Π`. -/
theorem chartIso_of_nested (hN : NestedChart) : ChartIso := by
  intro μ ν lam h h0
  have h1 : (gOf μ ν lam (0 : LVar μ ν lam → ℂ)).det ≠ 0 := by
    rw [gOf_zero, Matrix.det_one]; exact one_ne_zero
  have hp1 : (gM μ ν lam (aPt μ ν lam)).det ≠ 0 := by
    rw [gM_aPt μ ν lam h h0, Matrix.det_one]; exact one_ne_zero
  refine ⟨psiMap_zero μ ν lam h, psiInv_aPt μ ν lam h h0, fun w => ?_, fun v => ?_,
    fun x hx => psi_closure hN h h0 hx, fun y hy => psiInv_closure hN h h0 hy,
    fun τ x hx => psiMap_torusAct τ x hx, ?_⟩
  · refine ⟨psiNum μ ν lam w + C (aPt μ ν lam w) * psiDen μ ν lam, 1, fun x hx => ?_⟩
    rw [map_add, map_mul, eval_C, eval_psiNum, eval_psiDen, psiNumR_eq μ ν lam x hx, pow_one]
    field_simp
    ring
  · refine ⟨psiInvNumR μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) v, 1,
      fun y hy => ?_⟩
    rw [map_psiInvNumR, eval_comp_X, psiInvNumR_eq μ ν lam y hy, pow_one]
    field_simp
  · constructor
    · intro hU
      have h0U : (0 : LVar μ ν lam → ℂ) ∈ unionClosGL μ ν lam := by
        refine ⟨fun f hf => ?_, h1⟩
        rw [show (fun v => (0 : LVar μ ν lam → ℂ) (.inl v)) = 0 from rfl]
        have := hU f hf
        rwa [constantCoeff_eq_eval] at this
      have := (psi_closure hN h h0 h0U).1.1
      rwa [psiMap_zero μ ν lam h] at this
    · intro hp f hf
      have hpU : aPt μ ν lam ∈ piClosDG μ ν lam := ⟨hp, hp1⟩
      have := (psiInv_closure hN h h0 hpU).1.1 f hf
      rw [psiInv_aPt μ ν lam h h0, show (fun v => (0 : LVar μ ν lam → ℂ) (.inl v)) = 0 from rfl,
        ← constantCoeff_eq_eval] at this
      exact this

end

end WGA

end UnionCorr
