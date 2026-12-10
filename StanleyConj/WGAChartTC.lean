import StanleyConj.WGAChartNum

/-!
# The tangent cones of `𝔏_T × GL_S` at `(0, 1)` and of `Π` at `p` (`ChartTC`)

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), Proposition 2.4 (lines 306–334), last sentence:
`gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π)`, homogeneously for `𝕋`. Here it is derived from Proposition 2.3
(`NestedChart`, a hypothesis of `chartTC_of_nested`) with the maps `Ψ`, `Ψ'` written with numerators
and denominators (`WGAChartNum.lean`) and the general statement `tcEquiv_of_fracMaps`
(`WGAChartGen.lean`).

The four polynomial identities used by `tcEquiv_of_fracMaps` are also used for Proposition 2.4
itself (`WGAChartIso.lean`):
* `hfwd`: for `g` in the ideal of `Π` (centred at `p`), `det g · (det g)^k g((Ψ - p))` lies in the
  ideal of `𝔏_T × gl_S`;
* `hbwd`: for `f` in the ideal of `𝔏_T × gl_S`, `(det G)^k f(Ψ')` lies in the ideal of `Π`;
* `hcomp`, `hcomp'`: `Ψ' ∘ Ψ = id` and `Ψ ∘ Ψ' = id`, with the numerators.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

namespace ChartNum

/-! ## Translations and the two ideals -/

/-- The value at `z` of the polynomial `f` translated by `p` is the value of `f` at `z + p`. -/
theorem eval_transl {σ : Type*} (p z : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval z (Window.transl p f) = eval (fun v => z v + p v) f := by
  rw [Window.transl, eval_aeval_eq]
  have e : (fun v => eval z (X v + C (p v))) = fun v => z v + p v := funext fun v => by simp
  rw [e]

/-- Translating a polynomial by `p` and then by `-p` gives back the polynomial. -/
theorem transl_neg_transl {σ : Type*} (p : σ → ℂ) (f : MvPolynomial σ ℂ) :
    Window.transl (-p) (Window.transl p f) = f := by
  have h := transl_transl_neg (-p) f
  rwa [neg_neg] at h

theorem mem_map_transl_iff {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ)
    (h : MvPolynomial σ ℂ) :
    h ∈ J.map (Window.transl p) ↔ Window.transl (-p) h ∈ J := by
  have hsurj : Function.Surjective
      (Window.transl p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) :=
    fun f => ⟨_, transl_transl_neg p f⟩
  rw [Ideal.mem_map_iff_of_surjective _ hsurj]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [transl_neg_transl]
  · intro hh
    exact ⟨_, hh, transl_transl_neg p h⟩

variable (μ ν lam : YoungDiagram)

/-- A polynomial lies in the ideal of `Π` centred at `p` exactly when it vanishes at the points
`y - p`, `y ∈ Π°_dis`. -/
theorem mem_piI_iff (h : MvPolynomial (AVar μ ν lam) ℂ) :
    h ∈ (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)) ↔
      ∀ y ∈ piDisSet μ ν lam, eval (fun w => y w - aPt μ ν lam w) h = 0 := by
  rw [mem_map_transl_iff, piIdeal, mem_vanishingIdeal_iff]
  refine forall₂_congr fun y _ => ?_
  have e : (fun v => y v + (-aPt μ ν lam) v) = fun w => y w - aPt μ ν lam w :=
    funext fun v => by rw [Pi.neg_apply, ← sub_eq_add_neg]
  rw [aeval_eq_eval, eval_transl, e]

/-- A polynomial that vanishes on `𝔏°_T × gl_S` lies in the ideal of `𝔏_T × gl_S`. -/
theorem mem_I_of (G : MvPolynomial (LVar μ ν lam) ℂ)
    (hG : ∀ x : LVar μ ν lam → ℂ, (fun v => x (.inl v)) ∈ unionSet μ ν lam → eval x G = 0) :
    G ∈ (unionIdeal μ ν lam).map (rename Sum.inl) :=
  mem_map_rename_inl_vanishing _ G fun z hz w => hG (Sum.elim z w) hz

/-- An element of the ideal of `𝔏_T × gl_S` vanishes at every point `(z, g)` with `z` in the zero
set of the ideal of `𝔏_T`. -/
theorem eval_of_mem_I {G : MvPolynomial (LVar μ ν lam) ℂ}
    (hG : G ∈ (unionIdeal μ ν lam).map (rename Sum.inl)) (x : LVar μ ν lam → ℂ)
    (hx : ∀ f ∈ unionIdeal μ ν lam, eval (fun v => x (.inl v)) f = 0) : eval x G = 0 := by
  have hle : (unionIdeal μ ν lam).map (rename (Sum.inl : TVar μ ν lam → LVar μ ν lam)) ≤
      RingHom.ker (eval x) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    erw [eval_rename]
    exact hx f hf
  exact hle hG

/-- An element of the ideal of `𝔏_T × gl_S` vanishes on `𝔏°_T × gl_S`. -/
theorem eval_of_mem_I_unionSet {G : MvPolynomial (LVar μ ν lam) ℂ}
    (hG : G ∈ (unionIdeal μ ν lam).map (rename Sum.inl)) (x : LVar μ ν lam → ℂ)
    (hx : (fun v => x (.inl v)) ∈ unionSet μ ν lam) : eval x G = 0 :=
  eval_of_mem_I μ ν lam hG x fun f hf => by
    unfold unionIdeal at hf
    exact mem_vanishingIdeal_iff.1 hf _ hx

/-- An element of the ideal of `Π` centred at `p` vanishes at `y - p` for every `y` in the zero set
of the ideal of `Π`. -/
theorem eval_of_mem_piI {h : MvPolynomial (AVar μ ν lam) ℂ}
    (hh : h ∈ (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam))) (y : AVar μ ν lam → ℂ)
    (hy : ∀ f ∈ piIdeal μ ν lam, eval y f = 0) :
    eval (fun w => y w - aPt μ ν lam w) h = 0 := by
  rw [mem_map_transl_iff] at hh
  have e : (fun v => y v + (-aPt μ ν lam) v) = fun w => y w - aPt μ ν lam w :=
    funext fun v => by rw [Pi.neg_apply, ← sub_eq_add_neg]
  have := hy _ hh
  rwa [eval_transl, e] at this

/-! ## Points of `𝔏°_T × GL_S` and of `Π°_dis` -/

variable {μ ν lam}

theorem unionGL_sub_nestDom {x : LVar μ ν lam → ℂ} (hx : x ∈ unionGL μ ν lam) :
    x ∈ nestDom μ ν lam := by
  obtain ⟨⟨h1, -, h3, -, h5⟩, hdet⟩ := hx
  exact ⟨⟨h1, h3, h5.le.trans inf_le_left⟩, hdet⟩

theorem piDisSet_sub_xcSet {y : AVar μ ν lam → ℂ} (hy : y ∈ piDisSet μ ν lam) :
    y ∈ xcSet μ ν lam := by
  obtain ⟨⟨hdet, hz1, hE, hA⟩, -⟩ := hy
  exact ⟨hdet, hz1, hE, hA.1⟩

variable (hN : NestedChart) (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
include hN h h0

/-- Under `NestedChart`, for `μ ⊆ λ` and `(0, 0) ∈ μ`, `Ψ` maps `𝔏°_T × GL_S` into `𝒳^c`. -/
theorem psi_mem_xc {x : LVar μ ν lam → ℂ} (hx : x ∈ unionGL μ ν lam) :
    psiMap μ ν lam x ∈ xcSet μ ν lam :=
  ((hN μ ν lam h h0).2.1 x (unionGL_sub_nestDom hx)).1

/-- Under `NestedChart`, for `μ ⊆ λ` and `(0, 0) ∈ μ`, `Ψ' ∘ Ψ` is the identity on
`𝔏°_T × GL_S`. -/
theorem psiInv_psi {x : LVar μ ν lam → ℂ} (hx : x ∈ unionGL μ ν lam) :
    psiInv μ ν lam (psiMap μ ν lam x) = x :=
  ((hN μ ν lam h h0).2.1 x (unionGL_sub_nestDom hx)).2

/-- Under `NestedChart`, for `μ ⊆ λ` and `(0, 0) ∈ μ`, `Ψ` maps `𝔏°_T × GL_S` into `Π°_dis`. -/
theorem psi_mem_piDis {x : LVar μ ν lam → ℂ} (hx : x ∈ unionGL μ ν lam) :
    psiMap μ ν lam x ∈ piDisSet μ ν lam := by
  rw [← (hN μ ν lam h h0).2.2.2.2]
  exact ⟨x, hx, rfl⟩

theorem exists_of_piDis {y : AVar μ ν lam → ℂ} (hy : y ∈ piDisSet μ ν lam) :
    ∃ x ∈ unionGL μ ν lam, psiMap μ ν lam x = y := by
  rw [← (hN μ ν lam h h0).2.2.2.2] at hy
  exact hy

/-! ## Evaluations of the composites -/

omit hN h h0 in
/-- Where `det g(x) ≠ 0`, the value at `x` of `homFrac psiNum psiDen k g` is
`(det g(x))^k · g(Ψ(x) - p)`, for `k` at least the total degree of `g`. -/
theorem eval_homFrac_psi (x : LVar μ ν lam → ℂ) (hx : (gOf μ ν lam x).det ≠ 0) (k : ℕ)
    (g : MvPolynomial (AVar μ ν lam) ℂ) (hk : g.totalDegree ≤ k) :
    eval x (homFrac (psiNum μ ν lam) (psiDen μ ν lam) k g) =
      (gOf μ ν lam x).det ^ k * eval (fun w => psiMap μ ν lam x w - aPt μ ν lam w) g := by
  rw [eval_homFrac _ _ k g hk x (by rwa [eval_psiDen]), eval_psiDen]
  have e : (fun v => eval x (psiNum μ ν lam v) / (gOf μ ν lam x).det) =
      fun w => psiMap μ ν lam x w - aPt μ ν lam w := by
    funext w
    rw [eval_psiNum, psiNumR_eq μ ν lam x hx]
    field_simp
  rw [e]

omit hN h h0 in
/-- Where `det G(y + p) ≠ 0`, the value at `y` of `homFrac psiInvNum psiInvDen k f` is
`(det G(y + p))^k · f(Ψ'(y + p))`, for `k` at least the total degree of `f`. -/
theorem eval_homFrac_psiInv (y : AVar μ ν lam → ℂ)
    (hy : (gM μ ν lam (fun w => y w + aPt μ ν lam w)).det ≠ 0) (k : ℕ)
    (f : MvPolynomial (LVar μ ν lam) ℂ) (hk : f.totalDegree ≤ k) :
    eval y (homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) k f) =
      (gM μ ν lam (fun w => y w + aPt μ ν lam w)).det ^ k *
        eval (psiInv μ ν lam (fun w => y w + aPt μ ν lam w)) f := by
  rw [eval_homFrac _ _ k f hk y (by rwa [eval_psiInvDen]), eval_psiInvDen]
  have e : (fun v => eval y (psiInvNum μ ν lam v) /
      (gM μ ν lam (fun w => y w + aPt μ ν lam w)).det) =
      psiInv μ ν lam (fun w => y w + aPt μ ν lam w) := by
    funext v
    rw [eval_psiInvNum, psiInvNumR_eq μ ν lam _ hy]
    field_simp
  rw [e]

omit hN h h0 in
/-- `(y - p) + p = y`. -/
theorem sub_add_aPt (y : AVar μ ν lam → ℂ) :
    (fun w => (y w - aPt μ ν lam w) + aPt μ ν lam w) = y :=
  funext fun _ => sub_add_cancel _ _

/-! ## The four identities -/

/-- `Ψ` maps `𝔏°_T × GL_S` into `Π`, with the numerators. Under `NestedChart`, for `μ ⊆ λ` and
`(0, 0) ∈ μ`: for `h` in the ideal of `Π` centred at `p`, the polynomial
`det g · (det g)^{deg h} · h(Ψ - p)` (`psiDen · homFrac psiNum psiDen (deg h) h`) lies in the
ideal of `𝔏_T × gl_S`. -/
theorem hfwd (g : MvPolynomial (AVar μ ν lam) ℂ)
    (hg : g ∈ (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam))) :
    psiDen μ ν lam * homFrac (psiNum μ ν lam) (psiDen μ ν lam) g.totalDegree g ∈
      (unionIdeal μ ν lam).map (rename Sum.inl) := by
  apply mem_I_of
  intro x hx
  rw [map_mul, eval_psiDen]
  by_cases hd : (gOf μ ν lam x).det = 0
  · rw [hd, zero_mul]
  · have hxU : x ∈ unionGL μ ν lam := ⟨hx, hd⟩
    rw [eval_homFrac_psi x hd _ g le_rfl,
      (mem_piI_iff μ ν lam g).1 hg _ (psi_mem_piDis hN h h0 hxU), mul_zero, mul_zero]

/-- `Ψ'` maps `Π°_dis` into `𝔏°_T × GL_S`, with the numerators. Under `NestedChart`, for `μ ⊆ λ`
and `(0, 0) ∈ μ`: for `f` in the ideal of `𝔏_T × gl_S`, the polynomial `(det G)^{deg f} · f(Ψ')`
(`homFrac psiInvNum psiInvDen (deg f) f`, in the coordinates centred at `p`) lies in the ideal of
`Π` centred at `p`. -/
theorem hbwd (f : MvPolynomial (LVar μ ν lam) ℂ)
    (hf : f ∈ (unionIdeal μ ν lam).map (rename Sum.inl)) :
    homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) f.totalDegree f ∈
      (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)) := by
  rw [mem_piI_iff]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := exists_of_piDis hN h h0 hy
  have hdet : (gM μ ν lam (psiMap μ ν lam x)).det ≠ 0 := (psi_mem_xc hN h h0 hxU).1
  rw [eval_homFrac_psiInv _ (by rw [sub_add_aPt]; exact hdet) _ f le_rfl, sub_add_aPt,
    psiInv_psi hN h h0 hxU, eval_of_mem_I_unionSet μ ν lam hf x hxU.1, mul_zero]

/-- `Ψ' ∘ Ψ = id` on `𝔏°_T × GL_S`, with the numerators. Under `NestedChart`, for `μ ⊆ λ` and
`(0, 0) ∈ μ`, a coordinate `v` and `k` at least the total degrees of `psiInvNum v` and
`psiInvDen`: `det g · ((det g)^k · psiInvNum_v(Ψ) - X_v · (det g)^k · det G(Ψ))` lies in the
ideal of `𝔏_T × gl_S`. -/
theorem hcomp_mem (v : LVar μ ν lam) (k : ℕ) (hk1 : (psiInvNum μ ν lam v).totalDegree ≤ k)
    (hk2 : (psiInvDen μ ν lam).totalDegree ≤ k) :
    psiDen μ ν lam * (homFrac (psiNum μ ν lam) (psiDen μ ν lam) k (psiInvNum μ ν lam v) -
      X v * homFrac (psiNum μ ν lam) (psiDen μ ν lam) k (psiInvDen μ ν lam)) ∈
      (unionIdeal μ ν lam).map (rename Sum.inl) := by
  apply mem_I_of
  intro x hx
  rw [map_mul, eval_psiDen]
  by_cases hd : (gOf μ ν lam x).det = 0
  · rw [hd, zero_mul]
  · have hxU : x ∈ unionGL μ ν lam := ⟨hx, hd⟩
    rw [map_sub, map_mul, eval_X, eval_homFrac_psi x hd _ _ hk1,
      eval_homFrac_psi x hd _ _ hk2, eval_psiInvNum, eval_psiInvDen, sub_add_aPt,
      psiInvNumR_eq μ ν lam _ (psi_mem_xc hN h h0 hxU).1, psiInv_psi hN h h0 hxU]
    ring

/-- Under `NestedChart`, for `μ ⊆ λ` and `(0, 0) ∈ μ`: `Ψ' ∘ Ψ = id` on the coordinate `v`, with
the numerators. There is `k` bounding the total
degrees of `psiInvNum v` and `psiInvDen`, and a polynomial `u` with `u(0) ≠ 0` (here `det g`),
such that `u · ((det g)^k · psiInvNum_v(Ψ) - X_v · (det g)^k · det G(Ψ))` lies in the ideal of
`𝔏_T × gl_S`. This is the hypothesis `hcomp` of `tcEquiv_of_fracMaps`. -/
theorem hcomp (v : LVar μ ν lam) :
    ∃ k : ℕ, (psiInvNum μ ν lam v).totalDegree ≤ k ∧ (psiInvDen μ ν lam).totalDegree ≤ k ∧
      ∃ u : MvPolynomial (LVar μ ν lam) ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac (psiNum μ ν lam) (psiDen μ ν lam) k (psiInvNum μ ν lam v) -
          X v * homFrac (psiNum μ ν lam) (psiDen μ ν lam) k (psiInvDen μ ν lam)) ∈
          (unionIdeal μ ν lam).map (rename Sum.inl) :=
  ⟨max (psiInvNum μ ν lam v).totalDegree (psiInvDen μ ν lam).totalDegree,
    le_max_left _ _, le_max_right _ _, psiDen μ ν lam,
    by rw [constantCoeff_psiDen]; exact one_ne_zero,
    hcomp_mem hN h h0 v _ (le_max_left _ _) (le_max_right _ _)⟩

/-- `Ψ ∘ Ψ' = id` on `Π°_dis`, with the numerators. Under `NestedChart`, for `μ ⊆ λ` and
`(0, 0) ∈ μ`, a coordinate `w` of `𝔸` and `k` at least the total degrees of `psiNum w` and
`psiDen`: `(det G)^k · psiNum_w(Ψ') - X_w · (det G)^k · det g(Ψ')` lies in the ideal of `Π`
centred at `p`. -/
theorem hcomp'_mem (w : AVar μ ν lam) (k : ℕ) (hk1 : (psiNum μ ν lam w).totalDegree ≤ k)
    (hk2 : (psiDen μ ν lam).totalDegree ≤ k) :
    homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) k (psiNum μ ν lam w) -
      X w * homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) k (psiDen μ ν lam) ∈
      (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)) := by
  rw [mem_piI_iff]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := exists_of_piDis hN h h0 hy
  have hdet : (gM μ ν lam (psiMap μ ν lam x)).det ≠ 0 := (psi_mem_xc hN h h0 hxU).1
  rw [map_sub, map_mul, eval_X,
    eval_homFrac_psiInv _ (by rw [sub_add_aPt]; exact hdet) _ _ hk1,
    eval_homFrac_psiInv _ (by rw [sub_add_aPt]; exact hdet) _ _ hk2, sub_add_aPt,
    psiInv_psi hN h h0 hxU, eval_psiNum, eval_psiDen, psiNumR_eq μ ν lam x hxU.2]
  ring

/-- Under `NestedChart`, for `μ ⊆ λ` and `(0, 0) ∈ μ`: `Ψ ∘ Ψ' = id` on the coordinate `w`, with
the numerators. There is `k` bounding the total
degrees of `psiNum w` and `psiDen`, and a polynomial `u` with `u(0) ≠ 0` (here `1`), such that
`u · ((det G)^k · psiNum_w(Ψ') - X_w · (det G)^k · det g(Ψ'))` lies in the ideal of `Π`
centred at `p`. This is the hypothesis `hcomp'` of `tcEquiv_of_fracMaps`. -/
theorem hcomp' (w : AVar μ ν lam) :
    ∃ k : ℕ, (psiNum μ ν lam w).totalDegree ≤ k ∧ (psiDen μ ν lam).totalDegree ≤ k ∧
      ∃ u : MvPolynomial (AVar μ ν lam) ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) k (psiNum μ ν lam w) -
          X w * homFrac (psiInvNum μ ν lam) (psiInvDen μ ν lam) k (psiDen μ ν lam)) ∈
          (piIdeal μ ν lam).map (Window.transl (aPt μ ν lam)) :=
  ⟨max (psiNum μ ν lam w).totalDegree (psiDen μ ν lam).totalDegree,
    le_max_left _ _, le_max_right _ _, 1, by simp,
    by rw [one_mul]; exact hcomp'_mem hN h h0 w _ (le_max_left _ _) (le_max_right _ _)⟩

end ChartNum

open ChartNum

/- Proof (source). Note, Proposition 2.4 (lines 306–334), last sentence. In TeX:

Let $I$ be the ideal of $\mathfrak L_T \times \mathfrak{gl}_S$ in the coordinates $(z, g - 1)$
and $I'$ the ideal of $\Pi$ in the coordinates of $\mathbb A$ centred at $p$. Write
$\Psi - p = N/D$ with $D = \det g$ and $\Psi' = N'/D'$ with $D' = \det\Omega = \det G$, where
$N$, $N'$ are polynomial (the inverses are replaced by adjugates). Then $D(0) = D'(0) = 1$,
$N(0) = 0$ because $\Psi(0, 1) = p$, and $N'(0) = 0$ because $\Psi'(p) = (0, 1)$ ($\Omega(p) = 1$).
By Proposition 2.3 (iv), $\Psi(\mathfrak L^\circ_T \times \mathrm{GL}_S) = \Pi^\circ_{\rm dis}$,
and by (ii) $\Psi' \circ \Psi = \mathrm{id}$ there. Hence, for $g \in I'$ of total degree $k$,
$D \cdot D^k g(N/D)$ vanishes on $\mathfrak L^\circ_T \times \mathfrak{gl}_S$ (where $D \ne 0$ it is
$D^{k+1} g(\Psi - p)$, and $\Psi \in \Pi^\circ_{\rm dis}$), so it lies in $I$. For $f \in I$,
$D'^k f(N'/D')$ vanishes at the points $y - p$, $y \in \Pi^\circ_{\rm dis}$, so it lies in $I'$.
The identities $\Psi' \circ \Psi = \mathrm{id}$, $\Psi \circ \Psi' = \mathrm{id}$, multiplied
by powers of $D$ and $D'$, lie in $I$ and $I'$. A pair of maps with these properties induces an
isomorphism of the quotients by the ideals of the lowest forms, which sends each coordinate to the
class of the linear part of its numerator (`tcEquiv_of_fracMaps`): the linear part of a map of
germs maps tangent cone to tangent cone, and the two linear parts are mutually inverse modulo the
tangent cone ideals. The linear part of $N'_v$ is homogeneous for $\mathbb T$ of the degree of
the coordinate $v$, because $N'_v$ is (the entries of $X_\lambda(z_3)$, $\pi(z_1)$, $g$, $\Omega$
in the places $(b, c)$ have the degrees $\varepsilon_d + d(c) - d(b)$, $d(c) - d(b)$,
$d(c) - d(b)$, $d(c) - d(b)$, note lines 328–333, and the shift by $p$ is $0$ in the coordinates of
nonzero degree).

The note passes through the isomorphism of varieties $\mathfrak L_T \times \mathrm{GL}_S \cong
\Pi \cap D_G$ and the induced isomorphism of local rings and graded rings. The Lean proof does not
localize coordinate rings and has no graded rings: it works with the maps with denominators and the
tangent cone ideals directly (`tcEquiv_of_fracMaps`), and uses Proposition 2.3 (ii) and (iv) only
at the points of $\mathfrak L^\circ_T \times \mathrm{GL}_S$ and $\Pi^\circ_{\rm dis}$. -/
/-- **`NestedChart` implies `ChartTC`**: from Proposition 2.3, for `μ ⊆ λ` and `(0, 0) ∈ μ`, there
is an isomorphism `gr_{(0,1)}(𝔏_T × GL_S) ≅ gr_p(Π)` of the quotients by the tangent cone ideals,
sending each coordinate to the class of a linear form of the same degree for `𝕋` and the total
degree. -/
theorem chartTC_of_nested (hN : NestedChart) : ChartTC := by
  intro μ ν lam h h0
  obtain ⟨e, he⟩ := tcEquiv_of_fracMaps ((unionIdeal μ ν lam).map (rename Sum.inl))
    ((piIdeal μ ν lam).map (Window.transl (aPt μ ν lam))) (psiNum μ ν lam) (psiDen μ ν lam)
    (psiInvNum μ ν lam) (psiInvDen μ ν lam) (constantCoeff_psiDen μ ν lam)
    (constantCoeff_psiInvDen μ ν lam h h0) (constantCoeff_psiNum μ ν lam h)
    (constantCoeff_psiInvNum μ ν lam h h0)
    (fun g hg => ⟨psiDen μ ν lam, by rw [constantCoeff_psiDen]; exact one_ne_zero,
      hfwd hN h h0 g hg⟩)
    (fun f hf => ⟨1, by simp, by rw [one_mul]; exact hbwd hN h h0 f hf⟩)
    (hcomp hN h h0) (hcomp' hN h h0)
  refine ⟨e, fun v => ⟨_, homogeneousComponent_isHomogeneous 1 _, he v⟩,
    fun v => ⟨_, ?_, he v⟩⟩
  exact homogeneousComponent_one_refine (aWt μ ν lam) (psiInvNum_isWeightedHomogeneous μ ν lam v)

end

end WGA

end UnionCorr
