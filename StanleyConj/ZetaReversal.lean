import StanleyConj.ZetaLink
import StanleyConj.GeoKWallsReverse
import StanleyConj.WindowTools

/-!
# `ClassPReversal`: the reversal-transposition fixes `[𝒫]`

The renaming `A_ij ↦ A_{j.rev, i.rev}`, `B_ji ↦ B_{i.rev, j.rev}`, `B_p ↦ B_p` of the coordinates
of `𝕍'` preserves the ideal of `𝒫` and transforms the weights `wP` by `rhoStar`.

Here `𝕍'` is the affine space with the coordinates `A_ij`, `B_ji` (`i, j < n`) and `B_p`
(`Coord n`), `𝒫 ⊂ 𝕍'` is the variety with the ideal `Pideal n`, which for `n ≥ 1` is the
vanishing ideal of `{det B = 0, B_p ≠ 0, B_p A = adj B}` (`KWReverse.Pideal_eq_vanishing`), `wP`
are the weights of its coordinates in `Wt n`, `i.rev = n - 1 - i`, and `rhoStar` is the
reversal-transposition `row_a ↦ col_{a.rev}`, `col_b ↦ row_{b.rev}`, `β ↦ β` of `Wt n`
(`ZetaLink.lean`).

This renaming is the action of an element of the group `𝒢_n = ((GL_n × GL_n × ℂ^×)/ℂ^×) ⋊ ℤ_2` of
`positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026, ours and
unpublished) §54.1, item 1. The weights `wP` are those of the diagonal torus of
`GL_n × GL_n × ℂ^×`, whose image is a maximal torus of `𝒢_n` (`UnionCorr.Zeta.Group.actP_diagonal`).
On points the renaming is the element `(J, J, 1)` of `GL_n × GL_n × ℂ^×` followed by the
transposition `(A, B) ↦ (Aᵀ, Bᵀ)`, where `J` is the reversal permutation matrix
(`UnionCorr.Zeta.Group.revE_eq_trP_actP`). On coordinate rings, `rename revE` is `trHomP` followed
by `actHomP J J 1` (`UnionCorr.Zeta.Group.rename_revE_eq`). Both are in `ZetaGroup.lean`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

noncomputable section

namespace Reversal

/-! ## Multidegrees under an automorphism of the grading group -/

section Regrade

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- Regrading by `ρ'` and then by `ρ` is regrading by `ρ ∘ ρ'`. -/
theorem linMap_comp_apply (ρ ρ' : (G →₀ ℤ) →+ (G →₀ ℤ)) (x : MvPolynomial G ℚ) :
    linMap ρ (linMap ρ' x) = linMap (ρ.comp ρ') x := by
  have h : (linMap ρ).comp (linMap ρ') = linMap (ρ.comp ρ') := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, linMap, aeval_X, AddMonoidHom.comp_apply]
    exact linMap_lin ρ _
  exact AlgHom.congr_fun h x

/-- Regrading by the identity of the grading group is the identity. -/
theorem linMap_id_apply (x : MvPolynomial G ℚ) :
    linMap (AddMonoidHom.id (G →₀ ℤ)) x = x := by
  have h : linMap (AddMonoidHom.id (G →₀ ℤ)) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [linMap, aeval_X, AddMonoidHom.id_apply, AlgHom.id_apply]
    exact JackPoly.lin_single_one b
  exact AlgHom.congr_fun h x

variable (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ.comp ρ = AddMonoidHom.id _)
include hρ

/-- For an involution `ρ` of the grading group, `ρ (ρ γ) = γ`. -/
theorem rho_rho (γ : G →₀ ℤ) : ρ (ρ γ) = γ := DFunLike.congr_fun hρ γ

theorem linMap_injective : Function.Injective (linMap ρ) := by
  intro x y h
  have := congrArg (linMap ρ) h
  rwa [linMap_comp_apply, linMap_comp_apply, hρ, linMap_id_apply, linMap_id_apply] at this

omit [Fintype σ] [DecidableEq σ] in
theorem gradedPiece_inv (w : σ → G →₀ ℤ) (γ : G →₀ ℤ) :
    gradedPiece (fun m => ρ (w m)) (ρ γ) = gradedPiece w γ := by
  ext f
  simp only [mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  rw [StairTC.weight_comp]
  constructor
  · intro h
    have := congrArg ρ h
    rwa [rho_rho ρ hρ, rho_rho ρ hρ] at this
  · intro h
    rw [h]

omit [Fintype σ] [DecidableEq σ] in
theorem hilb_inv (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) :
    hilb (fun m => ρ (w m)) I (ρ γ) = hilb w I γ :=
  StairTC.finrank_quot_comap_congr (gradedPiece_inv ρ hρ w γ) _

omit [DecidableEq σ] in
/-- For an involution `ρ` of the grading group, the `K`-polynomial of `I` for the weights `ρ ∘ w`
at `ρ γ` is the `K`-polynomial for `w` at `γ`. -/
theorem kPoly_inv (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) :
    kPoly (fun m => ρ (w m)) I (ρ γ) = kPoly w I γ := by
  unfold kPoly
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← map_sum, ← map_sub, hilb_inv ρ hρ]

omit [DecidableEq σ] in
theorem kMoment_inv (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (k : ℕ) :
    kMoment (fun m => ρ (w m)) I k = linMap ρ (kMoment w I k) := by
  let e : (G →₀ ℤ) ≃ (G →₀ ℤ) := ⟨ρ, ρ, rho_rho ρ hρ, rho_rho ρ hρ⟩
  unfold kMoment
  rw [← finsum_comp_equiv e]
  have hterm : ∀ γ : G →₀ ℤ, (kPoly (fun m => ρ (w m)) I (e γ) : ℚ) • lin (e γ) ^ k =
      linMap ρ ((kPoly w I γ : ℚ) • lin γ ^ k) := by
    intro γ
    show (kPoly (fun m => ρ (w m)) I (ρ γ) : ℚ) • lin (ρ γ) ^ k = _
    rw [kPoly_inv ρ hρ, map_smul, map_pow, linMap_lin]
  simp only [hterm]
  by_cases hfin : (Function.support fun γ : G →₀ ℤ => (kPoly w I γ : ℚ) • lin γ ^ k).Finite
  · exact ((linMap ρ).toLinearMap.toAddMonoidHom.map_finsum hfin).symm
  · rw [finsum_of_infinite_support hfin, map_zero]
    apply finsum_of_infinite_support
    intro hfin'
    apply hfin
    refine hfin'.subset fun γ hγ => ?_
    rw [Function.mem_support] at hγ ⊢
    intro h0
    apply hγ
    apply linMap_injective ρ hρ
    rw [h0, map_zero]

theorem mdeg_inv (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) :
    mdeg (fun m => ρ (w m)) I = linMap ρ (mdeg w I) := by
  classical
  by_cases h : ∃ k, kMoment w I k ≠ 0
  · obtain ⟨hc, hlt⟩ := Nat.find_spec h, fun k (hk : k < Nat.find h) => not_not.mp (Nat.find_min h hk)
    rw [mdeg_eq_of_moments w I (Nat.find h) hlt hc,
      mdeg_eq_of_moments (fun m => ρ (w m)) I (Nat.find h), map_smul, kMoment_inv ρ hρ]
    · intro k hk
      rw [kMoment_inv ρ hρ, hlt k hk, map_zero]
    · rw [kMoment_inv ρ hρ]
      intro h0
      apply hc
      apply linMap_injective ρ hρ
      rw [h0, map_zero]
  · have h' : ¬ ∃ k, kMoment (fun m => ρ (w m)) I k ≠ 0 := by
      rintro ⟨k, hk⟩
      apply hk
      rw [kMoment_inv ρ hρ]
      push_neg at h
      rw [h k, map_zero]
    rw [mdeg, dif_neg h', mdeg, dif_neg h, map_zero]

end Regrade

/-- Two ideals, in possibly different polynomial rings, with the same `K`-polynomial have the same
multidegree. -/
theorem mdeg_congr_kPoly {σ τ G : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (w' : τ → G →₀ ℤ)
    (I' : Ideal (MvPolynomial τ ℂ)) (h : kPoly w I = kPoly w' I') : mdeg w I = mdeg w' I' := by
  have hk : kMoment w I = kMoment w' I' := by
    funext k
    unfold kMoment
    rw [h]
  classical
  by_cases h0 : ∃ k, kMoment w I k ≠ 0
  · have h0' : ∃ k, kMoment w' I' k ≠ 0 := by rwa [hk] at h0
    rw [mdeg, dif_pos h0, mdeg, dif_pos h0']
    have hfind : Nat.find h0 = Nat.find h0' := by
      congr 1
      rw [hk]
    rw [hfind, hk]
  · have h0' : ¬ ∃ k, kMoment w' I' k ≠ 0 := by rwa [hk] at h0
    rw [mdeg, dif_neg h0, mdeg, dif_neg h0']

/-! ## The renaming of the coordinates -/

variable {n : ℕ}

/-- `A_ij ↦ A_{j.rev, i.rev}`, `B_ji ↦ B_{i.rev, j.rev}`, `B_p ↦ B_p`. -/
def revFun : Coord n → Coord n
  | .A i j => .A j.rev i.rev
  | .B j i => .B i.rev j.rev
  | .Bp => .Bp

theorem revFun_revFun (x : Coord n) : revFun (revFun x) = x := by
  cases x <;> simp [revFun]

/-- `revFun` as an equivalence. -/
def revE : Coord n ≃ Coord n := ⟨revFun, revFun, revFun_revFun, revFun_revFun⟩

/-- `ρ*(row_a) = col_{a.rev}`. -/
theorem rhoStar_row (a : Fin n) : rhoStar n (row a) = col a.rev := by
  simp [rhoStar, row]

/-- `ρ*(col_b) = row_{b.rev}`. -/
theorem rhoStar_col (b : Fin n) : rhoStar n (col b) = row b.rev := by
  simp [rhoStar, col]

/-- `ρ*(β) = β`. -/
theorem rhoStar_bet : rhoStar n (bet : Wt n) = bet := by
  simp [rhoStar, bet]

theorem rhoStar_tt (a b : Fin n) : rhoStar n (tt a b) = tt b.rev a.rev := by
  rw [tt, map_add, rhoStar_row, rhoStar_col, tt, add_comm]

theorem rhoStar_hookLp : rhoStar n (hookLp n) = hookLp n := by
  rw [hookLp, map_sub, map_zsmul, rhoStar_bet, map_sum]
  simp only [rhoStar_tt]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl

/-- The reversal-transposition `ρ*` is an involution of `Wt n`. -/
theorem rhoStar_rhoStar : (rhoStar n).comp (rhoStar n) = AddMonoidHom.id _ := by
  apply Finsupp.addHom_ext
  intro b k
  have h1 : (Finsupp.single b k : Wt n) = k • Finsupp.single b 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, map_zsmul]
  congr 1
  cases b with
  | row a =>
    show rhoStar n (rhoStar n (row a)) = row a
    rw [rhoStar_row, rhoStar_col, Fin.rev_rev]
  | col a =>
    show rhoStar n (rhoStar n (col a)) = col a
    rw [rhoStar_col, rhoStar_row, Fin.rev_rev]
  | beta =>
    show rhoStar n (rhoStar n bet) = bet
    rw [rhoStar_bet, rhoStar_bet]

/-- The weight of the renamed coordinate is `ρ*` of the weight: `wP (revE x) = ρ*(wP x)`. -/
theorem wP_revE (x : Coord n) : wP (revE x) = rhoStar n (wP x) := by
  cases x with
  | A i j =>
    show tt j.rev i.rev = rhoStar n (tt i j)
    rw [rhoStar_tt]
  | B j i =>
    show bet - tt j.rev i.rev = rhoStar n (bet - tt i j)
    rw [map_sub, rhoStar_bet, rhoStar_tt]
  | Bp =>
    show -hookLp n = rhoStar n (-hookLp n)
    rw [map_neg, rhoStar_hookLp]

/-! ## The renaming preserves `𝒫` -/

theorem matBP_comp (y : Coord n → ℂ) :
    matBP (y ∘ revE) = ((matBP y).transpose).submatrix Fin.revPerm Fin.revPerm := by
  ext j i
  rfl

theorem matAP_comp (y : Coord n → ℂ) :
    matAP (y ∘ revE) = ((matAP y).transpose).submatrix Fin.revPerm Fin.revPerm := by
  ext j i
  rfl

theorem D0_comp {y : Coord n → ℂ} (hy : y ∈ KWReverse.D0 n) : y ∘ revE ∈ KWReverse.D0 n := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨?_, h2, ?_⟩
  · rw [matBP_comp, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, h1]
  · rw [matBP_comp, matAP_comp, Matrix.adjugate_submatrix_equiv_self, ← Matrix.adjugate_transpose,
      ← h3]
    rfl

/-- The renaming `revE` of the coordinates of `𝕍'` preserves the ideal of `𝒫`: the preimage of
`Pideal n` under `rename revE` is `Pideal n`. -/
theorem comap_Pideal : (Pideal n).comap (rename (revE (n := n))) = Pideal n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : (revE (n := 0) : Coord 0 → Coord 0) = id := by
      funext x
      cases x with
      | A i j => exact i.elim0
      | B j i => exact i.elim0
      | Bp => rfl
    ext f
    rw [Ideal.mem_comap, he, rename_id, AlgHom.id_apply]
  · rw [KWReverse.Pideal_eq_vanishing hn]
    ext f
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    have key : ∀ y : Coord n → ℂ, eval y (rename revE f) = eval (y ∘ revE) f := fun y =>
      eval_rename _ _ _
    constructor
    · intro h y hy
      have := h (y ∘ revE) (D0_comp hy)
      rw [aeval_eq_eval, key] at this
      have hyy : (y ∘ revE) ∘ revE = y := by
        funext x
        exact congrArg y (revFun_revFun x)
      rwa [hyy] at this
    · intro h y hy
      rw [aeval_eq_eval, key]
      exact h _ (D0_comp hy)

end Reversal

open Reversal

/- Proof. Not a step of the notes; the docstring of `ClassPReversal` (`ZetaLink.lean`) names the
map. In TeX:

Let $\sigma$ be the permutation $A_{ij}\mapsto A_{\bar\jmath\,\bar\imath}$,
$B_{ji}\mapsto B_{\bar\imath\,\bar\jmath}$, $B_p\mapsto B_p$ of the coordinates of $\mathbb V'$,
with $\bar\imath=n-1-i$; on points it is $(A,B,B_p)\mapsto(JA^{\mathsf T}J,JB^{\mathsf T}J,B_p)$.
Since $\det(JB^{\mathsf T}J)=\det B$ and $\operatorname{adj}(JB^{\mathsf T}J)=
J\operatorname{adj}(B)^{\mathsf T}J$, the map preserves
$D_0=\{\det B=0,\ B_p\ne0,\ B_pA=\operatorname{adj}B\}$, hence its vanishing ideal
$I(\mathcal P)$. The weights satisfy $w(\sigma x)=\rho^*(w(x))$:
$\rho^*(t_{ij})=t_{\bar\jmath\,\bar\imath}$, $\rho^*\beta=\beta$, $\rho^*h_p=h_p$. So
$\mathcal K(I(\mathcal P);\rho^*\circ w)=\mathcal K(I(\mathcal P);w\circ\sigma)
=\mathcal K(\sigma^* I(\mathcal P);w\circ\sigma)=\mathcal K(I(\mathcal P);w)$, while regrading by
the automorphism $\rho^*$ of $\Gamma$ transforms the $K$-polynomial, its moments and the
multidegree by $\rho^*$. Hence $\rho^*[\mathcal P]=[\mathcal P]$.

The Lean proof is this one. It uses that $\rho^*$ is an involution, and no positivity of the
grading, so that $n=0,1$ need no separate treatment in the regrading; $n=0$ is separate only in
$I(\mathcal P)=I(D_0)$ (`Pideal_eq_vanishing` needs $n\ge1$), where $\sigma$ is the identity. -/
/-- `ClassPReversal`: for every `n`, the reversal-transposition `ρ*` of `Wt n` fixes the
multidegree `[𝒫] = classP n` of `𝒫` in `𝕍'`. -/
theorem classPReversal : ClassPReversal := by
  intro n
  rw [classP, ← mdeg_inv (rhoStar n) rhoStar_rhoStar]
  have h1 : (fun m : Coord n => rhoStar n (wP m)) = fun m => wP (revE m) :=
    funext fun m => (wP_revE m).symm
  rw [h1]
  apply mdeg_congr_kPoly
  have h2 := Window.kPoly_comap_renameEquiv (revE (n := n)) (wP (n := n)) (Pideal n)
  rw [comap_Pideal] at h2
  exact h2

end

end Zeta

end UnionCorr
