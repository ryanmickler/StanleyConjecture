import StanleyConj.S6GeomGroup
import StanleyConj.GeoKWallsReverse
import StanleyConj.UnionKPolyAlg
import StanleyConj.GeoKPolyFinite

/-!
# The class of `Y_3` in the papers' weights from the class in the `GL_6` weights

This file proves `ClassFromGL6` of `S6GeomDefs.lean`: the class `mdeg wY (Yideal 3)` of `Y_3` in the
papers' weights `wY` is `classG` at `x̂_k ↦ θ(e_k)/3` (`classFromGL6'`).

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026),
§57, Prop. 57.1 (f), ours and unpublished.

* `kPoly_push_inj`, `mom_comp_inj`: the `K`-polynomial and its moments under an injective
  homomorphism of the lattices of weights.
* `aeval_scale`: a homogeneous polynomial under the scaling of a substitution.
* `mdegF_map`: `mdegF` under an algebra map that relates the moments.
* `linMap_theta_injective`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## Regrading by an injective homomorphism -/

section Regrade

variable {τ G G' : Type*} [Fintype τ]

/-- The `K`-polynomial for the weights `f ∘ w`, `f` injective, is the image of the `K`-polynomial
for `w`. -/
theorem kPoly_push_inj (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hf : Function.Injective f)
    (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ)) :
    kPoly (fun x => f (w x)) I = fun δ => ∑ᶠ (γ : G →₀ ℤ) (_ : f γ = δ), kPoly w I γ := by
  funext δ
  by_cases h : ∃ γ₀, f γ₀ = δ
  · obtain ⟨γ₀, rfl⟩ := h
    rw [KWReverse.kPoly_comp_inj f hf]
    show _ = ∑ᶠ (γ : G →₀ ℤ) (_ : f γ = f γ₀), kPoly w I γ
    rw [finsum_eq_single _ γ₀ fun γ hγ => by rw [finsum_eq_if, if_neg fun h' => hγ (hf h')],
      finsum_eq_if, if_pos rfl]
  · rw [KWReverse.kPoly_comp_not_range f w I δ fun ⟨γ, hγ⟩ => h ⟨γ, hγ⟩]
    show _ = ∑ᶠ (γ : G →₀ ℤ) (_ : f γ = δ), kPoly w I γ
    refine ((finsum_congr fun γ => ?_).trans finsum_zero).symm
    rw [finsum_eq_if, if_neg fun h' => h ⟨γ, h'⟩]

/-- For an injective homomorphism `f` and weights `w` such that `kPoly w I` has finite support,
the `k`-th moment of `kPoly (f ∘ w) I` is the image under `linMap f` of the `k`-th moment of
`kPoly w I`. -/
theorem mom_comp_inj (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hf : Function.Injective f)
    (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ))
    (hfin : (Function.support (kPoly w I)).Finite) (k : ℕ) :
    mom (kPoly (fun x => f (w x)) I) k = linMap f (mom (kPoly w I) k) := by
  rw [kPoly_push_inj f hf, mom_push f _ hfin]

/-- The support of the `K`-polynomial for `f ∘ w` is contained in the image of the support for
`w`. -/
theorem support_kPoly_comp_inj (f : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hf : Function.Injective f)
    (w : τ → G →₀ ℤ) (I : Ideal (MvPolynomial τ ℂ)) :
    Function.support (kPoly (fun x => f (w x)) I) ⊆ f '' Function.support (kPoly w I) := by
  intro δ hδ
  rw [Function.mem_support] at hδ
  by_cases h : ∃ γ₀, f γ₀ = δ
  · obtain ⟨γ₀, rfl⟩ := h
    rw [KWReverse.kPoly_comp_inj f hf] at hδ
    exact ⟨γ₀, hδ, rfl⟩
  · exact absurd (KWReverse.kPoly_comp_not_range f w I δ fun ⟨γ, hγ⟩ => h ⟨γ, hγ⟩) hδ

end Regrade

/-! ## Scaling and `mdegF` -/

/-- A homogeneous polynomial of degree `k` under the substitution `c · g` is `c^k` times its image
under the substitution `g`. -/
theorem aeval_scale {σ τ : Type*} (c : ℚ) (g : σ → MvPolynomial τ ℚ) (q : MvPolynomial σ ℚ)
    (k : ℕ) (hq : q.IsHomogeneous k) :
    aeval (fun b => C c * g b) q = c ^ k • aeval g q := by
  have hs : ∀ p : MvPolynomial σ ℚ, (∀ d ∈ p.support, Finsupp.weight (1 : σ → ℕ) d = k) →
      aeval (fun b => C c * g b) p = c ^ k • aeval g p := by
    intro p hp
    rw [p.as_sum]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hk := hp d hd
    rw [aeval_monomial, aeval_monomial]
    simp only [mul_pow, Finsupp.prod_mul]
    have h1 : (d.prod fun _ n => (C c : MvPolynomial τ ℚ) ^ n) = C (c ^ k) := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← C_pow]
      congr 2
      rw [← hk]
      simp [Finsupp.weight_apply, Finsupp.sum]
    rw [h1, smul_eq_C_mul]
    ring
  exact hs q fun d hd => hq (mem_support_iff.1 hd)

/-- Let `Φ` be an algebra map that sends the `k`-th moment of `f` to the `k`-th moment of `g` for
every `k`, and sends no nonzero moment of `f` to `0`. Then `mdegF g = Φ (mdegF f)`. -/
theorem mdegF_map {G G' : Type*} (f : (G →₀ ℤ) → ℤ) (g : (G' →₀ ℤ) → ℤ)
    (Φ : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G' ℚ) (h : ∀ k, mom g k = Φ (mom f k))
    (hinj : ∀ k, Φ (mom f k) = 0 → mom f k = 0) : mdegF g = Φ (mdegF f) := by
  by_cases hex : ∃ k, mom f k ≠ 0
  · have hlt : ∀ i < Nat.find hex, mom f i = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
    have hne := Nat.find_spec hex
    rw [StairTC.mdegF_eq_of_least f _ hlt hne,
      StairTC.mdegF_eq_of_least g (Nat.find hex) (fun i hi => by rw [h, hlt i hi, map_zero])
        (by rw [h]; exact fun h0 => hne (hinj _ h0)), h, map_smul]
  · push_neg at hex
    rw [StairTC.mdegF_eq_zero f hex, StairTC.mdegF_eq_zero g fun k => by rw [h, hex, map_zero],
      map_zero]

/-! ## The map `θ` on polynomials -/

/-- The scalar `1/9`. -/
def tN : MvPolynomial (Fin 6) ℚ := C (1 / 9 : ℚ)

theorem nine_tN : (9 : MvPolynomial (Fin 6) ℚ) * tN = 1 := by
  have : (9 : MvPolynomial (Fin 6) ℚ) = C (9 : ℚ) := (map_ofNat C 9).symm
  rw [this, tN, ← C_mul]
  norm_num

/-- A left inverse of `linMap theta`: `row_i ↦ a/3 + b/9 - x̂_i/3`, `col_j ↦ x̂_{3+j}/3 - b/9`,
`β ↦ (a + b)/3`, where `a = x̂_0 + x̂_1 + x̂_2`, `b = x̂_3 + x̂_4 + x̂_5`. -/
def thetaInv : MvPolynomial (GBasis 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
  aeval fun b => match b with
    | .row i => 3 * tN * (X 0 + X 1 + X 2) + tN * (X 3 + X 4 + X 5) - 3 * tN * X (Fin.castAdd 3 i)
    | .col j => 3 * tN * X (Fin.natAdd 3 j) - tN * (X 3 + X 4 + X 5)
    | .beta => 3 * tN * (X 0 + X 1 + X 2 + (X 3 + X 4 + X 5))

/-- The linear form of the basis element `row_i` of `Wt 3` is the variable `X (row i)`. -/
theorem lin_row (i : Fin 3) : (lin (Geo.row i) : MvPolynomial (GBasis 3) ℚ) = X (.row i) :=
  JackPoly.lin_single_one _

/-- The linear form of the basis element `col_j` of `Wt 3` is the variable `X (col j)`. -/
theorem lin_col (j : Fin 3) : (lin (Geo.col j) : MvPolynomial (GBasis 3) ℚ) = X (.col j) :=
  JackPoly.lin_single_one _

/-- The linear form of the basis element `β` of `Wt 3` is the variable `X β`. -/
theorem lin_bet : (lin (Geo.bet (n := 3)) : MvPolynomial (GBasis 3) ℚ) = X .beta :=
  JackPoly.lin_single_one _

theorem ca0 : (Fin.castAdd 3 (0 : Fin 3) : Fin (3 + 3)) = (0 : Fin 6) := rfl
theorem ca1 : (Fin.castAdd 3 (1 : Fin 3) : Fin (3 + 3)) = (1 : Fin 6) := rfl
theorem ca2 : (Fin.castAdd 3 (2 : Fin 3) : Fin (3 + 3)) = (2 : Fin 6) := rfl
theorem an0 : (Fin.addNat (0 : Fin 3) 3 : Fin (3 + 3)) = (3 : Fin 6) := rfl
theorem an1 : (Fin.addNat (1 : Fin 3) 3 : Fin (3 + 3)) = (4 : Fin 6) := rfl
theorem an2 : (Fin.addNat (2 : Fin 3) 3 : Fin (3 + 3)) = (5 : Fin 6) := rfl

theorem linHom_apply {G : Type*} (γ : G →₀ ℤ) : Moments.linHom γ = lin γ := rfl

set_option maxHeartbeats 2000000 in
theorem thetaInv_linMap (p : MvPolynomial (Fin 6) ℚ) : thetaInv (linMap theta p) = p := by
  have h : thetaInv.comp (linMap theta) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    have h9 := nine_tN
    rw [AlgHom.comp_apply, linMap, aeval_X, ← linHom_apply]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, th0]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 0 : MvPolynomial (Fin 6) ℚ) * h9
    · simp only [Fin.mk_one, Fin.isValue, th1]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 1 : MvPolynomial (Fin 6) ℚ) * h9
    · simp only [Fin.reduceFinMk, Fin.isValue, th2]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 2 : MvPolynomial (Fin 6) ℚ) * h9
    · simp only [Fin.reduceFinMk, Fin.isValue, th3]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 3 : MvPolynomial (Fin 6) ℚ) * h9
    · simp only [Fin.reduceFinMk, Fin.isValue, th4]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 4 : MvPolynomial (Fin 6) ℚ) * h9
    · simp only [Fin.reduceFinMk, Fin.isValue, th5]
      simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, map_zsmul]
      simp only [linHom_apply, lin_row, lin_col, lin_bet]
      simp [thetaInv, ca0, ca1, ca2, an0, an1, an2]
      linear_combination (X 5 : MvPolynomial (Fin 6) ℚ) * h9
  exact AlgHom.congr_fun h p

/-- The algebra map `ℚ[x̂_0, …, x̂_5] → ℚ[row, col, β]` induced by `θ` (`linMap theta`) is
injective. -/
theorem linMap_theta_injective : Function.Injective (linMap theta) :=
  Function.LeftInverse.injective thetaInv_linMap

/-! ## The two gradings -/

/-- Multiplication by `3` on the lattice `Wt 3`. -/
def f3 : Wt 3 →+ Wt 3 := (3 : ℤ) • AddMonoidHom.id (Wt 3)

theorem f3_apply (γ : Wt 3) : f3 γ = (3 : ℤ) • γ := rfl

theorem f3_injective : Function.Injective f3 := by
  intro a b h
  ext x
  have h1 := DFunLike.congr_fun h x
  simp only [f3_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  omega

theorem theta_plWt_eq : (fun m => theta (plWt m)) = fun m => f3 (wY m) :=
  funext fun m => torusIdentification.1 m

theorem kPoly_wY_finite : (Function.support (kPoly wY (Yideal 3))).Finite :=
  kPoly_support_finite wY (StairTC.wY_positive 3 le_rfl) (Yideal 3) (StairTC.Yideal_homogeneous 3)

theorem kPoly_plWt_finite : (Function.support (kPoly plWt (Yideal 3))).Finite := by
  have h1 : (Function.support (kPoly (fun m => theta (plWt m)) (Yideal 3))).Finite := by
    rw [theta_plWt_eq]
    exact (kPoly_wY_finite.image f3).subset (support_kPoly_comp_inj f3 f3_injective wY (Yideal 3))
  refine (h1.preimage (torusIdentification.2.injOn (s := _))).subset fun γ hγ => ?_
  rw [Set.mem_preimage, Function.mem_support,
    KWReverse.kPoly_comp_inj theta torusIdentification.2]
  exact hγ

theorem linMap_f3 (q : MvPolynomial (GBasis 3) ℚ) (k : ℕ) (hq : q.IsHomogeneous k) :
    linMap f3 q = (3 : ℚ) ^ k • q := by
  have h := aeval_scale 3 (X : GBasis 3 → MvPolynomial (GBasis 3) ℚ) q k hq
  rw [aeval_X_left, AlgHom.id_apply] at h
  rw [← h, linMap]
  congr 2
  funext b
  rw [f3_apply, Finsupp.smul_single, smul_eq_mul, mul_one, lin, Finsupp.sum_single_index (by simp)]
  simp

/-- The moments: `3^k · mom_k(wY) = θ(mom_k(plWt))`. -/
theorem mom_wY_plWt (k : ℕ) :
    (3 : ℚ) ^ k • mom (kPoly wY (Yideal 3)) k = linMap theta (mom (kPoly plWt (Yideal 3)) k) := by
  rw [← mom_comp_inj theta torusIdentification.2 plWt (Yideal 3) kPoly_plWt_finite, theta_plWt_eq,
    mom_comp_inj f3 f3_injective wY (Yideal 3) kPoly_wY_finite,
    linMap_f3 _ k (mom_isHomogeneous _ k)]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Prop. 57.1 (f),
ll. 7379--7381 of the version of 9 December 2026:

So 𝕋 acts on V′_3 ⊕ ℂ through T̂, the class [Y_3] in the weights of 𝕋 is the class in the
weights x̂_k at these values, and it is invariant under the geometric Weyl group
(Proposition 14.2).

The Lean proof, in TeX. Let $\theta(e_k) = 3\hat x_k$ in the lattice of $\mathbb{T}$, so that
$\theta(w_{J(m)}) = 3\, w_Y(m)$ and $\theta$ is injective (`torusIdentification`). For an injective
homomorphism $f$ of lattices the $K$-polynomial for the weights $f \circ w$ is the image of the
$K$-polynomial for $w$, so its $k$-th moment is the image of the $k$-th moment under the
substitution of $f$. For $f = \theta$ and for $f = 3$ this gives
$3^k M_k(w_Y) = \theta(M_k(w))$ for every $k$, since $M_k$ is homogeneous of degree $k$. The
substitution of $\theta$ is injective (a left inverse is written down), so the least $c$ with
$M_c \ne 0$ is the same for the two gradings, and
$[Y_3]_{w_Y} = \frac{(-1)^c}{c!} M_c(w_Y) = \frac{(-1)^c}{c!} 3^{-c}\, \theta(M_c(w))$, which is the
class in the weights $w_J$ at $\hat x_k \mapsto \theta(e_k)/3$. The proof does not use $c = 10$. -/
/-- The class `[Y_3]_{wY}` of `Y_3` in the papers' weights `wY` is `classG`, the class in the
weights `w_J` of the torus of `GL_6`, at the substitution `x̂_k ↦ θ(e_k)/3`
(`positivity_notes.md` §57, Prop. 57.1 (f)). -/
theorem classFromGL6' : mdeg wY (Yideal 3) =
    aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (theta (Finsupp.single k 1))) classG := by
  have hΨ : ∀ k, aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (theta (Finsupp.single k 1)))
      (mom (kPoly plWt (Yideal 3)) k) =
      (1 / 3 : ℚ) ^ k • linMap theta (mom (kPoly plWt (Yideal 3)) k) := fun k =>
    aeval_scale (1 / 3) _ _ k (mom_isHomogeneous _ k)
  rw [classG, mdeg_eq_mdegF, mdeg_eq_mdegF]
  refine mdegF_map (kPoly plWt (Yideal 3)) (kPoly wY (Yideal 3)) _ (fun k => ?_) (fun k h0 => ?_)
  · rw [hΨ, ← mom_wY_plWt, smul_smul, ← mul_pow]
    norm_num
  · rw [hΨ] at h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · exact linMap_theta_injective (by rw [h1, map_zero])

/-- The form with `θ` and a power of `3`: there is `c` such that `3^c [Y_3]_{wY}` is `classG` at
`x̂_k ↦ θ(e_k)`. The statement with `3^{10}` is this one together with `c = 10`, the codimension
of `Y_3`, which is not proved in the library. -/
theorem classFromGL6_pow : ∃ c : ℕ, ((3 : ℚ) ^ c) • mdeg wY (Yideal 3) =
    aeval (fun k : Fin 6 => Geo.lin (theta (Finsupp.single k 1))) classG := by
  rw [classG, mdeg_eq_mdegF, mdeg_eq_mdegF]
  have hY : ∀ k, mom (kPoly wY (Yideal 3)) k = 0 ↔ mom (kPoly plWt (Yideal 3)) k = 0 := by
    intro k
    constructor
    · intro h
      apply linMap_theta_injective
      rw [← mom_wY_plWt, h, smul_zero, map_zero]
    · intro h
      have h1 := mom_wY_plWt k
      rw [h, map_zero] at h1
      exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by norm_num))
  by_cases hex : ∃ k, mom (kPoly plWt (Yideal 3)) k ≠ 0
  · refine ⟨Nat.find hex, ?_⟩
    have hlt : ∀ i < Nat.find hex, mom (kPoly plWt (Yideal 3)) i = 0 := fun i hi =>
      not_not.mp (Nat.find_min hex hi)
    have hne := Nat.find_spec hex
    rw [StairTC.mdegF_eq_of_least _ _ hlt hne,
      StairTC.mdegF_eq_of_least (kPoly wY (Yideal 3)) (Nat.find hex)
        (fun i hi => (hY i).2 (hlt i hi)) (fun h0 => hne ((hY _).1 h0)), map_smul, smul_comm,
      mom_wY_plWt]
    rfl
  · push_neg at hex
    refine ⟨0, ?_⟩
    rw [StairTC.mdegF_eq_zero _ hex, StairTC.mdegF_eq_zero _ fun k => (hY k).2 (hex k), smul_zero,
      map_zero]

/-- **`ClassFromGL6`** holds: `[Y_3]_{wY}` is `classG` at `x̂_k ↦ θ(e_k)/3` (`classFromGL6'`). -/
theorem classFromGL6 : ClassFromGL6 := classFromGL6'

end

end S6

end UnionCorr
