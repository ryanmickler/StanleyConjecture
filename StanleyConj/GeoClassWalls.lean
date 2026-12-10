import StanleyConj.GeoMoments
import StanleyConj.GeoKWallsLattice
import StanleyConj.GeoKWallsPivot
import StanleyConj.GeoKWallsReverse
import StanleyConj.GeoJackWalls

/-!
# The walls of the multidegrees `𝒞(𝒩)` and `𝒞(𝒫)`

This file proves the walls of the multidegrees `𝒞(𝒩)` and `𝒞(𝒫)` from the walls of the
`K`-polynomials (Theorem 2, `GeoKWalls.lean`) by taking the parts of lowest degree. They are
Proposition `geo:prop:walls` of the draft for the classes, in the form of the walls of `WuF`, `PuF`
(`GeoJackWalls.lean`). Let the cross of the box `(a, c)` be the boxes in row `a` or column `c`.

**Sources.** Both are ours and unpublished. `positivity_notes.md` (`stanley/hidden_structure_2/`,
version of 10 December 2026), §17, Remark 17.5. The draft is `geo_section_draft.tex` (version of
5 December 2026, in `stanley/hidden_structure_2/` of the worktree
`subdivision-content-extraction-5ccead`), the draft section "Stanley non-negativity via geometry".

Notation of `GeoVarieties.lean`. The space `𝕍` has the coordinates `A_ij` of weight
`t_ij = row_i + col_j` and `B_ji` of weight `β - t_ij`, and `𝕍' = 𝕍 ⊕ ℂ` has one more coordinate
`B_p` of weight `-hookLp`, with `hookLp = Σ_i t_ii - (n - 1) β`. The classes `𝒞(𝒩)` and `𝒞(𝒫)` are
the multidegrees of the varieties `𝒩 ⊆ 𝕍` and `𝒫 ⊆ 𝕍'`.

* Lattice walls: modulo `t_ac`,
  `𝒞(𝒩) ≡ ∏_{(i,j) ∉ cross} t_ij ∏_{(i,j) ∈ cross} (β - t_ij)`, and `𝒞(𝒫)` is congruent to
  `-hookLp` times the same product.
* Pivot wall: modulo `hookLp`, `𝒞(𝒫) ≡ β ∏_{i,j} t_ij`.
* Reverse walls, for `n = m + 1 ≥ 3`: in `GeoClassWallsReverse.lean`.

Method. A `K`-wall modulo `1 - e^{v}` is an identity `Σ_γ 𝒦_γ e^{ρ γ} = ∏ (1 - e^{ρ w}) · R` for
`ρ = projW v e`. By `finsum_expW_injective` it is an identity of functions, so its moments agree.
The moments of the left side are the images under `linMap ρ` of the moments of `𝒦`
(`mom_push`), and `linMap ρ` is the substitution `X e ↦ X e - lin v`, whose kernel lies in
`(lin v)` (`JackWalls.mem_span_of_aeval_update_eq_zero`). The moments of the right side are given
by `mom_altSum`. So for `k` below the codimension the `k`-th moment of `𝒦` lies in `(t_ac)` for
every box and, for `𝒫`, in `(hookLp)`; it is homogeneous of degree `k`, so it is `0`
(`eq_zero_of_mem_span_of_lt`, `tt_hookLp_pairwise`). The moment at the codimension has a nonzero
image, so `mdeg` is that moment (`mdeg_eq_of_moments`), and its image is the image of the product.
-/

open MvPolynomial

namespace Geo

noncomputable section

/-! ## From `K`-walls to moments -/

/-- The kernel of `linMap (projW v e)` lies in `(lin v)`: `linMap (projW v e)` is the substitution
`X e ↦ X e - lin v`. -/
theorem linMap_projW_mem_span {n : ℕ} (v : Wt n) (e : GBasis n)
    (f : MvPolynomial (GBasis n) ℚ) (h : linMap (projW v e) f = 0) :
    f ∈ Ideal.span {lin v} := by
  have hfun : (fun b => lin (projW v e (Finsupp.single b 1))) =
      Function.update X e (X e - lin v) := by
    funext b
    simp only [projW, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hb : b = e
    · subst hb
      rw [Finsupp.single_eq_same, one_smul, JackPoly.lin_sub, JackPoly.lin_single_one,
        Function.update_self]
    · rw [Finsupp.single_eq_of_ne' hb, zero_smul, sub_zero, JackPoly.lin_single_one,
        Function.update_of_ne hb]
  have h' : aeval (Function.update X e (X e - lin v)) f = 0 := by
    rw [← hfun]; exact h
  have := JackWalls.mem_span_of_aeval_update_eq_zero e (X e - lin v) f h'
  rwa [sub_sub_cancel] at this

/-- A `K`-wall `Σ_γ 𝒦_γ e^{ρ γ} = ∏_{m ∈ s} (1 - e^{w' m}) · Σ_δ g(δ) e^δ` is the identity of
functions `kPush ρ w I = altSum w' s g` (`finsum_expW_injective`, `finsum_altSum`). -/
theorem kPush_eq_altSum_of_kSumAt {n n' : ℕ} {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq τ] (ρ : Wt n →+ Wt n') (w : σ → Wt n) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (w' : τ → Wt n')
    (s : Finset τ) (g : Wt n' → ℤ) (hg : (Function.support g).Finite)
    (h : kSumAt ρ w I = (∏ m ∈ s, (1 - expW (w' m))) * ∑ᶠ δ, (g δ : SymFrac n') * expW δ) :
    kPush ρ w I = altSum w' s g := by
  have hfin := kPoly_support_finite w hw I hI
  obtain ⟨hA, hA'⟩ := finsum_altSum w' s g hg
  rw [KWReverse.kSumAt_eq ρ w I hfin, ← hA'] at h
  refine finsum_expW_injective ?_ hA h
  refine (hfin.image ρ).subset fun δ hδ => ?_
  rw [Function.mem_support] at hδ
  by_contra hδ'
  apply hδ
  unfold kPush
  apply finsum_eq_zero_of_forall_eq_zero; intro γ
  rw [finsum_eq_if]
  split_ifs with hγ
  · by_contra h0
    exact hδ' ⟨γ, h0, hγ⟩
  · rfl

/-! ### Helpers

`moments_of_wall`: a `K`-wall `Σ_γ 𝒦_γ e^{ρ γ} = ∏_{m ∈ s} (1 - e^{ρ w₀(m)})` gives the images
under `linMap ρ` of the moments of `𝒦` of index at most `|s|`. The eliminated coordinates of the lattice
walls correspond to the boxes: the box `(i, j)` gives `B_ji` in the cross and `A_ij` off it
(`boxN`, `boxP`), and `elimP` has the further coordinate `B_p`. -/

namespace ClassWalls

variable {n : ℕ}

theorem finsum_delta0 :
    ∑ᶠ δ, (((if δ = 0 then 1 else 0 : ℤ)) : SymFrac n) * expW δ = 1 := by
  rw [finsum_eq_single _ 0]
  · simp [expW_zero]
  · intro γ hγ
    simp [hγ]

theorem delta0_support :
    (Function.support (fun δ : Wt n => if δ = 0 then (1 : ℤ) else 0)).Finite :=
  (Set.finite_singleton 0).subset fun γ hγ => by
    by_contra h
    exact hγ (if_neg h)

/-- The moments of `𝒦` of index less than `|s|` lie in the kernel of `linMap ρ`, and the image of
the moment at `|s|` is `(-1)^{|s|} |s|! ∏_{m ∈ s} ρ w₀(m)`. -/
theorem moments_of_wall {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (ρ : Wt n →+ Wt n) (w : σ → Wt n) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (w0 : τ → Wt n) (s : Finset τ)
    (h : kSumAt ρ w I = ∏ m ∈ s, (1 - expW (ρ (w0 m)))) :
    (∀ k < s.card, linMap ρ (kMoment w I k) = 0) ∧
      linMap ρ (kMoment w I s.card) =
        ((-1 : ℚ) ^ s.card * (s.card.factorial : ℚ)) • ∏ m ∈ s, lin (ρ (w0 m)) := by
  have hpush : kPush ρ w I =
      altSum (fun m => ρ (w0 m)) s (fun δ : Wt n => if δ = 0 then (1 : ℤ) else 0) :=
    kPush_eq_altSum_of_kSumAt ρ w hw I hI _ s _ delta0_support
      (by rw [h, finsum_delta0, mul_one])
  have hmom : ∀ k, linMap ρ (kMoment w I k) =
      mom (altSum (fun m => ρ (w0 m)) s (fun δ : Wt n => if δ = 0 then (1 : ℤ) else 0)) k := by
    intro k
    rw [kMoment_eq_mom, ← mom_push ρ _ (kPoly_support_finite w hw I hI), ← hpush]
    rfl
  obtain ⟨h1, h2⟩ := mom_altSum (fun m => ρ (w0 m)) s _ delta0_support 0
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  simp only [zero_add, Nat.descFactorial_self] at h1 h2
  refine ⟨fun k hk => by rw [hmom]; exact h1 k hk, ?_⟩
  rw [hmom, h2, mom_delta, if_pos rfl, mul_one]

/-- If the moments of `𝒦` of index less than `|s|` vanish and the moment at `|s|` does not, the
image of `mdeg` under `linMap ρ` is the image of `∏_{m ∈ s} w₀(m)`. -/
theorem linMap_mdeg_of_wall {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (ρ : Wt n →+ Wt n) (w : σ → Wt n) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (w0 : τ → Wt n) (s : Finset τ)
    (h : kSumAt ρ w I = ∏ m ∈ s, (1 - expW (ρ (w0 m))))
    (hz : ∀ k < s.card, kMoment w I k = 0) (hnz : kMoment w I s.card ≠ 0) :
    linMap ρ (mdeg w I) = linMap ρ (∏ m ∈ s, lin (w0 m)) := by
  rw [mdeg_eq_of_moments w I s.card hz hnz, map_smul, (moments_of_wall ρ w hw I hI w0 s h).2,
    smul_smul, map_prod]
  simp only [linMap_lin]
  have hf : (s.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (-1 : ℚ) ^ s.card / s.card.factorial * ((-1 : ℚ) ^ s.card * s.card.factorial) = 1 := by
    have h1 : (-1 : ℚ) ^ s.card * (-1 : ℚ) ^ s.card = 1 := by
      rw [← mul_pow]
      norm_num
    calc (-1 : ℚ) ^ s.card / s.card.factorial * ((-1 : ℚ) ^ s.card * s.card.factorial)
        = ((-1 : ℚ) ^ s.card * (-1) ^ s.card) * (s.card.factorial / s.card.factorial) := by ring
      _ = 1 := by rw [h1, div_self hf, one_mul]
  rw [this, one_smul]

/-- The coordinate of `𝕍` eliminated at the box `b` on the slice `A_ac = 1`: `B_ji` for
`b = (i, j)` in the cross, `A_ij` off it. -/
def boxN (a c : Fin n) (b : Fin n × Fin n) : NCoord n :=
  if InCross a c b then .B b.2 b.1 else .A b.1 b.2

/-- The coordinate of `𝕍'` eliminated at the box `b` on the slice `A_ac = 1`. -/
def boxP (a c : Fin n) (b : Fin n × Fin n) : Coord n :=
  if InCross a c b then .B b.2 b.1 else .A b.1 b.2

theorem toCoord_boxN (a c : Fin n) (b : Fin n × Fin n) : (boxN a c b).toCoord = boxP a c b := by
  unfold boxN boxP
  split_ifs <;> rfl

theorem boxN_injective (a c : Fin n) : Function.Injective (boxN a c) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold boxN at h
  split_ifs at h <;> cases h <;> rfl

theorem boxP_injective (a c : Fin n) : Function.Injective (boxP a c) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold boxP at h
  split_ifs at h <;> cases h <;> rfl

theorem elimN_eq (a c : Fin n) : elimN a c = Finset.univ.image (boxN a c) := by
  ext m
  simp only [elimN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  cases m with
  | A i j =>
    constructor
    · intro h
      have : ¬ InCross a c (i, j) := by simpa [InCross] using h
      exact ⟨(i, j), by simp [boxN, this]⟩
    · rintro ⟨b, hb⟩
      unfold boxN at hb
      split_ifs at hb with hc
      cases hb
      simpa [InCross] using hc
  | B j i =>
    constructor
    · intro h
      have : InCross a c (i, j) := by simpa [InCross] using h
      exact ⟨(i, j), by simp [boxN, this]⟩
    · rintro ⟨b, hb⟩
      unfold boxN at hb
      split_ifs at hb with hc
      cases hb
      simpa [InCross] using hc

theorem Bp_not_mem_image (a c : Fin n) : Coord.Bp ∉ Finset.univ.image (boxP a c) := by
  simp only [Finset.mem_image, not_exists, Finset.mem_univ, true_and]
  intro b hb
  unfold boxP at hb
  split_ifs at hb

theorem elimP_eq (a c : Fin n) : elimP a c = insert .Bp (Finset.univ.image (boxP a c)) := by
  ext m
  simp only [elimP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  cases m with
  | A i j =>
    constructor
    · intro h
      have : ¬ InCross a c (i, j) := by simpa [InCross] using h
      exact Or.inr ⟨(i, j), by simp [boxP, this]⟩
    · rintro (hb | ⟨b, hb⟩)
      · cases hb
      unfold boxP at hb
      split_ifs at hb with hc
      cases hb
      simpa [InCross] using hc
  | B j i =>
    constructor
    · intro h
      have : InCross a c (i, j) := by simpa [InCross] using h
      exact Or.inr ⟨(i, j), by simp [boxP, this]⟩
    · rintro (hb | ⟨b, hb⟩)
      · cases hb
      unfold boxP at hb
      split_ifs at hb with hc
      cases hb
      simpa [InCross] using hc
  | Bp => simp

theorem card_elimN (a c : Fin n) : (elimN a c).card = n ^ 2 := by
  rw [elimN_eq, Finset.card_image_of_injective _ (boxN_injective a c), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

theorem card_elimP (a c : Fin n) : (elimP a c).card = n ^ 2 + 1 := by
  rw [elimP_eq, Finset.card_insert_of_notMem (Bp_not_mem_image a c),
    Finset.card_image_of_injective _ (boxP_injective a c), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

theorem prod_elimN {M : Type*} [CommMonoid M] (a c : Fin n) (F : NCoord n → M) :
    ∏ m ∈ elimN a c, F m = ∏ b : Fin n × Fin n, F (boxN a c b) := by
  rw [elimN_eq, Finset.prod_image fun b _ b' _ h => boxN_injective a c h]

theorem prod_elimP {M : Type*} [CommMonoid M] (a c : Fin n) (F : Coord n → M) :
    ∏ m ∈ elimP a c, F m = F .Bp * ∏ b : Fin n × Fin n, F (boxP a c b) := by
  rw [elimP_eq, Finset.prod_insert (Bp_not_mem_image a c),
    Finset.prod_image fun b _ b' _ h => boxP_injective a c h]

theorem prod_lin_boxP (a c : Fin n) :
    ∏ b : Fin n × Fin n, lin (wP (boxP a c b)) =
      (∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), lin (tt b.1 b.2)) *
        ∏ b ∈ Finset.univ.filter (InCross a c), lin (bet - tt b.1 b.2) := by
  have e : ∀ b, lin (wP (boxP a c b)) =
      if InCross a c b then lin (bet - tt b.1 b.2) else lin (tt b.1 b.2) := by
    intro b
    unfold boxP
    split_ifs <;> rfl
  simp_rw [e]
  rw [Finset.prod_ite, mul_comm]

theorem wN_boxN (a c : Fin n) (b : Fin n × Fin n) : wN (boxN a c b) = wP (boxP a c b) := by
  rw [← toCoord_boxN]
  rfl

theorem lin_ne_zero_of_apply {G : Type*} (x : G →₀ ℤ) (b : G) (h : x b ≠ 0) : lin x ≠ 0 := by
  classical
  intro h0
  have := JackPoly.coeff_lin x b
  rw [h0, coeff_zero] at this
  exact h (by exact_mod_cast this.symm)

theorem projW_apply (v : Wt n) (e : GBasis n) (x : Wt n) : projW v e x = x - x e • v := rfl

/-- On the lattice wall of `(a, c)` the weights of the eliminated coordinates have nonzero
images: `ρ t_ij = t_ij` off column `c`, and `ρ (β - t_ij)` has `β`-coefficient `1`. -/
theorem lin_rho_boxP_ne_zero (a c : Fin n) (b : Fin n × Fin n) :
    lin (projW (tt a c) (.col c) (wP (boxP a c b))) ≠ 0 := by
  unfold boxP
  split_ifs with hb
  · apply lin_ne_zero_of_apply _ .beta
    simp [projW_apply, wP, JackPoly.tt_apply_beta, bet]
  · have hc : b.2 ≠ c := fun h => hb (Or.inr h)
    apply lin_ne_zero_of_apply _ (.row b.1)
    simp [projW_apply, wP, JackPoly.tt_apply_row, JackPoly.tt_apply_col, hc]

/-- `ρ (-hookLp)` has `β`-coefficient `n - 1`. -/
theorem lin_rho_Bp_ne_zero (hn : 2 ≤ n) (a c : Fin n) :
    lin (projW (tt a c) (.col c) (wP (.Bp : Coord n))) ≠ 0 := by
  apply lin_ne_zero_of_apply _ .beta
  simp [projW_apply, wP, JackPoly.tt_apply_beta, JackPoly.hookLp_apply_beta]
  omega

/-- The weights of the pivot wall: `β` (`none`) and the `t_ij` (`some (i, j)`). -/
def pivW : Option (Fin n × Fin n) → Wt n := fun o => o.elim bet fun b => tt b.1 b.2

/-- (KW3) as a product over `Option (Fin n × Fin n)`. -/
theorem kwall_P_pivot' (hn : 2 ≤ n) :
    kSumAt (projW (hookLp n) (.row ⟨0, by omega⟩)) wP (Pideal n) =
      ∏ o ∈ (Finset.univ : Finset (Option (Fin n × Fin n))),
        (1 - expW (projW (hookLp n) (.row ⟨0, by omega⟩) (pivW o))) := by
  rw [kwall_P_pivot hn, Fintype.prod_option]
  rfl

theorem card_univ_option : (Finset.univ : Finset (Option (Fin n × Fin n))).card = n ^ 2 + 1 := by
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, sq]

theorem factor_ne_zero (N : ℕ) : (-1 : ℚ) ^ N * (N.factorial : ℚ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end ClassWalls

/-! ## The multidegrees are the moments at the codimension -/

/-- The moments of `𝒦(𝒫)` of index less than the codimension `n² + 1` vanish, and the moment at
`n² + 1` is not `0`. -/
theorem kMoment_P (n : ℕ) (hn : 2 ≤ n) :
    (∀ k < n ^ 2 + 1, kMoment wP (Pideal n) k = 0) ∧ kMoment wP (Pideal n) (n ^ 2 + 1) ≠ 0 := by
  have hlat := fun a c : Fin n => ClassWalls.moments_of_wall (projW (tt a c) (.col c)) wP
    (wP_positive hn) (Pideal n) Pideal_homogeneous wP (elimP a c) (kwall_P_lattice hn a c)
  have hpiv := ClassWalls.moments_of_wall _ wP (wP_positive hn) (Pideal n) Pideal_homogeneous
    ClassWalls.pivW Finset.univ (ClassWalls.kwall_P_pivot' hn)
  refine ⟨fun k hk => ?_, fun h0 => ?_⟩
  · obtain ⟨hne, hprop⟩ := tt_hookLp_pairwise hn
    refine eq_zero_of_mem_span_of_lt Finset.univ _ (fun o _ => ?_) (fun o _ => hne o)
      (fun o _ o' _ h => hprop o o' h) _ k (mom_isHomogeneous _ k)
      (by rw [ClassWalls.card_univ_option]; exact hk) (fun o _ => ?_)
    · cases o <;> exact JackPoly.lin_isHomogeneous _
    · cases o with
      | none =>
        exact linMap_projW_mem_span (hookLp n) (.row ⟨0, by omega⟩) _
          (hpiv.1 k (by rw [ClassWalls.card_univ_option]; exact hk))
      | some b =>
        exact linMap_projW_mem_span (tt b.1 b.2) (.col b.2) _
          ((hlat b.1 b.2).1 k (by rw [ClassWalls.card_elimP]; exact hk))
  · have h := (hlat ⟨0, by omega⟩ ⟨0, by omega⟩).2
    rw [ClassWalls.card_elimP, h0, map_zero, ClassWalls.prod_elimP] at h
    exact smul_ne_zero (ClassWalls.factor_ne_zero _)
      (mul_ne_zero (ClassWalls.lin_rho_Bp_ne_zero hn _ _)
        (Finset.prod_ne_zero_iff.mpr fun b _ => ClassWalls.lin_rho_boxP_ne_zero _ _ b)) h.symm

/-- The moments of `𝒦(𝒩)` of index less than the codimension `n²` vanish, and the moment at `n²`
is not `0`. -/
theorem kMoment_N (n : ℕ) (hn : 2 ≤ n) :
    (∀ k < n ^ 2, kMoment wN (Nideal n) k = 0) ∧ kMoment wN (Nideal n) (n ^ 2) ≠ 0 := by
  have hlat := fun a c : Fin n => ClassWalls.moments_of_wall (projW (tt a c) (.col c)) wN
    wN_positive (Nideal n) Nideal_homogeneous wN (elimN a c) (kwall_N_lattice hn a c)
  refine ⟨fun k hk => ?_, fun h0 => ?_⟩
  · obtain ⟨hne, hprop⟩ := tt_hookLp_pairwise hn
    refine eq_zero_of_mem_span_of_lt (Finset.univ : Finset (Fin n × Fin n))
      (fun b => lin (tt b.1 b.2)) (fun b _ => JackPoly.lin_isHomogeneous _)
      (fun b _ => hne (some b))
      (fun b _ b' _ h => hprop (some b) (some b') (fun e => h (Option.some_injective _ e))) _ k
      (mom_isHomogeneous _ k)
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]; exact hk)
      (fun b _ => linMap_projW_mem_span (tt b.1 b.2) (.col b.2) _
        ((hlat b.1 b.2).1 k (by rw [ClassWalls.card_elimN]; exact hk)))
  · have h := (hlat ⟨0, by omega⟩ ⟨0, by omega⟩).2
    rw [ClassWalls.card_elimN, h0, map_zero, ClassWalls.prod_elimN] at h
    refine smul_ne_zero (ClassWalls.factor_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun b _ => ?_) h.symm
    rw [ClassWalls.wN_boxN]
    exact ClassWalls.lin_rho_boxP_ne_zero _ _ b

/-- For `n ≥ 2`, the class `𝒞(𝒫)` is a homogeneous polynomial of degree `n² + 1`, the codimension
of `𝒫` in `𝕍'`. -/
theorem classP_isHomogeneous (n : ℕ) (hn : 2 ≤ n) : (classP n).IsHomogeneous (n ^ 2 + 1) := by
  obtain ⟨hz, hnz⟩ := kMoment_P n hn
  rw [classP, mdeg_eq_of_moments _ _ _ hz hnz, smul_eq_C_mul]
  exact (mom_isHomogeneous _ _).C_mul _

theorem classN_isHomogeneous (n : ℕ) (hn : 2 ≤ n) : (classN n).IsHomogeneous (n ^ 2) := by
  obtain ⟨hz, hnz⟩ := kMoment_N n hn
  rw [classN, mdeg_eq_of_moments _ _ _ hz hnz, smul_eq_C_mul]
  exact (mom_isHomogeneous _ _).C_mul _

/-! ## The walls -/

variable {n : ℕ}

/-- **Lattice wall for `𝒞(𝒩)`.** Modulo `t_ac`,
`𝒞(𝒩) ≡ ∏_{(i,j) ∉ cross} t_ij · ∏_{(i,j) ∈ cross} (β - t_ij)`. -/
theorem classN_lattice_wall (hn : 2 ≤ n) (a c : Fin n) :
    classN n - (∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), lin (tt b.1 b.2)) *
        ∏ b ∈ Finset.univ.filter (InCross a c), lin (bet - tt b.1 b.2) ∈
      Ideal.span {lin (tt a c)} := by
  obtain ⟨hz, hnz⟩ := kMoment_N n hn
  have hz' : ∀ k < (elimN a c).card, kMoment wN (Nideal n) k = 0 := by
    rw [ClassWalls.card_elimN]; exact hz
  have hnz' : kMoment wN (Nideal n) (elimN a c).card ≠ 0 := by
    rw [ClassWalls.card_elimN]; exact hnz
  apply linMap_projW_mem_span (tt a c) (.col c)
  rw [map_sub, classN, ClassWalls.linMap_mdeg_of_wall _ wN wN_positive (Nideal n)
    Nideal_homogeneous wN (elimN a c) (kwall_N_lattice hn a c) hz' hnz', ClassWalls.prod_elimN,
    ← ClassWalls.prod_lin_boxP]
  simp only [ClassWalls.wN_boxN, sub_self]

/-- **Lattice wall for `𝒞(𝒫)`.** Modulo `t_ac`,
`𝒞(𝒫) ≡ -hookLp · ∏_{(i,j) ∉ cross} t_ij · ∏_{(i,j) ∈ cross} (β - t_ij)`. -/
theorem classP_lattice_wall (hn : 2 ≤ n) (a c : Fin n) :
    classP n + lin (hookLp n) *
        ((∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), lin (tt b.1 b.2)) *
          ∏ b ∈ Finset.univ.filter (InCross a c), lin (bet - tt b.1 b.2)) ∈
      Ideal.span {lin (tt a c)} := by
  obtain ⟨hz, hnz⟩ := kMoment_P n hn
  have hz' : ∀ k < (elimP a c).card, kMoment wP (Pideal n) k = 0 := by
    rw [ClassWalls.card_elimP]; exact hz
  have hnz' : kMoment wP (Pideal n) (elimP a c).card ≠ 0 := by
    rw [ClassWalls.card_elimP]; exact hnz
  apply linMap_projW_mem_span (tt a c) (.col c)
  rw [map_add, classP, ClassWalls.linMap_mdeg_of_wall _ wP (wP_positive hn) (Pideal n)
    Pideal_homogeneous wP (elimP a c) (kwall_P_lattice hn a c) hz' hnz', ClassWalls.prod_elimP,
    ClassWalls.prod_lin_boxP, ← map_add,
    show lin (wP (.Bp : Coord n)) = -lin (hookLp n) from JackPoly.lin_neg _, neg_mul,
    neg_add_cancel, map_zero]

/-- **Pivot wall for `𝒞(𝒫)`.** Modulo `hookLp`, `𝒞(𝒫) ≡ β ∏_{i,j} t_ij`. -/
theorem classP_pivot_wall (hn : 2 ≤ n) :
    classP n - lin bet * ∏ b : Fin n × Fin n, lin (tt b.1 b.2) ∈
      Ideal.span {lin (hookLp n)} := by
  obtain ⟨hz, hnz⟩ := kMoment_P n hn
  have hz' : ∀ k < (Finset.univ : Finset (Option (Fin n × Fin n))).card,
      kMoment wP (Pideal n) k = 0 := by
    rw [ClassWalls.card_univ_option]; exact hz
  have hnz' : kMoment wP (Pideal n) (Finset.univ : Finset (Option (Fin n × Fin n))).card ≠ 0 := by
    rw [ClassWalls.card_univ_option]; exact hnz
  apply linMap_projW_mem_span (hookLp n) (.row ⟨0, by omega⟩)
  rw [map_sub, classP, ClassWalls.linMap_mdeg_of_wall _ wP (wP_positive hn) (Pideal n)
    Pideal_homogeneous ClassWalls.pivW Finset.univ (ClassWalls.kwall_P_pivot' hn) hz' hnz',
    Fintype.prod_option]
  exact sub_self _

end

end Geo
