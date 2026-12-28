import StanleyConj.GeoInitial
import StanleyConj.GeoProductMdeg
import StanleyConj.GeoKrullHilb
import StanleyConj.GeoKrullPrime

/-!
# Degeneration to a product: Prop. `geo:prop:degeneration` (a) and (c)

This file proves the dimension bound (a) and the nonnegativity (c) of the degeneration of a
torus-stable subvariety to a product. Let `Z` be a torus-stable closed subvariety, `I` its prime
ideal, `d₊ = dim (Z ∩ 𝕍⁺)` and `d₋ = dim (Z ∩ 𝕍⁻)`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`window_nonnegativity.tex` (version of 5 December 2026), Proposition 3.1, and the draft, which is
`geo_section_draft.tex` (version of 5 December 2026, in the worktree
`subdivision-content-extraction-5ccead`), the draft section "Stanley non-negativity via geometry",
Proposition `geo:prop:degeneration`. The proof uses A. Knutson and E. Miller, *Gröbner geometry of
Schubert polynomials*, Ann. of Math. 161 (2005), Theorems I.7.1 and D (`GeoExternal.lean`).

* (a) `dim Z ≤ d₊ + d₋` (`krullDim_le_add`).
* (c) If `dim Z = d₊ + d₋`, then `(-1)^{dim 𝕍⁻ - d₋} 𝒞(Z)` is a combination, with coefficients
  in `ℕ`, of products `∏_{m ∈ S} w_m ∏_{m ∈ S'} (-w_m)`, where `S` is a set of `dim 𝕍⁺ - d₊`
  positive coordinates and `S'` a set of `dim 𝕍⁻ - d₋` negative coordinates
  (`degeneration_nonneg`). In the statement, `d₊`, `d₋` are upper bounds `dp`, `dm` with
  `dim Z = dp + dm`. By (a) they are then the dimensions.

Proof from `exists_degeneration`, `mdeg_extSum`, the theorems of Knutson and Miller
`knutson_miller2005_thm_i_7_1_additivity_multidegree` and
`knutson_miller2005_thm_d_positivity_multidegree_prime`, and the textbook dimension theory of
`GeoExternal.lean`. Every top-dimensional minimal prime of
`J = in_ω(I)` contains `extSum (idealPlus I) (idealMinus I)`, so it contains some
`extSum P₊ P₋` with `P₊`, `P₋` minimal over `idealPlus I`, `idealMinus I`. The dimension count
makes it equal to `extSum P₊ P₋`.
-/

open MvPolynomial

namespace Geo

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-! ## Helper lemmas -/

namespace Degeneration

/-- For a positive grading, the only monomial of weight `0` is `1`. -/
lemma eq_zero_of_weight_eq_zero {τ : Type*} {w : τ → G →₀ ℤ}
    (hw : ∃ χ : (G →₀ ℤ) →+ ℤ, ∀ m, 0 < χ (w m))
    {d : τ →₀ ℕ} (hd : Finsupp.weight w d = 0) : d = 0 := by
  obtain ⟨χ, hχ⟩ := hw
  by_contra h
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact h (Finsupp.ext h')
  have key : χ (Finsupp.weight w d) = ∑ j ∈ d.support, (d j : ℤ) * χ (w j) := by
    rw [Finsupp.weight_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
  rw [hd, map_zero] at key
  have hpos : 0 < ∑ j ∈ d.support, (d j : ℤ) * χ (w j) := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (by positivity) (hχ j).le
    · exact ⟨i, Finsupp.mem_support_iff.mpr hi,
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hχ i)⟩
  omega

omit [Fintype σ] in
/-- A proper homogeneous ideal, for a positive grading, has no element with a nonzero constant
term. -/
lemma le_ker_constantCoeff (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    I ≤ RingHom.ker (constantCoeff : MvPolynomial σ ℂ →+* ℂ) := by
  classical
  intro f hf
  rw [RingHom.mem_ker]
  by_contra h
  have h0 : weightedHomogeneousComponent w 0 f = C (constantCoeff f) := by
    ext d
    rw [coeff_weightedHomogeneousComponent, coeff_C]
    by_cases hd : d = 0
    · subst hd
      simp [constantCoeff_eq]
    · rw [if_neg (fun h' => hd (eq_zero_of_weight_eq_zero hw h')), if_neg (Ne.symm hd)]
  have hmem := hI f hf 0
  rw [h0] at hmem
  exact hne (Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.mpr h).map C))

omit [Fintype σ] [DecidableEq σ] in
/-- An algebra map `aeval g` with `g` of constant term `0` preserves the constant term. -/
lemma constantCoeff_aeval_eq {τ : Type*} (g : σ → MvPolynomial τ ℂ)
    (hg : ∀ m, constantCoeff (g m) = 0) (f : MvPolynomial σ ℂ) :
    constantCoeff (aeval g f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp => simp [hp, hg]

omit [Fintype σ] in
lemma idealPlus_ne_top (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    idealPlus pos I ≠ ⊤ := by
  intro htop
  have hle : idealPlus pos I ≤
      RingHom.ker (constantCoeff : MvPolynomial (PlusC pos) ℂ →+* ℂ) := by
    rw [idealPlus, Ideal.map_le_iff_le_comap]
    intro f hf
    have h1 := le_ker_constantCoeff w hw hI hne hf
    rw [RingHom.mem_ker] at h1
    rw [Ideal.mem_comap, RingHom.mem_ker, restrictPlus,
      constantCoeff_aeval_eq _ (fun m => by split_ifs <;> simp), h1]
  rw [htop] at hle
  have h1 : (1 : MvPolynomial (PlusC pos) ℂ) ∈ RingHom.ker constantCoeff := hle Submodule.mem_top
  simp at h1

omit [Fintype σ] in
lemma idealMinus_ne_top (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    idealMinus pos I ≠ ⊤ := by
  intro htop
  have hle : idealMinus pos I ≤
      RingHom.ker (constantCoeff : MvPolynomial (MinusC pos) ℂ →+* ℂ) := by
    rw [idealMinus, Ideal.map_le_iff_le_comap]
    intro f hf
    have h1 := le_ker_constantCoeff w hw hI hne hf
    rw [RingHom.mem_ker] at h1
    rw [Ideal.mem_comap, RingHom.mem_ker, restrictMinus,
      constantCoeff_aeval_eq _ (fun m => by split_ifs <;> simp), h1]
  rw [htop] at hle
  have h1 : (1 : MvPolynomial (MinusC pos) ℂ) ∈ RingHom.ker constantCoeff := hle Submodule.mem_top
  simp at h1

/-- The dimension is antitone in the ideal. -/
lemma krullDim_anti {τ : Type*} {I J : Ideal (MvPolynomial τ ℂ)} (h : I ≤ J) :
    krullDim J ≤ krullDim I := by
  refine ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x, rfl⟩

/-- For `f : τ → υ` and weights `w` on `υ`, the weight for `w` of the monomial `d` pushed forward
along `f` is the weight of `d` for `w ∘ f`. -/
lemma weight_mapDomain {τ υ : Type*} (f : τ → υ) (w : υ → G →₀ ℤ) (d : τ →₀ ℕ) :
    Finsupp.weight w (d.mapDomain f) = Finsupp.weight (fun m => w (f m)) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • w i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]

/-- `rename f` respects the weighted homogeneous components, for the weights `w` and `w ∘ f`. -/
lemma weightedHomogeneousComponent_rename {τ υ : Type*} (f : τ → υ) (w : υ → G →₀ ℤ)
    (γ : G →₀ ℤ) (φ : MvPolynomial τ ℂ) :
    weightedHomogeneousComponent w γ (rename f φ) =
      rename f (weightedHomogeneousComponent (fun m => w (f m)) γ φ) := by
  induction φ using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [rename_monomial]
    by_cases h : Finsupp.weight (fun m => w (f m)) d = γ
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (isWeightedHomogeneous_monomial _ _ _ ((weight_mapDomain f w d).trans h)),
        IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (isWeightedHomogeneous_monomial _ _ _ h), rename_monomial]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
          (isWeightedHomogeneous_monomial _ _ _ rfl)
          (fun h' => h ((weight_mapDomain f w d).symm.trans h'.symm)),
        IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
          (isWeightedHomogeneous_monomial _ _ _ rfl) (fun h' => h h'.symm), map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The contraction of a homogeneous ideal along `rename f` is homogeneous for `w ∘ f`. -/
lemma isHomogeneousIdeal_comap_rename {τ υ : Type*} (f : τ → υ) (w : υ → G →₀ ℤ)
    (P : Ideal (MvPolynomial υ ℂ)) (hP : IsHomogeneousIdeal w P) :
    IsHomogeneousIdeal (fun m => w (f m)) (P.comap (rename f)) := by
  intro g hg γ
  rw [Ideal.mem_comap] at hg ⊢
  have := hP _ hg γ
  rwa [weightedHomogeneousComponent_rename] at this

/-- `lin` is additive: `lin (-γ) = -lin γ`. -/
lemma lin_neg (γ : G →₀ ℤ) : lin (-γ) = -lin γ := by
  unfold lin
  rw [Finsupp.sum_neg_index (fun _ => by simp), Finsupp.sum, Finsupp.sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/-- For `a ≤ dp`, `b ≤ dm` and `dp + dm ≤ a + b`, `a = dp` and `b = dm`. -/
lemma eq_of_le_of_add_le {a b : WithBot ℕ∞} {dp dm : ℕ} (ha : a ≤ (dp : WithBot ℕ∞))
    (hb : b ≤ (dm : WithBot ℕ∞)) (h : ((dp + dm : ℕ) : WithBot ℕ∞) ≤ a + b) :
    a = dp ∧ b = dm := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
  induction a using ENat.recTopCoe with
  | top =>
    norm_cast at ha
  | coe a =>
  induction b using ENat.recTopCoe with
  | top =>
    norm_cast at hb
  | coe b =>
  have ha' : a ≤ dp := by exact_mod_cast ha
  have hb' : b ≤ dm := by exact_mod_cast hb
  have h' : dp + dm ≤ a + b := by exact_mod_cast h
  constructor
  · have : a = dp := by omega
    subst this; rfl
  · have : b = dm := by omega
    subst this; rfl

/-- The condition on a pair `(S, S')` in Prop. `geo:prop:degeneration` (c): `S` is a set of
`dim 𝕍⁺ - dp` positive coordinates and `S'` a set of `dim 𝕍⁻ - dm` negative coordinates. -/
def DegenCond (pos : σ → Bool) (dp dm : ℕ) (p : Finset σ × Finset σ) : Prop :=
  (∀ m ∈ p.1, pos m = true) ∧ (∀ m ∈ p.2, pos m = false) ∧
    p.1.card + dp = (Finset.univ.filter fun m => pos m = true).card ∧
    p.2.card + dm = (Finset.univ.filter fun m => pos m = false).card

open Classical in
/-- The product `∏_{m ∈ S} w_m ∏_{m ∈ S'} (-w_m)` for a pair satisfying `DegenCond`, and `0`
otherwise. -/
noncomputable def degenTerm (w : σ → G →₀ ℤ) (pos : σ → Bool) (dp dm : ℕ)
    (p : Finset σ × Finset σ) : MvPolynomial G ℚ :=
  if DegenCond pos dp dm p then (∏ m ∈ p.1, lin (w m)) * ∏ m ∈ p.2, lin (-w m) else 0

omit [Fintype σ] [DecidableEq σ] in
lemma neg_one_pow_smul_prod_lin {τ : Type*} (T : Finset τ) (u : τ → G →₀ ℤ) :
    ((-1 : ℚ) ^ T.card) • ∏ a ∈ T, lin (u a) = ∏ a ∈ T, lin (-u a) := by
  simp_rw [lin_neg, neg_eq_neg_one_mul (lin _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Algebra.smul_def]
  simp

/-- **One top-dimensional prime.** Let `w` be a positive grading, `pos` a splitting of the
coordinates into positive and negative ones, with coordinate subspaces `𝕍⁺` and `𝕍⁻`, and `Z` the
zero set of `I`. Let `P` be a homogeneous prime with `P ⊇ extSum (idealPlus I) (idealMinus I)`
and `dim P = dp + dm`, where `dim (Z ∩ 𝕍⁺) ≤ dp` and `dim (Z ∩ 𝕍⁻) ≤ dm` (Krull dimensions of
`idealPlus I` and `idealMinus I`). Then `(-1)^{N⁻ - dm} mdeg w P`, with `N⁻` the number of
negative coordinates, lies in the `ℕ`-span of the products `degenTerm w pos dp dm`. -/
lemma smul_mdeg_prime_mem_span (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    (I P : Ideal (MvPolynomial σ ℂ)) (hP : P.IsPrime) (hPh : IsHomogeneousIdeal w P)
    (hle : extSum pos (idealPlus pos I) (idealMinus pos I) ≤ P) (dp dm : ℕ)
    (hPd : krullDim P = ((dp + dm : ℕ) : WithBot ℕ∞))
    (hp : krullDim (idealPlus pos I) ≤ (dp : WithBot ℕ∞))
    (hm : krullDim (idealMinus pos I) ≤ (dm : WithBot ℕ∞)) :
    ((-1 : ℚ) ^ ((Finset.univ.filter fun m => pos m = false).card - dm)) • mdeg w P ∈
      Submodule.span ℕ (Set.range (degenTerm w pos dp dm)) := by
  classical
  obtain ⟨Pp, hPp_def⟩ : ∃ Pp, Pp = P.comap (inclPlus pos) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm_def⟩ : ∃ Pm, Pm = P.comap (inclMinus pos) := ⟨_, rfl⟩
  have hPp : Pp.IsPrime := hPp_def ▸ Ideal.comap_isPrime _ _
  have hPm : Pm.IsPrime := hPm_def ▸ Ideal.comap_isPrime _ _
  have hPph : IsHomogeneousIdeal (fun m : PlusC pos => w m.1) Pp :=
    hPp_def ▸ isHomogeneousIdeal_comap_rename Subtype.val w P hPh
  have hPmh : IsHomogeneousIdeal (fun m : MinusC pos => w m.1) Pm :=
    hPm_def ▸ isHomogeneousIdeal_comap_rename Subtype.val w P hPh
  have hIPp : idealPlus pos I ≤ Pp := by
    rw [hPp_def, ← Ideal.map_le_iff_le_comap]
    exact le_trans le_sup_left hle
  have hIPm : idealMinus pos I ≤ Pm := by
    rw [hPm_def, ← Ideal.map_le_iff_le_comap]
    exact le_trans le_sup_right hle
  have hext_le : extSum pos Pp Pm ≤ P := by
    rw [hPp_def, hPm_def]
    exact sup_le Ideal.map_comap_le Ideal.map_comap_le
  have hext_prime := isPrime_extSum pos Pp Pm hPp hPm
  have hext_dim := krullDim_extSum pos Pp Pm hPp.ne_top hPm.ne_top
  have hdims : krullDim Pp = dp ∧ krullDim Pm = dm :=
    eq_of_le_of_add_le ((krullDim_anti hIPp).trans hp) ((krullDim_anti hIPm).trans hm)
      (by rw [← hPd, ← hext_dim]; exact krullDim_anti hext_le)
  have hPeq : P = extSum pos Pp Pm :=
    eq_of_le_of_krullDim_eq P _ hP hext_prime hext_le
      (by rw [hPd, hext_dim, hdims.1, hdims.2, Nat.cast_add])
  have hwp : IsPositiveGrading (fun m : PlusC pos => w m.1) :=
    let ⟨χ, h⟩ := hw; ⟨χ, fun m => h m.1⟩
  have hwm : IsPositiveGrading (fun m : MinusC pos => w m.1) :=
    let ⟨χ, h⟩ := hw; ⟨χ, fun m => h m.1⟩
  obtain ⟨cp, hcp, hcpeq⟩ := knutson_miller2005_thm_d_positivity_multidegree_prime _ hwp Pp hPp hPph
  obtain ⟨cm, hcm, hcmeq⟩ := knutson_miller2005_thm_d_positivity_multidegree_prime _ hwm Pm hPm hPmh
  rw [congrArg (mdeg w) hPeq, mdeg_extSum w hw pos Pp Pm hPph hPmh, hcpeq, hcmeq,
    ← mul_smul_comm, Finset.sum_mul]
  refine Submodule.sum_mem _ fun Tp _ => ?_
  by_cases hTp : cp Tp = 0
  · simp [hTp]
  rw [smul_mul_assoc, Nat.cast_smul_eq_nsmul]
  refine Submodule.smul_mem _ _ ?_
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun Tm _ => ?_
  by_cases hTm : cm Tm = 0
  · simp [hTm]
  rw [smul_comm, mul_smul_comm, Nat.cast_smul_eq_nsmul]
  refine Submodule.smul_mem _ _ ?_
  -- the sizes of `Tp` and `Tm`
  have hcardp : Tp.card + dp = (Finset.univ.filter fun m => pos m = true).card := by
    have h := hcp Tp hTp
    rw [hdims.1, Fintype.card_subtype] at h
    exact_mod_cast h
  have hcardm : Tm.card + dm = (Finset.univ.filter fun m => pos m = false).card := by
    have h := hcm Tm hTm
    rw [hdims.2, Fintype.card_subtype] at h
    exact_mod_cast h
  have he : (Finset.univ.filter fun m => pos m = false).card - dm = Tm.card := by omega
  have hcond : DegenCond pos dp dm
      (Tp.map (Function.Embedding.subtype _), Tm.map (Function.Embedding.subtype _)) := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, by rw [Finset.card_map]; exact hcardp,
      by rw [Finset.card_map]; exact hcardm⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hm
      exact a.2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hm
      exact a.2
  refine Submodule.subset_span ⟨(Tp.map (Function.Embedding.subtype _),
    Tm.map (Function.Embedding.subtype _)), ?_⟩
  rw [degenTerm, if_pos hcond, Finset.prod_map, Finset.prod_map, he,
    neg_one_pow_smul_prod_lin]
  rfl

end Degeneration

/-- Prop. `geo:prop:degeneration` (a). Let `w` be a positive grading, `pos` a splitting of the
coordinates into positive and negative ones, `χ` a chamber for it, and `I` a proper homogeneous
ideal with zero set `Z`. Then `dim Z ≤ dim (Z ∩ 𝕍⁺) + dim (Z ∩ 𝕍⁻)`, where `𝕍⁺` and `𝕍⁻` are the
coordinate subspaces of the positive and of the negative coordinates. -/
theorem krullDim_le_add (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    (χ : (G →₀ ℤ) →+ ℤ) (hχ : IsChamber w pos χ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    krullDim I ≤ krullDim (idealPlus pos I) + krullDim (idealMinus pos I) := by
  obtain ⟨J, hJh, hJhilb, hle⟩ := exists_degeneration w hw pos χ hχ I hI
  rw [krullDim_eq_of_hilb_eq w hw I J hI hJh hJhilb.symm,
    ← krullDim_extSum pos _ _ (Degeneration.idealPlus_ne_top w hw pos hI hne)
      (Degeneration.idealMinus_ne_top w hw pos hI hne)]
  exact Degeneration.krullDim_anti hle

/-- Prop. `geo:prop:degeneration` (c). Let `w` be a positive grading, `pos` a splitting of the
coordinates into positive (`pos m = true`) and negative ones, `χ` a chamber for it, and `I` a
homogeneous prime ideal with `krullDim I = dp + dm`, `krullDim (idealPlus pos I) ≤ dp` and
`krullDim (idealMinus pos I) ≤ dm`. Then `(-1)^{N⁻ - dm} mdeg w I`, with `N⁻` the number of
negative coordinates, is a sum over pairs `p = (S, S')` of finite sets of coordinates, with
coefficients `c p ∈ ℕ`, of the products `∏_{m ∈ S} lin (w m) · ∏_{m ∈ S'} lin (-w m)`. Here
`c p ≠ 0` only if `S` consists of positive and `S'` of negative coordinates, `|S| + dp` is the
number of positive coordinates and `|S'| + dm` the number of negative ones (`DegenCond`). -/
theorem degeneration_nonneg (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    (χ : (G →₀ ℤ) →+ ℤ) (hχ : IsChamber w pos χ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (hIp : I.IsPrime) (dp dm : ℕ)
    (hd : krullDim I = ((dp + dm : ℕ) : WithBot ℕ∞))
    (hp : krullDim (idealPlus pos I) ≤ (dp : WithBot ℕ∞))
    (hm : krullDim (idealMinus pos I) ≤ (dm : WithBot ℕ∞)) :
    ∃ c : Finset σ × Finset σ → ℕ,
      (∀ p, c p ≠ 0 → (∀ m ∈ p.1, pos m = true) ∧ (∀ m ∈ p.2, pos m = false) ∧
        p.1.card + dp = (Finset.univ.filter fun m => pos m = true).card ∧
        p.2.card + dm = (Finset.univ.filter fun m => pos m = false).card) ∧
      ((-1 : ℚ) ^ ((Finset.univ.filter fun m => pos m = false).card - dm)) • mdeg w I =
        ∑ p : Finset σ × Finset σ,
          (c p : ℚ) • ((∏ m ∈ p.1, lin (w m)) * ∏ m ∈ p.2, lin (-w m)) := by
  classical
  obtain ⟨J, hJh, hJhilb, hle⟩ := exists_degeneration w hw pos χ hχ I hI
  have hdimJ : krullDim J = ((dp + dm : ℕ) : WithBot ℕ∞) := by
    rw [← krullDim_eq_of_hilb_eq w hw I J hI hJh hJhilb.symm]
    exact hd
  have hJne : J ≠ ⊤ := by
    rintro rfl
    have h : krullDim (⊤ : Ideal (MvPolynomial σ ℂ)) = ⊥ :=
      ringKrullDim_eq_bot_of_subsingleton
    rw [h] at hdimJ
    exact WithBot.bot_ne_coe hdimJ
  have hmdeg : mdeg w I = mdeg w J := by
    have hk : kMoment w I = kMoment w J := by
      funext k
      simp only [kMoment, kPoly, hJhilb]
    unfold mdeg
    rw [hk]
  obtain ⟨s, mult, hs, hsum⟩ := knutson_miller2005_thm_i_7_1_additivity_multidegree w hw J hJh hJne
  suffices hmem : ((-1 : ℚ) ^ ((Finset.univ.filter fun m => pos m = false).card - dm)) •
      mdeg w I ∈ Submodule.span ℕ (Set.range (Degeneration.degenTerm w pos dp dm)) by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℕ).mp hmem
    refine ⟨fun p => if Degeneration.DegenCond pos dp dm p then c p else 0,
      fun p hp => ?_, ?_⟩
    · by_contra h
      exact hp (if_neg h)
    · rw [← hc]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : Degeneration.DegenCond pos dp dm p
      · simp only [Degeneration.degenTerm, if_pos h, Nat.cast_smul_eq_nsmul]
      · simp only [Degeneration.degenTerm, if_neg h, Nat.cast_zero, zero_smul, smul_zero]
  rw [hmdeg, hsum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun P hP => ?_
  obtain ⟨hPmin, hPh, hPdim⟩ := hs P hP
  rw [smul_comm, Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_mem _ _ (Degeneration.smul_mdeg_prime_mem_span w hw pos I P hPmin.1.1
    hPh (hle.trans hPmin.1.2) dp dm (hPdim.trans hdimJ) hp hm)

end Geo
