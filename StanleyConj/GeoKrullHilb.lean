import StanleyConj.GeoKrullProofs
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.Interval
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Proof of `krullDim_eq_of_hilb_eq`

`krullDim_eq_of_hilb_eq`: for a positive grading `w` and `w`-homogeneous ideals `I`, `J` of
`ℂ[σ]` with `hilb w I = hilb w J`, `dim ℂ[σ]/I = dim ℂ[σ]/J`. No Hilbert polynomial
is used. The argument compares the growth of the summed Hilbert function with the sizes of sets
of variables that are independent modulo an ideal. The route is ours. Each step is a standard
fact, proved here from Mathlib.

A set `T ⊆ σ` is *independent modulo `I`* when `ℂ[z_m, m ∈ T] ∩ I = 0`, that is, every `f ∈ I`
with `f ∈ supported ℂ T` is `0`.

1. For `I ≠ ⊤`, `dim ℂ[σ]/I` is the largest size of a set independent modulo `I`.
   * `exists_indep_of_le_krullDim`: if `n ≤ dim ℂ[σ]/I`, some `T` independent modulo `I` has
     `|T| ≥ n`. Take a Noether normalization `g : ℂ[x_1, …, x_s] → ℂ[σ]/I`, `s = dim ℂ[σ]/I`
     (`exists_noether`, `GeoKrullProofs.lean`), and a prime `Q` of `ℂ[σ]/I` over the zero ideal
     (lying over, Mathlib's `Ideal.exists_ideal_over_prime_of_isIntegral`). For the preimage `P`
     of `Q` in `ℂ[σ]`, `trdeg_ℂ ℂ[σ]/P = s` (`trdeg_eq_of_integral`), and a transcendence basis can
     be chosen among the images of the variables (Mathlib's
     `exists_isTranscendenceBasis_subset`). Its variables are independent modulo `P ⊇ I`.
   * `card_le_krullDim_of_indep`: if `T` is independent modulo `J`, then `|T| ≤ dim ℂ[σ]/J`. Some
     prime `P ⊇ J` is disjoint from `ℂ[z_T] \ 0` (Mathlib's `Ideal.exists_le_prime_disjoint`), so
     `ℂ[z_T] → ℂ[σ]/P` is injective and `le_krullDim_of_injective` applies.
2. Fix `χ` positive on the weights, `χ(w m) ≥ 1`. For `N ∈ ℕ` let `F_I(N)` be the sum of
   `hilb w I γ` over the weights `γ` of the exponents `a` with `χ(weight a) ≤ N`.
   * Lower bound (`card_le_hilb`, `pow_le_card_box`): if `T` is independent modulo `I`, the
     monomials in `z_T` of degree `γ` are linearly independent in the degree-`γ` piece of
     `ℂ[σ]/I`. Hence `F_I(N) ≥ (⌊N/K⌋ + 1)^{|T|}` with `K = Σ_m χ(w m)`. This needs no
     homogeneity of `I`.
   * Upper bound (`hilb_le_card`, `card_filter_not_mem_le`): suppose `J` is homogeneous and every
     `(d+1)`-subset `T'` of `σ` has a nonzero `f_{T'} ∈ J ∩ ℂ[z_{T'}]`. Fix a monomial order. The
     monomials divisible by no leading monomial of an `f_{T'}` span every graded piece of
     `ℂ[σ]/J` (division by the leading term, using that `J` is homogeneous). Such a monomial has
     at most `d` exponents `≥ k`, where `k` exceeds every exponent of every leading monomial. So
     `F_J(N) ≤ C (N + 1)^d` for a constant `C`.
3. `krullDim_le_of_hilb_eq`: if `J` is homogeneous and `hilb w I = hilb w J`, then
   `dim ℂ[σ]/I ≤ dim ℂ[σ]/J`. Otherwise `D = dim ℂ[σ]/I > d = dim ℂ[σ]/J`. Step 1 gives a set
   `T` independent modulo `I` with `|T| ≥ D`, and shows that no `(d+1)`-subset is independent
   modulo `J`. Step 2 gives `(⌊N/K⌋ + 1)^D ≤ C (N + 1)^d` for every `N`, which fails for large
   `N` (`arith_contra`). The case `J = ⊤` uses `hilb w ⊤ = 0` and `hilb w I 0 ≥ 1`.

The equality follows by applying step 3 in both directions.

**Sources.** Stacks Project (version of 14 July 2026), Chapter 10 (Commutative Algebra): Step 1
uses Lemma 10.115.4 (tag 00OY, Noether normalization with `dim S = r`) and Lemma 10.116.1
(tag 00P0, `dim S = trdeg` for a finite type domain over a field), through `GeoKrullProofs.lean`.

The section variables include `[DecidableEq σ]`. That instance is unused in some auxiliary
statements here, so the linter for unused section variables is switched off.
-/

set_option linter.unusedSectionVars false

open MvPolynomial

namespace Geo

namespace KrullAux

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- If `n ≤ dim ℂ[σ]/I`, there is a set `T` of at least `n` variables with
`ℂ[z_T] ∩ I = 0`. -/
theorem exists_indep_of_le_krullDim (I : Ideal (MvPolynomial σ ℂ)) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ krullDim I) :
    ∃ T : Finset σ, n ≤ T.card ∧ ∀ f ∈ I, f ∈ supported ℂ (T : Set σ) → f = 0 := by
  have hI : I ≠ ⊤ := by
    rintro rfl
    have : krullDim (⊤ : Ideal (MvPolynomial σ ℂ)) = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [this] at hn
    exact absurd hn (by simp)
  have : Nontrivial (MvPolynomial σ ℂ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨s, g, hinj, hint, hdim⟩ := exists_noether ℂ (MvPolynomial σ ℂ ⧸ I)
  have hns : n ≤ s := by
    have := hn.trans_eq hdim
    exact_mod_cast this
  -- a prime of `ℂ[σ]/I` lying over the zero ideal of `ℂ[x_1, …, x_s]`
  obtain ⟨Q, hQ, hQg⟩ : ∃ Q : Ideal (MvPolynomial σ ℂ ⧸ I), Q.IsPrime ∧
      Q.comap g.toRingHom = ⊥ := by
    let := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ I) := ⟨hint⟩
    have hker : (⊥ : Ideal (MvPolynomial σ ℂ ⧸ I)).comap
        (algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ I)) ≤ ⊥ := by
      rw [← RingHom.ker_eq_comap_bot]
      exact le_of_eq ((RingHom.injective_iff_ker_eq_bot g.toRingHom).1 hinj)
    obtain ⟨Q, -, hQ, hQg⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ⊥ ⊥ hker
    exact ⟨Q, hQ, hQg⟩
  set P : Ideal (MvPolynomial σ ℂ) := Q.comap (Ideal.Quotient.mk I) with hPdef
  have hP : P.IsPrime := Ideal.comap_isPrime _ Q
  have hIP : I ≤ P := fun y hy => by
    rw [hPdef, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact Q.zero_mem
  let g' : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P :=
    (Ideal.Quotient.factorₐ ℂ hIP).comp g
  have hfac : ∀ z : MvPolynomial σ ℂ ⧸ I, Ideal.Quotient.factor hIP z = 0 → z ∈ Q := by
    intro z hz
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact hz
  have hinj' : Function.Injective g' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ Q.comap g.toRingHom := hfac _ ha
    rw [hQg] at this
    exact this
  have hint' : g'.IsIntegral :=
    hint.trans _ _ (RingHom.isIntegral_of_surjective _ (Ideal.Quotient.factor_surjective hIP))
  have htr := trdeg_eq_of_integral s g' hinj' hint'
  -- the images of the variables in `ℂ[σ]/P`
  let x : σ → MvPolynomial σ ℂ ⧸ P := fun m => Ideal.Quotient.mk P (X m)
  have hx : (Ideal.Quotient.mkₐ ℂ P : MvPolynomial σ ℂ →ₐ[ℂ] _) = aeval x :=
    MvPolynomial.algHom_ext fun m => by simp [x]
  have hadj : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    have : Set.range x = (Ideal.Quotient.mkₐ ℂ P) '' Set.range X := by
      rw [← Set.range_comp]; rfl
    rw [this, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ P
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) (MvPolynomial σ ℂ ⧸ P) :=
    ⟨fun a => by
      have ha : a ∈ Algebra.adjoin ℂ (Set.range x) := hadj ▸ Algebra.mem_top
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℂ (Set.range x)) ⟨a, ha⟩⟩
  have : Nontrivial (MvPolynomial σ ℂ ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have := (faithfulSMul_iff_algebraMap_injective ℂ (MvPolynomial σ ℂ ⧸ P)).2
    (algebraMap ℂ _).injective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨u, hut, hinjOn⟩ := Set.exists_image_eq_injOn_of_subset_range hts
  have hcard : t.ncard = s := by
    have := ht.cardinalMk_eq_trdeg
    rw [htr] at this
    rw [← Nat.card_coe_set_eq, Nat.card, this, Cardinal.toNat_natCast]
  classical
  refine ⟨u.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card', ← hinjOn.ncard_image, hut, hcard]
    exact hns
  · intro f hfI hfT
    rw [Set.coe_toFinset, supported_eq_range_rename] at hfT
    obtain ⟨g₀, rfl⟩ := hfT
    let e : u → t := fun m => ⟨x m, hut ▸ Set.mem_image_of_mem x m.2⟩
    have he : Function.Injective e := fun a b hab =>
      Subtype.ext (hinjOn a.2 b.2 (congrArg Subtype.val hab))
    have hind := ht.1.comp e he
    have h0 : aeval (fun m : u => x m) g₀ = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hfI)
      change Ideal.Quotient.mk P (rename Subtype.val g₀) = 0 at this
      rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, hx, aeval_rename] at this
      exact this
    have : g₀ = 0 := (injective_iff_map_eq_zero _).1 hind g₀ h0
    change rename Subtype.val g₀ = 0
    rw [this, map_zero]

/-- If `ℂ[z_T] ∩ J = 0` for a set `T` of variables, then `|T| ≤ dim ℂ[σ]/J`. -/
theorem card_le_krullDim_of_indep (J : Ideal (MvPolynomial σ ℂ)) (T : Finset σ)
    (hT : ∀ f ∈ J, f ∈ supported ℂ (T : Set σ) → f = 0) :
    (T.card : WithBot ℕ∞) ≤ krullDim J := by
  let M : Submonoid (MvPolynomial σ ℂ) :=
    (supported ℂ (T : Set σ)).toSubmonoid ⊓ nonZeroDivisors (MvPolynomial σ ℂ)
  have hdisj : Disjoint (J : Set (MvPolynomial σ ℂ)) M := by
    rw [Set.disjoint_left]
    intro f hfJ hfM
    have hf0 := hT f hfJ hfM.1
    exact (nonZeroDivisors.ne_zero hfM.2) hf0
  obtain ⟨P, hP, hJP, hPM⟩ := Ideal.exists_le_prime_disjoint J M hdisj
  let e : Fin T.card → σ := fun i => (T.equivFin.symm i : σ)
  have he : Function.Injective e := fun a b hab => T.equivFin.symm.injective (Subtype.ext hab)
  let φ : MvPolynomial (Fin T.card) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P :=
    (Ideal.Quotient.mkₐ ℂ P).comp (rename e)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have haP : rename e a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have haT : rename e a ∈ supported ℂ (T : Set σ) := by
      rw [mem_supported]
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (vars_rename e a hi)
      exact (T.equivFin.symm j).2
    by_contra hne
    have h0 : rename e a ≠ 0 := fun h => hne (rename_injective e he (by rw [h, map_zero]))
    exact Set.disjoint_left.mp hPM haP ⟨haT, mem_nonZeroDivisors_of_ne_zero h0⟩
  refine (le_krullDim_of_injective P hP T.card φ hφ).trans ?_
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hJP)
    (Ideal.Quotient.factor_surjective hJP)

section Hilb

variable {G : Type*}

/-- The exponents `a` with `a m ≤ N` for every `m`. -/
noncomputable def box (N : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)

theorem mem_box {N : ℕ} {a : σ →₀ ℕ} : a ∈ box N ↔ ∀ m, a m ≤ N := by
  simp [box, Finsupp.le_def]

/-- `χ(weight a) = Σ_m a_m χ(w m)`. -/
theorem chi_weight (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ) (a : σ →₀ ℕ) :
    χ (Finsupp.weight w a) = ∑ m, (a m : ℤ) * χ (w m) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  simp [map_nsmul]

/-- For `χ` positive on the weights, every exponent `a_m` is at most `χ(weight a)`. -/
theorem le_chi_weight (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ) (hχ : ∀ m, 0 < χ (w m))
    (a : σ →₀ ℕ) (m : σ) : (a m : ℤ) ≤ χ (Finsupp.weight w a) := by
  rw [chi_weight]
  calc (a m : ℤ) ≤ (a m : ℤ) * χ (w m) := le_mul_of_one_le_right (by positivity) (hχ m)
    _ ≤ ∑ m', (a m' : ℤ) * χ (w m') :=
      Finset.single_le_sum (f := fun m' => (a m' : ℤ) * χ (w m'))
        (fun m' _ => mul_nonneg (by positivity) (hχ m').le) (Finset.mem_univ m)

/-- For a positive grading, finitely many exponents have a given weight. -/
theorem finite_weight_eq (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ) (hχ : ∀ m, 0 < χ (w m))
    (γ : G →₀ ℤ) : {d : σ →₀ ℕ | Finsupp.weight w d = γ}.Finite := by
  refine (box (χ γ).toNat).finite_toSet.subset fun d hd => ?_
  rw [Finset.mem_coe, mem_box]
  intro m
  have := le_chi_weight χ w hχ d m
  rw [Set.mem_ofPred_eq.mp hd] at this
  omega

/-- For a positive grading, every graded piece of `ℂ[σ]` is finite-dimensional (Mathlib's
`weightedHomogeneousSubmodule_eq_finsupp_supported`, `AddMonoidAlgebra.supportedEquivFinsupp`). -/
theorem finite_gradedPiece (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ) (hχ : ∀ m, 0 < χ (w m))
    (γ : G →₀ ℤ) : Module.Finite ℂ (gradedPiece w γ) := by
  have hfin := finite_weight_eq χ w hχ γ
  have : Finite {d : σ →₀ ℕ | Finsupp.weight w d = γ} := hfin.to_subtype
  rw [gradedPiece, weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm

theorem monomial_mem_gradedPiece (w : σ → G →₀ ℤ) (a : σ →₀ ℕ) (c : ℂ) :
    monomial a c ∈ gradedPiece w (Finsupp.weight w a) := by
  rw [gradedPiece, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

/-- Lower bound for the Hilbert function. If `ℂ[z_T] ∩ I = 0`, then `hilb w I γ` is at least the
number of elements of any finite set `S` of exponents of weight `γ` supported in `T`: their
monomials are linearly independent modulo `I`. -/
theorem card_le_hilb (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ) (hχ : ∀ m, 0 < χ (w m))
    (I : Ideal (MvPolynomial σ ℂ)) (T : Finset σ)
    (hT : ∀ f ∈ I, f ∈ supported ℂ (T : Set σ) → f = 0) (γ : G →₀ ℤ)
    (S : Finset (σ →₀ ℕ)) (hS : ∀ a ∈ S, Finsupp.weight w a = γ ∧ ↑a.support ⊆ (T : Set σ)) :
    S.card ≤ hilb w I γ := by
  classical
  have := finite_gradedPiece χ w hχ γ
  set K := (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype
  let y : S → gradedPiece w γ := fun a =>
    ⟨monomial a.1 1, (hS a.1 a.2).1 ▸ monomial_mem_gradedPiece w a.1 1⟩
  let v : S → gradedPiece w γ ⧸ K := fun a => Submodule.Quotient.mk (y a)
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hmem : (∑ i, c i • y i) ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa [map_smul, v] using hc
    have hp : (∑ i : S, c i • monomial i.1 (1 : ℂ)) ∈ I := by
      have := Submodule.mem_comap.mp hmem
      simpa [y] using this
    have hpT : (∑ i : S, c i • monomial i.1 (1 : ℂ)) ∈ supported ℂ (T : Set σ) := by
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
      rw [mem_supported, vars_monomial one_ne_zero]
      exact (hS i.1 i.2).2
    have h0 := hT _ hp hpT
    have := congrArg (coeff a.1) h0
    rw [coeff_sum] at this
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
      coeff_zero] at this
    rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb (Subtype.ext h))
      (fun h => absurd (Finset.mem_univ a) h), if_pos rfl] at this
    exact this
  have := hv.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- Upper bound for the Hilbert function of a homogeneous ideal `J`. Let `m` be a monomial order
and `U` a set of exponents each of which is the leading exponent `m.degree g` of some nonzero
`g ∈ J`. Then the monomials of weight `γ` with exponent outside `U` span the degree-`γ` piece of
`ℂ[σ]/J`. So `hilb w J γ` is at most the size of any finite set `S` containing those exponents.
The proof is division by leading terms, by well-founded induction along `m`. -/
theorem hilb_le_card (m : MonomialOrder σ) (w : σ → G →₀ ℤ) (J : Ideal (MvPolynomial σ ℂ))
    (hJ : IsHomogeneousIdeal w J) (U : Set (σ →₀ ℕ))
    (hU : ∀ a ∈ U, ∃ g ∈ J, g ≠ 0 ∧ m.degree g = a) (γ : G →₀ ℤ) (S : Finset (σ →₀ ℕ))
    (hS : ∀ a, Finsupp.weight w a = γ → a ∉ U → a ∈ S) :
    hilb w J γ ≤ S.card := by
  classical
  set K := (J.restrictScalars ℂ).comap (gradedPiece w γ).subtype
  let comp : MvPolynomial σ ℂ →ₗ[ℂ] gradedPiece w γ :=
    LinearMap.codRestrict (gradedPiece w γ) (weightedHomogeneousComponent w γ)
      fun f => weightedHomogeneousComponent_isWeightedHomogeneous γ f
  let π : MvPolynomial σ ℂ →ₗ[ℂ] gradedPiece w γ ⧸ K := K.mkQ ∘ₗ comp
  have hπJ : ∀ g ∈ J, π g = 0 := by
    intro g hg
    change K.mkQ (comp g) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hJ g hg γ
  have hπmon : ∀ (a : σ →₀ ℕ) (c : ℂ), π (monomial a c) = c • π (monomial a 1) := by
    intro a c
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  set V := Submodule.span ℂ ((S.image fun a => π (monomial a 1) : Finset _) :
    Set (gradedPiece w γ ⧸ K))
  have claim1 : ∀ c : m.syn, ∀ a, m.toSyn a = c → π (monomial a 1) ∈ V := by
    intro c
    induction c using WellFoundedLT.induction with | ind c ih
    intro a hac
    by_cases hw : Finsupp.weight w a = γ
    · by_cases ha : a ∈ U
      · obtain ⟨g, hgJ, hg0, hdeg⟩ := hU a ha
        have hsum : π g = ∑ b ∈ g.support, coeff b g • π (monomial b 1) := by
          conv_lhs => rw [← support_sum_monomial_coeff g]
          rw [map_sum]
          exact Finset.sum_congr rfl fun b _ => hπmon b _
        have hamem : a ∈ g.support := hdeg ▸ m.degree_mem_support hg0
        rw [hπJ g hgJ, ← Finset.add_sum_erase _ _ hamem] at hsum
        have hrest : (∑ b ∈ g.support.erase a, coeff b g • π (monomial b 1)) ∈ V := by
          refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
          obtain ⟨hba, hbsupp⟩ := Finset.mem_erase.mp hb
          refine ih (m.toSyn b) ?_ b rfl
          rw [← hac]
          have hle := m.le_degree hbsupp
          rw [hdeg] at hle
          exact lt_of_le_of_ne hle fun h => hba (m.toSyn.injective h)
        have hca : coeff a g ≠ 0 := by
          rw [← hdeg]; exact m.coeff_degree_ne_zero_iff.mpr hg0
        have : coeff a g • π (monomial a 1) =
            -(∑ b ∈ g.support.erase a, coeff b g • π (monomial b 1)) :=
          eq_neg_of_add_eq_zero_left hsum.symm
        have h2 : π (monomial a 1) =
            (coeff a g)⁻¹ • -(∑ b ∈ g.support.erase a, coeff b g • π (monomial b 1)) := by
          rw [← this, smul_smul, inv_mul_cancel₀ hca, one_smul]
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hrest)
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (hS a hw ha)))
    · have : comp (monomial a 1) = 0 := by
        ext1
        change weightedHomogeneousComponent w γ (monomial a 1) = 0
        ext d
        rw [coeff_weightedHomogeneousComponent, coeff_zero, coeff_monomial]
        split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 ▸ h1) hw
      change K.mkQ (comp (monomial a 1)) ∈ V
      rw [this, map_zero]
      exact V.zero_mem
  have claim2 : ∀ f, π f ∈ V := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | monomial a c => rw [hπmon]; exact V.smul_mem _ (claim1 _ a rfl)
    | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
  have hV : V = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨y, rfl⟩ := K.mkQ_surjective q
    have : comp y.1 = y := by
      ext1
      change weightedHomogeneousComponent w γ y.1 = y.1
      rw [weightedHomogeneousComponent_of_mem y.2, if_pos rfl]
    rw [← this]
    exact claim2 y.1
  calc hilb w J γ = Module.finrank ℂ V := by rw [hV, finrank_top]; rfl
    _ ≤ (S.image fun a => π (monomial a 1)).card := finrank_span_finset_le_card _
    _ ≤ S.card := Finset.card_image_le

open Classical in
/-- Counting: if every exponent with more than `d` entries `≥ k` lies in `U` (`k ≥ 1`), then at
most `2^|σ| k^|σ| (N + 1)^d` exponents with all entries `≤ N` lie outside `U`. -/
theorem card_filter_not_mem_le (d k N : ℕ) (hk : 1 ≤ k) (U : Set (σ →₀ ℕ))
    (hU : ∀ a, d < (Finset.univ.filter (fun m => k ≤ a m)).card → a ∈ U) :
    ((box N).filter (fun a => a ∉ U)).card ≤
      2 ^ Fintype.card σ * (k ^ Fintype.card σ * (N + 1) ^ d) := by
  classical
  let piece : Finset σ → Finset (σ →₀ ℕ) := fun S => (box N).filter (fun a => ∀ m ∉ S, a m < k)
  let 𝒮 := (Finset.univ : Finset σ).powerset.filter (fun S => S.card ≤ d)
  have hsub : (box N).filter (fun a => a ∉ U) ⊆ 𝒮.biUnion piece := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_biUnion]
    refine ⟨Finset.univ.filter (fun m => k ≤ a m), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), not_lt.mp fun h => ha.2 (hU a h)⟩
    · rw [Finset.mem_filter]
      refine ⟨ha.1, fun m hm => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
  have hpiece : ∀ S ∈ 𝒮, (piece S).card ≤ k ^ Fintype.card σ * (N + 1) ^ d := by
    intro S hS
    have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
    let t : σ → Finset ℕ := fun m => if m ∈ S then Finset.range (N + 1) else Finset.range k
    calc (piece S).card ≤ (Fintype.piFinset t).card := by
          refine Finset.card_le_card_of_injOn (fun a => ⇑a) ?_ ?_
          · intro a ha
            simp only [piece, Finset.mem_coe, Finset.mem_filter, mem_box] at ha
            rw [Finset.mem_coe, Fintype.mem_piFinset]
            intro m
            by_cases hm : m ∈ S
            · simp only [t, hm, if_true, Finset.mem_range]; have := ha.1 m; omega
            · simp only [t, hm, if_false, Finset.mem_range]; exact ha.2 m hm
          · intro a _ b _ hab
            exact DFunLike.coe_injective hab
      _ = ∏ m, (t m).card := Fintype.card_piFinset t
      _ ≤ ∏ m, (k * (if m ∈ S then N + 1 else 1)) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun m _ => ?_
          by_cases hm : m ∈ S
          · simp only [t, hm, if_true, Finset.card_range]; exact Nat.le_mul_of_pos_left _ hk
          · simp only [t, hm, if_false, Finset.card_range, mul_one]; exact le_rfl
      _ = k ^ Fintype.card σ * (N + 1) ^ S.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem,
            Finset.univ_inter, Finset.prod_const]
      _ ≤ k ^ Fintype.card σ * (N + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos N) hSd)
  have h𝒮 : 𝒮.card ≤ 2 ^ Fintype.card σ := by
    calc 𝒮.card ≤ (Finset.univ : Finset σ).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ Fintype.card σ := by rw [Finset.card_powerset, Finset.card_univ]
  calc ((box N).filter (fun a => a ∉ U)).card ≤ (𝒮.biUnion piece).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ 𝒮, (piece S).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ 𝒮, k ^ Fintype.card σ * (N + 1) ^ d := Finset.sum_le_sum hpiece
    _ = 𝒮.card * (k ^ Fintype.card σ * (N + 1) ^ d) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ Fintype.card σ * (k ^ Fintype.card σ * (N + 1) ^ d) := Nat.mul_le_mul_right _ h𝒮

/-- Counting: there are at least `(M + 1)^|T|` exponents supported in `T` with all entries
`≤ M`. -/
theorem pow_le_card_box (T : Finset σ) (M : ℕ) :
    (M + 1) ^ T.card ≤ ((box M).filter (fun a : σ →₀ ℕ => a.support ⊆ T)).card := by
  classical
  let t : σ → Finset ℕ := fun m => if m ∈ T then Finset.range (M + 1) else {0}
  calc (M + 1) ^ T.card = ∏ m, (t m).card := by
        rw [← Finset.prod_const, ← Finset.univ_inter T, ← Finset.prod_ite_mem]
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hm : m ∈ T <;> simp [t, hm]
    _ = (Fintype.piFinset t).card := (Fintype.card_piFinset t).symm
    _ ≤ _ := by
        refine Finset.card_le_card_of_injOn (fun f => Finsupp.equivFunOnFinite.symm f) ?_ ?_
        · intro f hf
          rw [Finset.mem_coe, Fintype.mem_piFinset] at hf
          simp only [Finset.mem_coe, Finset.mem_filter, mem_box]
          refine ⟨fun m => ?_, fun m hm => ?_⟩
          · have := hf m
            by_cases h : m ∈ T
            · simp only [t, h, if_true, Finset.mem_range] at this
              simp only [Finsupp.coe_equivFunOnFinite_symm]; omega
            · simp only [t, h, if_false, Finset.mem_singleton] at this
              simp [this]
          · by_contra h
            have := hf m
            simp only [t, h, if_false, Finset.mem_singleton] at this
            simp [this] at hm
        · intro f _ g _ hfg
          exact Finsupp.equivFunOnFinite.symm.injective hfg

/-- For `K ≥ 1` and `D ≥ d + 1`, the inequalities `(⌊N/K⌋ + 1)^D ≤ C (N + 1)^d` cannot hold for
every `N`: take `N = K t` with `t = C K^d`. -/
theorem arith_contra (K C d D : ℕ) (hK : 1 ≤ K) (hD : d + 1 ≤ D)
    (h : ∀ N, (N / K + 1) ^ D ≤ C * (N + 1) ^ d) : False := by
  set t := C * K ^ d
  have h1 := h (K * t)
  rw [Nat.mul_div_cancel_left t (by omega)] at h1
  have h2 : (K * t + 1) ^ d ≤ K ^ d * (t + 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) d
  have h3 : (t + 1) ^ (d + 1) ≤ (t + 1) ^ D := Nat.pow_le_pow_right (by omega) hD
  have h4 : (t + 1) ^ d * (t + 1) ≤ (t + 1) ^ d * t := by
    calc (t + 1) ^ d * (t + 1) = (t + 1) ^ (d + 1) := by ring
      _ ≤ (t + 1) ^ D := h3
      _ ≤ C * (K * t + 1) ^ d := h1
      _ ≤ C * (K ^ d * (t + 1) ^ d) := Nat.mul_le_mul_left _ h2
      _ = (t + 1) ^ d * t := by rw [show t = C * K ^ d from rfl]; ring
  have hpos : 0 < (t + 1) ^ d := by positivity
  have := Nat.le_of_mul_le_mul_left h4 hpos
  omega

/-- For `I ≠ ⊤`, `dim ℂ[σ]/I` is a natural number (`krullDim_le_card`). -/
theorem krullDim_eq_nat (I : Ideal (MvPolynomial σ ℂ)) (hI : I ≠ ⊤) :
    ∃ D : ℕ, krullDim I = D := by
  have h2 := krullDim_le_card I
  have : Nontrivial (MvPolynomial σ ℂ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have h0 : krullDim I ≠ ⊥ :=
    (WithBot.bot_lt_iff_ne_bot.mp ((WithBot.bot_lt_coe 0).trans_le
      ringKrullDim_nonneg_of_nontrivial))
  generalize krullDim I = x at h2 h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd rfl h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have : (⊤ : ℕ∞) ≤ Fintype.card σ := by exact_mod_cast h2
      exact absurd this (not_le.mpr (ENat.natCast_lt_top _))
    | coe D => exact ⟨D, rfl⟩

/-- A monomial order on `σ`: the lexicographic order for the linear order on `σ` transported
from `Fin |σ|`. -/
noncomputable def someMonomialOrder (σ : Type*) [Fintype σ] : MonomialOrder σ :=
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  MonomialOrder.lex

/-- For a positive grading `w`, a `w`-homogeneous ideal `J` and any ideal `I` with
`hilb w I = hilb w J`, `dim ℂ[σ]/I ≤ dim ℂ[σ]/J`. Only `J` needs to be homogeneous. -/
theorem krullDim_le_of_hilb_eq (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I J : Ideal (MvPolynomial σ ℂ)) (hJ : IsHomogeneousIdeal w J) (h : hilb w I = hilb w J) :
    krullDim I ≤ krullDim J := by
  classical
  obtain ⟨χ, hχ⟩ := hw
  by_cases hI : I = ⊤
  · subst hI
    rw [show krullDim (⊤ : Ideal (MvPolynomial σ ℂ)) = ⊥ from
      ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨D, hD⟩ := krullDim_eq_nat I hI
  obtain ⟨T, hDT, hT⟩ := exists_indep_of_le_krullDim I D hD.ge
  rw [hD]
  refine le_trans (b := (T.card : WithBot ℕ∞)) (by exact_mod_cast hDT) ?_
  let m := someMonomialOrder σ
  by_cases hJt : J = ⊤
  · exfalso
    subst hJt
    have h1 : 1 ≤ hilb w I 0 := by
      have := card_le_hilb χ w hχ I T hT 0 {0} (by simp)
      simpa using this
    have h2 : hilb w (⊤ : Ideal (MvPolynomial σ ℂ)) 0 ≤ (∅ : Finset (σ →₀ ℕ)).card :=
      hilb_le_card m w ⊤ (fun _ _ _ => Submodule.mem_top) Set.univ
        (fun a _ => ⟨monomial a 1, Submodule.mem_top, by simp, by simp [m.degree_monomial]⟩) 0
        ∅ (fun a _ ha => absurd (Set.mem_univ a) ha)
    rw [h] at h1
    simp at h2
    omega
  obtain ⟨d, hd⟩ := krullDim_eq_nat J hJt
  rw [hd]
  by_contra hlt
  have hlt' : d + 1 ≤ T.card := by
    have : ¬ (T.card ≤ d) := fun h' => hlt (by exact_mod_cast h')
    omega
  -- every `(d+1)`-subset of the variables meets `J` in a nonzero polynomial
  have hex : ∀ T' : Finset σ, T'.card = d + 1 →
      ∃ f, f ∈ J ∧ f ∈ supported ℂ (T' : Set σ) ∧ f ≠ 0 := by
    intro T' hT'
    by_contra hne
    have := card_le_krullDim_of_indep J T' (fun f hfJ hfT => by
      by_contra h0
      exact hne ⟨f, hfJ, hfT, h0⟩)
    rw [hd, hT'] at this
    norm_cast at this
    omega
  choose! f hfJ hfT hf0 using hex
  set k := 1 + ∑ T' : Finset σ, ∑ i, (m.degree (f T')) i with hkdef
  have hk : ∀ T' i, (m.degree (f T')) i < k := by
    intro T' i
    have h1 : (m.degree (f T')) i ≤ ∑ j, (m.degree (f T')) j :=
      Finset.single_le_sum (f := fun j => (m.degree (f T')) j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ j, (m.degree (f T')) j ≤ ∑ T'' : Finset σ, ∑ j, (m.degree (f T'')) j :=
      Finset.single_le_sum (f := fun T'' => ∑ j, (m.degree (f T'')) j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ T')
    omega
  -- the exponents divisible by a leading exponent of some `f T'`
  set U : Set (σ →₀ ℕ) := {a | ∃ T' : Finset σ, T'.card = d + 1 ∧ m.degree (f T') ≤ a}
  have hU1 : ∀ a ∈ U, ∃ g ∈ J, g ≠ 0 ∧ m.degree g = a := by
    rintro a ⟨T', hT', hle⟩
    have hmon : (monomial (a - m.degree (f T')) (1 : ℂ)) ≠ 0 := by simp
    refine ⟨monomial (a - m.degree (f T')) 1 * f T', J.mul_mem_left _ (hfJ T' hT'),
      mul_ne_zero hmon (hf0 T' hT'), ?_⟩
    rw [m.degree_mul hmon (hf0 T' hT'), m.degree_monomial, if_neg one_ne_zero,
      tsub_add_cancel_of_le hle]
  have hU2 : ∀ a, d < (Finset.univ.filter (fun i => k ≤ a i)).card → a ∈ U := by
    intro a ha
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ha)
    refine ⟨T', hT'card, fun i => ?_⟩
    by_cases hi : (m.degree (f T')) i = 0
    · rw [hi]; exact Nat.zero_le _
    · have hiv : i ∈ (f T').vars := (mem_vars_iff_mem_support i).mpr
        ⟨_, m.degree_mem_support (hf0 T' hT'card), Finsupp.mem_support_iff.mpr hi⟩
      have hiT : i ∈ T' := (mem_supported.mp (hfT T' hT'card)) hiv
      have := (Finset.mem_filter.mp (hT'sub hiT)).2
      exact ((hk T' i).trans_le this).le
  set C := 2 ^ Fintype.card σ * k ^ Fintype.card σ
  set Kχ := ∑ i, (χ (w i)).toNat with hKχdef
  have hKχint : (Kχ : ℤ) = ∑ i, χ (w i) := by
    rw [hKχdef, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hχ i).le
  have hKχ : 1 ≤ Kχ := by
    obtain ⟨i, -⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have : 1 ≤ (χ (w i)).toNat := by have := hχ i; omega
    exact this.trans (Finset.single_le_sum (f := fun i => (χ (w i)).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  -- the sum of `hilb` over the weights of `χ`-degree at most `N`, bounded on both sides
  have hbound : ∀ N, (N / Kχ + 1) ^ T.card ≤ C * (N + 1) ^ d := by
    intro N
    let E := (box N).filter (fun a : σ →₀ ℕ => χ (Finsupp.weight w a) ≤ N)
    let Γ := E.image (Finsupp.weight w)
    have hmemE : ∀ a, Finsupp.weight w a ∈ Γ → a ∈ E := by
      intro a ha
      obtain ⟨a₀, ha₀, hwa⟩ := Finset.mem_image.mp ha
      have hχa : χ (Finsupp.weight w a) ≤ N := by
        rw [← hwa]; exact (Finset.mem_filter.mp ha₀).2
      refine Finset.mem_filter.mpr ⟨mem_box.mpr fun i => ?_, hχa⟩
      have := le_chi_weight χ w hχ a i
      omega
    have hlow : (N / Kχ + 1) ^ T.card ≤ ∑ γ ∈ Γ, hilb w I γ := by
      let s := E.filter (fun a : σ →₀ ℕ => a.support ⊆ T)
      calc (N / Kχ + 1) ^ T.card
          ≤ ((box (N / Kχ)).filter (fun a : σ →₀ ℕ => a.support ⊆ T)).card :=
            pow_le_card_box T _
        _ ≤ s.card := by
            refine Finset.card_le_card fun a ha => ?_
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
            rw [mem_box] at ha1
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_box.mpr fun i =>
              (ha1 i).trans (Nat.div_le_self N Kχ), ?_⟩, ha2⟩
            rw [chi_weight]
            calc ∑ i, (a i : ℤ) * χ (w i) ≤ ∑ i, ((N / Kχ : ℕ) : ℤ) * χ (w i) :=
                  Finset.sum_le_sum fun i _ =>
                    mul_le_mul_of_nonneg_right (by exact_mod_cast ha1 i) (hχ i).le
              _ = ((N / Kχ * Kχ : ℕ) : ℤ) := by
                  rw [← Finset.mul_sum, ← hKχint]; push_cast; ring
              _ ≤ N := by exact_mod_cast Nat.div_mul_le_self N Kχ
        _ = ∑ γ ∈ Γ, (s.filter (fun a => Finsupp.weight w a = γ)).card :=
            Finset.card_eq_sum_card_fiberwise fun a ha =>
              Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
        _ ≤ ∑ γ ∈ Γ, hilb w I γ := Finset.sum_le_sum fun γ _ =>
            card_le_hilb χ w hχ I T hT γ _ fun a ha => by
              simp only [s, Finset.mem_filter] at ha
              exact ⟨ha.2, by exact_mod_cast ha.1.2⟩
    have hup : ∑ γ ∈ Γ, hilb w J γ ≤ C * (N + 1) ^ d := by
      let s := E.filter (fun a : σ →₀ ℕ => a ∉ U)
      calc ∑ γ ∈ Γ, hilb w J γ
          ≤ ∑ γ ∈ Γ, (s.filter (fun a => Finsupp.weight w a = γ)).card :=
            Finset.sum_le_sum fun γ hγ => hilb_le_card m w J hJ U hU1 γ _ fun a ha haU => by
              simp only [s, Finset.mem_filter]
              exact ⟨⟨hmemE a (ha ▸ hγ), haU⟩, ha⟩
        _ = s.card := (Finset.card_eq_sum_card_fiberwise fun a ha =>
              Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1).symm
        _ ≤ ((box N).filter (fun a => a ∉ U)).card := by
            refine Finset.card_le_card fun a ha => ?_
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha1).1, ha2⟩
        _ ≤ C * (N + 1) ^ d := by
            have := card_filter_not_mem_le d k N (by omega) U hU2
            rw [mul_assoc]
            convert this
    rw [h] at hlow
    exact hlow.trans hup
  exact arith_contra Kχ C d T.card hKχ hlt' hbound

end Hilb

end KrullAux

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- **Two homogeneous ideals with the same Hilbert function have the same dimension.** For a
positive grading `w` and `w`-homogeneous ideals `I`, `J` of `ℂ[σ]` with `hilb w I = hilb w J`,
`dim ℂ[σ]/I = dim ℂ[σ]/J`. Both inequalities are `KrullAux.krullDim_le_of_hilb_eq`, which uses the
homogeneity of the ideal on the right-hand side. -/
theorem krullDim_eq_of_hilb_eq (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I J : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hJ : IsHomogeneousIdeal w J)
    (h : hilb w I = hilb w J) : krullDim I = krullDim J :=
  le_antisymm (KrullAux.krullDim_le_of_hilb_eq w hw I J hJ h)
    (KrullAux.krullDim_le_of_hilb_eq w hw J I hI h.symm)

end Geo
