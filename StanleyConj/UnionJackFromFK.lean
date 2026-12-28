import StanleyConj.UnionFKTheorem
import StanleyConj.UnionDimLowerBound
import StanleyConj.MacStanleyC1
import StanleyConj.UnionGrojnowskiProofs
import StanleyConj.GeoMultidegreeProofs
import StacksFrontier.RingTheory.HilbertSamuel.DimensionTheorem

/-!
# The Jack equality as a limit of Claim K

Let `T = (μ, ν; λ)` be a triple with `N = |λ| = |μ| + |ν|`, let `TC_T` be the tangent cone of the
union correspondence at `I_T` and `V_T` the tangent space of the chart (`UnionChart.lean`). This
file proves `UnionJack`, the equality `[TC_T] = (-1)^N g_T [V_T]` at `ε₁ = α`, `ε₂ = -1`, where
`g_T` is the integral Jack pairing (`unionJack_from_fk`). It is the limit of Claim K
(`unionMacAll`, `UnionFKTheorem.lean`) at `q = 1 + α ε`, `t = 1 + ε` as `ε → 0`. Statement F
(`StatementF`) follows (`statementF_from_fk`).

Sections 1 to 3 use no `sorry`. The two theorems of Section 4 use two admitted results, both through
`unionMacAll`: Theorems 1 and 2 of Haiman (`Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`haiman2001_theorem_2_monomial_fibre`).

## Proof outline

1. **The lowest moment** (`codim_moment_eq`). Let `I` be a proper homogeneous ideal of `ℂ[σ]` of
   codimension `c`, for a positive grading. The moments of its `K`-polynomial of degree below `c`
   vanish, and the moment of degree `c` is nonzero and equals `(-1)^c c!` times the multidegree
   of `I`. The proof is in `GeoMultidegreeProofs.lean`.
2. **The dimension of the tangent cone** (`krullDim_tangentCone_unionIdeal`). If `I_T` is on the
   union correspondence, then `TC_T` has dimension `2N`.
   * The local ring `R` of the correspondence at `I_T` has dimension `2N`. The lower bound is
     `UnionDim.unionDimLowerBound_proved`. The upper bound is
     `Isospectral.ringKrullDim_tripleChartCycleAddition_le`.
   * The length of `R / 𝔪^(n+1)` is the sum of the Hilbert function of the tangent cone in degrees
     at most `n` (`FilteredTrace.trace_polynomial_jet`). For large `n` the length is a polynomial
     in `n` of degree `dim R` (Stacks Project, Tag 00KQ, proved in Axiom Math Stacks as
     `IsLocalRing.ringKrullDim_eq_tfae`). The sum is bounded above and below by multiples of `n^D`,
     where `D` is the dimension of the tangent cone (`hilb_prefix_bounds`). Hence `D = dim R`
     (`krullDim_tangentCone_eq_locQuot`).
3. **The limit of a `K`-polynomial** (`kEval_limit`). The character `a ε₁ + b ε₂` takes the value
   `(1 + α ε)^a (1 + ε)^(-b)`. The coefficient of `ε^k` in it is a polynomial of degree `k` in `a`
   and `b` with leading part `(α a - b)^k / k!`. If the moments of `F` of degree below `c` vanish,
   the value of `F` is therefore `ε^c` times a power series whose constant term is the moment of
   degree `c` at `ε₁ = α`, `ε₂ = -1`, divided by `c!`.
4. **Comparison** (`unionJack_from_fk`). Let `c` be the codimension of `V_T` in the chart space, so
   that `TC_T` has codimension `c + 2N`.
   * On the union correspondence, both sides of Claim K are `ε^(c + 2N)` times power series. The
     Macdonald coefficient is `ε^(2N)` times a series with constant term `g_T`
     (`JackLimit.macPair_limit`), and the monomial in Claim K has constant term `1`. Comparing
     constant terms gives the equality.
   * Off the union correspondence, `TC_T` is empty, so `[TC_T] = 0`. Claim K gives `G_T = 0`, and
     hence `g_T = 0`.
-/

open MvPolynomial SymFun Geo

namespace UnionCorr

namespace JackFromFK

noncomputable section

/-! ## Section 1: The lowest nonzero moment -/

section CodimMoment

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- Let `w` be a positive grading and `I` a proper homogeneous ideal of `ℂ[σ]` with
`c + krullDim I = |σ|`. The moments of `kPoly w I` of degree below `c` vanish, the moment of degree
`c` is nonzero, and `mdeg w I = ((-1)^c / c!) • kMoment w I c`. This is
`Geo.MultidegreeProofs.codim_moment_and_positivity` with the codimension given by `c`. -/
theorem codim_moment_eq (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤)
    (c : ℕ) (hc : (c : WithBot ℕ∞) + krullDim I = Fintype.card σ) :
    (∀ k < c, kMoment w I k = 0) ∧
    kMoment w I c ≠ 0 ∧
    mdeg w I = ((-1 : ℚ) ^ c / (c.factorial : ℚ)) • kMoment w I c := by
  obtain ⟨hzero, hne0, hmdeg, -⟩ := MultidegreeProofs.codim_moment_and_positivity w hw I hI hne
  rw [MultidegreeProofs.codim_eq_of_add_eq I hne c hc] at hzero hne0 hmdeg
  exact ⟨hzero, hne0, hmdeg⟩

end CodimMoment

/-! ## Section 2: The dimension of the tangent cone -/

section TangentConeKrullDim

universe u

open scoped TensorProduct

set_option maxSynthPendingDepth 6

/-- Let `R` be a local `ℂ`-algebra with a `ℂ`-algebra map `ε : R → ℂ` whose kernel is the maximal
ideal. An `R`-module `M` of finite dimension over `ℂ` has length `dim_ℂ M`. The proof is by
induction on the dimension, removing a simple submodule, which has dimension one. -/
theorem length_eq_finrank_of_residue_C {R : Type*} {M : Type u} [CommRing R] [IsLocalRing R]
    [Algebra ℂ R] (ε : R →ₐ[ℂ] ℂ) (hker : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R)
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [Module.Finite ℂ M] :
    Module.length R M = (Module.finrank ℂ M : ℕ∞) := by
  classical
  have hstrong : ∀ d : ℕ, ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module ℂ N]
      [IsScalarTower ℂ R N] [Module.Finite ℂ N],
      Module.finrank ℂ N = d → Module.length R N = (d : ℕ∞) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro N _ _ _ _ _ hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have : Subsingleton N := Module.finrank_zero_iff.mp hd
        simp
      · have htop_dim : Module.finrank ℂ (⊤ : Submodule R N) = d := by
          rw [← hd]
          exact ((Submodule.topEquiv (R := R) (M := N)).restrictScalars ℂ).finrank_eq
        have hne : ∃ n : ℕ, 0 < n ∧ ∃ P : Submodule R N, Module.finrank ℂ P = n :=
          ⟨d, hdpos, ⊤, htop_dim⟩
        let n₀ := Nat.find hne
        obtain ⟨hn₀pos, P, hP⟩ := Nat.find_spec hne
        have hP_nt : Nontrivial P := Module.nontrivial_of_finrank_pos (hP ▸ hn₀pos)
        have hP_simple_ord : IsSimpleOrder (Submodule R P) := by
          refine ⟨fun Q => ?_⟩
          by_cases hQb : Q = ⊥
          · exact Or.inl hQb
          · right
            let Q' : Submodule R N := Q.map P.subtype
            have : Module.Finite ℂ P :=
              FiniteDimensional.finiteDimensional_submodule (P.restrictScalars ℂ)
            have : Module.Finite ℂ Q :=
              FiniteDimensional.finiteDimensional_submodule (Q.restrictScalars ℂ)
            have hQ'_fin : Module.finrank ℂ Q' = Module.finrank ℂ Q := by
              let eQ : (Q.restrictScalars ℂ) ≃ₗ[ℂ]
                  ((Q.restrictScalars ℂ).map (P.subtype.restrictScalars ℂ)) :=
                Submodule.equivMapOfInjective (P.subtype.restrictScalars ℂ) Subtype.val_injective _
              exact eQ.finrank_eq.symm
            have hQ'_pos : 0 < Module.finrank ℂ Q' := by
              rw [hQ'_fin]
              have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hQb
              exact Module.finrank_pos
            have hQ'_le : Module.finrank ℂ Q' ≤ Module.finrank ℂ P :=
              Submodule.finrank_mono (by
                show Q'.restrictScalars ℂ ≤ P.restrictScalars ℂ
                intro x hx
                obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
                exact y.2)
            have hQ'_ge : n₀ ≤ Module.finrank ℂ Q' :=
              Nat.find_min' hne ⟨hQ'_pos, Q', rfl⟩
            have hQ_eq : Module.finrank ℂ Q = Module.finrank ℂ P := by omega
            have hQ_top_C : Q.restrictScalars ℂ = ⊤ :=
              Submodule.eq_top_of_finrank_eq hQ_eq
            exact Submodule.ext fun x => ⟨fun _ => trivial, fun _ => by
              have : x ∈ Q.restrictScalars ℂ := hQ_top_C ▸ trivial
              exact this⟩
        have hP_simple : IsSimpleModule R P := { toIsSimpleOrder := hP_simple_ord }
        have hP_dim1 : Module.finrank ℂ P = 1 := by
          obtain ⟨x, hx0⟩ := exists_ne (0 : P)
          let f : R →ₗ[R] P := LinearMap.toSpanSingleton R P x
          have hfr : LinearMap.range f = ⊤ := by
            rcases hP_simple.eq_bot_or_eq_top (LinearMap.range f) with hb | ht
            · exfalso
              have hxmem : x ∈ LinearMap.range f := ⟨1, by simp [f]⟩
              rw [hb, Submodule.mem_bot] at hxmem
              exact hx0 hxmem
            · exact ht
          have hfsurj : Function.Surjective f := LinearMap.range_eq_top.mp hfr
          let e₁ : (R ⧸ LinearMap.ker f) ≃ₗ[R] P := f.quotKerEquivOfSurjective hfsurj
          let K : Ideal R := LinearMap.ker f
          have hker_max : K.IsMaximal := by
            rw [Ideal.isMaximal_iff]
            refine ⟨fun h1 => hx0 (by
              have : f 1 = 0 := h1
              simpa [f] using this), fun I r hKI hrK hrI => ?_⟩
            have hmap_ne : Submodule.map f I ≠ ⊥ := by
              intro hbot
              have : f r ∈ Submodule.map f I := ⟨r, hrI, rfl⟩
              rw [hbot, Submodule.mem_bot] at this
              exact hrK this
            have hmap_top : Submodule.map f I = ⊤ :=
              (hP_simple.eq_bot_or_eq_top (Submodule.map f I)).resolve_left hmap_ne
            have hx_in : x ∈ Submodule.map f I := by rw [hmap_top]; trivial
            obtain ⟨s, hsI, hsf⟩ := hx_in
            have hsub : 1 - s ∈ K := by
              show f (1 - s) = 0
              rw [map_sub, hsf]
              simp [f]
            have : (1 - s) + s ∈ I := I.add_mem (hKI hsub) hsI
            simpa using this
          have hker_eq : K = IsLocalRing.maximalIdeal R :=
            IsLocalRing.eq_maximalIdeal hker_max
          have heps_surj : Function.Surjective ε := fun c => ⟨algebraMap ℂ R c, ε.commutes c⟩
          let e₂ : (R ⧸ RingHom.ker ε.toRingHom) ≃ₐ[ℂ] ℂ :=
            Ideal.quotientKerAlgEquivOfSurjective heps_surj
          let e₃ : (R ⧸ K) ≃ₗ[ℂ] (R ⧸ RingHom.ker ε.toRingHom) :=
            (Ideal.quotientEquivAlgOfEq ℂ (hker_eq.trans hker.symm)).toLinearEquiv
          let e : P ≃ₗ[ℂ] ℂ := (e₁.restrictScalars ℂ).symm.trans (e₃.trans e₂.toLinearEquiv)
          rw [e.finrank_eq, Module.finrank_self]
        have hlenP : Module.length R P = 1 := Module.length_eq_one_iff.mpr hP_simple
        have hdim_sum : Module.finrank ℂ (N ⧸ P) + Module.finrank ℂ P = Module.finrank ℂ N :=
          Submodule.finrank_quotient_add_finrank (P.restrictScalars ℂ)
        have hdimQ : Module.finrank ℂ (N ⧸ P) = d - 1 := by omega
        have hlenQ : Module.length R (N ⧸ P) = ((d - 1 : ℕ) : ℕ∞) :=
          ih (d - 1) (by omega) (N ⧸ P) hdimQ
        have hexact : Function.Exact P.subtype P.mkQ :=
          LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
        have hlenN := Module.length_eq_add_of_exact P.subtype P.mkQ
          Subtype.val_injective (Submodule.mkQ_surjective P) hexact
        rw [hlenN, hlenP, hlenQ]
        norm_cast
        omega
  exact hstrong (Module.finrank ℂ M) M rfl

/-- Let `χ` be a functional that is positive on the weights `w i`, and let `I` be a homogeneous
ideal of `ℂ[σ]` of dimension `D`. Let `F n` be the sum of the Hilbert function of `ℂ[σ]/I` over the
weights `γ` of monomials with `χ γ ≤ n`. There is a constant `C` such that
`(⌊n / Kχ⌋ + 1)^D ≤ F n ≤ C (n + 1)^D` for all `n`, where `Kχ = max 1 (∑ i, χ (w i))`. The lower
bound counts monomials in a set of at least `D` variables that is independent modulo `I`. The upper
bound counts the monomials that are not multiples of certain leading monomials of elements of `I`.
-/
theorem hilb_prefix_bounds {σ G : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq G]
    (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ i, 0 < χ (w i))
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (_hne : I ≠ ⊤)
    (D : ℕ) (hD : krullDim I = (D : WithBot ℕ∞)) :
    let Kχ := max 1 (∑ i : σ, (χ (w i)).toNat)
    ∃ C : ℕ, ∀ n : ℕ,
      (n / Kχ + 1) ^ D ≤
        ∑ γ ∈ ((KrullAux.box n).filter (fun a : σ →₀ ℕ => χ (Finsupp.weight w a) ≤ n)).image
          (Finsupp.weight w), hilb w I γ ∧
      ∑ γ ∈ ((KrullAux.box n).filter (fun a : σ →₀ ℕ => χ (Finsupp.weight w a) ≤ n)).image
          (Finsupp.weight w), hilb w I γ ≤ C * (n + 1) ^ D := by
  classical
  intro Kχ
  have hKχ_ge : ∑ i : σ, (χ (w i)).toNat ≤ Kχ := le_max_right _ _
  have hKχint : ((∑ i : σ, (χ (w i)).toNat : ℕ) : ℤ) = ∑ i : σ, χ (w i) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hχ i).le
  have hD_le : (D : WithBot ℕ∞) ≤ krullDim I := hD.ge
  obtain ⟨T, hTcard, hT⟩ := KrullAux.exists_indep_of_le_krullDim I D hD_le
  let m := KrullAux.someMonomialOrder σ
  have hex : ∀ T' : Finset σ, T'.card = D + 1 →
      ∃ f ∈ I, f ∈ supported ℂ (T' : Set σ) ∧ f ≠ 0 := by
    intro T' hT'
    by_contra h
    push Not at h
    have hind : ∀ f ∈ I, f ∈ supported ℂ (T' : Set σ) → f = 0 := fun f hfI hfT =>
      h f hfI hfT
    have hle := KrullAux.card_le_krullDim_of_indep I T' hind
    rw [hT', hD] at hle
    norm_cast at hle
    omega
  choose! f hfI hfT hf0 using hex
  set k := 1 + ∑ T' : Finset σ, ∑ i, (m.degree (f T')) i
  have hk : ∀ T' i, (m.degree (f T')) i < k := fun T' i => by
    have h1 : (m.degree (f T')) i ≤ ∑ j, (m.degree (f T')) j :=
      Finset.single_le_sum (f := fun j => (m.degree (f T')) j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ j, (m.degree (f T')) j ≤ ∑ T'' : Finset σ, ∑ j, (m.degree (f T'')) j :=
      Finset.single_le_sum (f := fun T'' => ∑ j, (m.degree (f T'')) j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ T')
    omega
  set U : Set (σ →₀ ℕ) := {a | ∃ T' : Finset σ, T'.card = D + 1 ∧ m.degree (f T') ≤ a}
  have hU1 : ∀ a ∈ U, ∃ g ∈ I, g ≠ 0 ∧ m.degree g = a := by
    rintro a ⟨T', hT', hle⟩
    have hmon : (monomial (a - m.degree (f T')) (1 : ℂ)) ≠ 0 := by simp
    refine ⟨monomial (a - m.degree (f T')) 1 * f T', I.mul_mem_left _ (hfI T' hT'),
      mul_ne_zero hmon (hf0 T' hT'), ?_⟩
    rw [m.degree_mul hmon (hf0 T' hT'), m.degree_monomial, ite_eq_right one_ne_zero,
      tsub_add_cancel_of_le hle]
  have hU2 : ∀ a, D < (Finset.univ.filter (fun i => k ≤ a i)).card → a ∈ U := by
    intro a ha
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ha)
    refine ⟨T', hT'card, fun i => ?_⟩
    by_cases hi : (m.degree (f T')) i = 0
    · rw [hi]; exact Nat.zero_le _
    · have hiv : i ∈ (f T').vars := (mem_vars_iff_mem_support i).mpr
        ⟨_, m.degree_mem_support (hf0 T' hT'card), Finsupp.mem_support_iff.mpr hi⟩
      have hiT : i ∈ T' := (mem_supported.mp (hfT T' hT'card)) hiv
      exact ((hk T' i).trans_le (Finset.mem_filter.mp (hT'sub hiT)).2).le
  refine ⟨2 ^ Fintype.card σ * k ^ Fintype.card σ, fun n => ?_⟩
  let E := (KrullAux.box n).filter (fun a : σ →₀ ℕ => χ (Finsupp.weight w a) ≤ n)
  let Γ := E.image (Finsupp.weight w)
  have hmemE : ∀ a, Finsupp.weight w a ∈ Γ → a ∈ E := by
    intro a ha
    obtain ⟨a₀, ha₀, hwa⟩ := Finset.mem_image.mp ha
    have hχa : χ (Finsupp.weight w a) ≤ n := by rw [← hwa]; exact (Finset.mem_filter.mp ha₀).2
    refine Finset.mem_filter.mpr ⟨KrullAux.mem_box.mpr fun i => ?_, hχa⟩
    have := KrullAux.le_chi_weight χ w hχ a i
    omega
  constructor
  · let s := E.filter (fun a : σ →₀ ℕ => a.support ⊆ T)
    calc (n / Kχ + 1) ^ D
        ≤ (n / Kχ + 1) ^ T.card := Nat.pow_le_pow_right (Nat.succ_pos _) hTcard
      _ ≤ ((KrullAux.box (n / Kχ)).filter (fun a : σ →₀ ℕ => a.support ⊆ T)).card :=
          KrullAux.pow_le_card_box T _
      _ ≤ s.card := by
          refine Finset.card_le_card fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
          rw [KrullAux.mem_box] at ha1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨KrullAux.mem_box.mpr fun i =>
            (ha1 i).trans (Nat.div_le_self n Kχ), ?_⟩, ha2⟩
          rw [KrullAux.chi_weight]
          calc ∑ i, (a i : ℤ) * χ (w i)
              ≤ ∑ i, ((n / Kχ : ℕ) : ℤ) * χ (w i) :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right (by exact_mod_cast ha1 i) (hχ i).le
            _ = ((n / Kχ * ∑ i : σ, (χ (w i)).toNat : ℕ) : ℤ) := by
                rw [← Finset.mul_sum, ← hKχint]; push_cast; ring
            _ ≤ ((n / Kχ * Kχ : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_left _ hKχ_ge
            _ ≤ n := by exact_mod_cast Nat.div_mul_le_self n Kχ
      _ = ∑ γ ∈ Γ, (s.filter (fun a => Finsupp.weight w a = γ)).card :=
          Finset.card_eq_sum_card_fiberwise fun a ha =>
            Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1
      _ ≤ ∑ γ ∈ Γ, hilb w I γ := Finset.sum_le_sum fun γ _ =>
          KrullAux.card_le_hilb χ w hχ I T hT γ _ fun a ha => by
            simp only [s, Finset.mem_filter] at ha
            exact ⟨ha.2, ha.1.2⟩
  · let s := E.filter (fun a : σ →₀ ℕ => a ∉ U)
    calc ∑ γ ∈ Γ, hilb w I γ
        ≤ ∑ γ ∈ Γ, (s.filter (fun a => Finsupp.weight w a = γ)).card :=
          Finset.sum_le_sum fun γ hγ => KrullAux.hilb_le_card m w I hI U hU1 γ _ fun a ha haU => by
            simp only [s, Finset.mem_filter]
            exact ⟨⟨hmemE a (ha ▸ hγ), haU⟩, ha⟩
      _ = s.card := (Finset.card_eq_sum_card_fiberwise fun a ha =>
            Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1).symm
      _ ≤ ((KrullAux.box n).filter (fun a => a ∉ U)).card :=
          Finset.card_le_card fun a ha =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
              (Finset.mem_filter.mp ha).2⟩
      _ ≤ 2 ^ Fintype.card σ * k ^ Fintype.card σ * (n + 1) ^ D := by
          have := KrullAux.card_filter_not_mem_le D k n (by omega) U hU2
          rw [mul_assoc]
          convert this

/-- For integers `a_0, …, a_d` there is a constant `C` with
`∑_{i ≤ d} (n choose i) a_i ≤ C (n + 1)^d` for all `n`. -/
private theorem binomial_poly_upper_bound (d : ℕ) (a : ℕ → ℤ) :
    ∃ C : ℕ, ∀ n : ℕ,
      ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i ≤ ((C * (n + 1) ^ d : ℕ) : ℤ) := by
  refine ⟨∑ i ∈ Finset.range (d + 1), (a i).natAbs, fun n => ?_⟩
  calc ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i
      ≤ ∑ i ∈ Finset.range (d + 1), ((n + 1) ^ d : ℤ) * ((a i).natAbs : ℤ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : n.choose i ≤ (n + 1) ^ d := by
          have h1 : n.choose i ≤ n ^ i := by
            calc n.choose i ≤ n.choose i * i.factorial :=
                  Nat.le_mul_of_pos_right _ (Nat.factorial_pos i)
              _ = n.descFactorial i := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
              _ ≤ n ^ i := Nat.descFactorial_le_pow n i
          calc n.choose i ≤ n ^ i := h1
            _ ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
            _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hid
        calc (n.choose i : ℤ) * a i
            ≤ (n.choose i : ℤ) * ((a i).natAbs : ℤ) :=
              mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (by simp)) (Nat.cast_nonneg _)
          _ ≤ ((n + 1) ^ d : ℤ) * ((a i).natAbs : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)
    _ = ((n + 1) ^ d : ℤ) * ∑ i ∈ Finset.range (d + 1), ((a i).natAbs : ℤ) := by
        rw [← Finset.mul_sum]
    _ = (((∑ i ∈ Finset.range (d + 1), (a i).natAbs) * (n + 1) ^ d : ℕ) : ℤ) := by
        push_cast; ring

/-- Suppose that `F : ℕ → ℕ` satisfies `F n = ∑_{i ≤ d} (n choose i) a_i` for all large `n`, with
`a_d ≠ 0`. Then `n^d ≤ 2 d! F(n) + 1` for all large `n`. The proof first shows `a_d > 0`, since `F`
is nonnegative. -/
private theorem binomial_poly_lower_bound {d : ℕ} {a : ℕ → ℤ} (had : a d ≠ 0)
    {F : ℕ → ℕ} {N₀ : ℕ}
    (hF : ∀ n ≥ N₀, (F n : ℤ) = ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, n ^ d ≤ 2 * d.factorial * F n + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact ⟨0, fun _ _ => by simp⟩
  · -- Lower terms sum is bounded by `B * (n + 1)^(d - 1)`.
    let B : ℕ := ∑ i ∈ Finset.range d, (a i).natAbs
    have hlow_abs : ∀ n : ℕ,
        |∑ i ∈ Finset.range d, (n.choose i : ℤ) * a i| ≤ ((B * (n + 1) ^ (d - 1) : ℕ) : ℤ) := by
      intro n
      calc |∑ i ∈ Finset.range d, (n.choose i : ℤ) * a i|
          ≤ ∑ i ∈ Finset.range d, |(n.choose i : ℤ) * a i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, ((n + 1) ^ (d - 1) : ℤ) * ((a i).natAbs : ℤ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
            have hch : n.choose i ≤ (n + 1) ^ (d - 1) := by
              have h1 : n.choose i ≤ n ^ i := by
                calc n.choose i ≤ n.choose i * i.factorial :=
                      Nat.le_mul_of_pos_right _ (Nat.factorial_pos i)
                  _ = n.descFactorial i := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
                  _ ≤ n ^ i := Nat.descFactorial_le_pow n i
              exact h1.trans ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
                (Nat.pow_le_pow_right (Nat.succ_pos n) hid))
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Int.abs_eq_natAbs]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)
        _ = ((B * (n + 1) ^ (d - 1) : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]
            simp only [B, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
            ring
    -- First show `n^d ≤ 2 * d! * (n.choose d)` for large `n`.
    have hchoose_lb : ∀ n ≥ 2 * d * d, n ^ d ≤ 2 * d.factorial * n.choose d := by
      intro n hn
      have hdesc : n.choose d * d.factorial = n.descFactorial d := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have h1 : (n - d) ^ d ≤ n.descFactorial d := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (n - d) ^ d = ∏ _i ∈ Finset.range d, (n - d) := by simp
          _ ≤ ∏ i ∈ Finset.range d, (n - i) :=
              Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
                Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_range.mp hi)) n
      have hbern : ∀ k : ℕ, n ^ k ≤ (n - d) ^ k + k * d * n ^ (k - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp; omega
          · have hnd : n = (n - d) + d := (Nat.sub_add_cancel (by nlinarith)).symm
            calc n ^ (k + 1) = n ^ k * (n - d) + n ^ k * d := by
                  rw [pow_succ]; nth_rw 2 [hnd]; rw [mul_add]
              _ ≤ ((n - d) ^ k + k * d * n ^ (k - 1)) * (n - d) + n ^ k * d := by gcongr
              _ ≤ (n - d) ^ (k + 1) + k * d * n ^ (k - 1) * n + n ^ k * d := by
                  have hle : n - d ≤ n := Nat.sub_le n d
                  have := Nat.mul_le_mul_left (k * d * n ^ (k - 1)) hle
                  rw [add_mul, ← pow_succ]; omega
              _ = (n - d) ^ (k + 1) + (k + 1) * d * n ^ k := by
                  have hnk : n ^ (k - 1) * n = n ^ k := by
                    rw [← pow_succ, Nat.sub_add_cancel hkpos]
                  calc (n - d) ^ (k + 1) + k * d * n ^ (k - 1) * n + n ^ k * d
                      = (n - d) ^ (k + 1) + k * d * (n ^ (k - 1) * n) + n ^ k * d := by ring
                    _ = (n - d) ^ (k + 1) + k * d * n ^ k + n ^ k * d := by rw [hnk]
                    _ = (n - d) ^ (k + 1) + (k + 1) * d * n ^ k := by ring
      have h2 : n ^ d ≤ 2 * (n - d) ^ d := by
        have hb := hbern d
        have hdd : 2 * (d * d * n ^ (d - 1)) ≤ n ^ d := by
          have : 2 * (d * d) * n ^ (d - 1) ≤ n * n ^ (d - 1) :=
            Nat.mul_le_mul_right _ (by linarith)
          rwa [← pow_succ', Nat.sub_add_cancel hdpos, mul_assoc] at this
        omega
      calc n ^ d ≤ 2 * (n - d) ^ d := h2
        _ ≤ 2 * n.descFactorial d := Nat.mul_le_mul_left 2 h1
        _ = 2 * d.factorial * n.choose d := by rw [← hdesc]; ring
    have had_pos : 0 < a d := by
      by_contra hle
      push Not at hle
      have had_le : a d ≤ -1 := by omega
      let N := max (max N₀ (2 * d * d)) (4 * d.factorial * B * 2 ^ d + 1)
      have hN1 : N ≥ N₀ := (le_max_left _ _).trans (le_max_left _ _)
      have hN2 : N ≥ 2 * d * d := (le_max_right _ _).trans (le_max_left _ _)
      have hN3 : N ≥ 4 * d.factorial * B * 2 ^ d + 1 := le_max_right _ _
      have hFn := hF N hN1
      rw [Finset.sum_range_succ] at hFn
      have htop : (N.choose d : ℤ) * a d ≤ -(N.choose d : ℤ) := by
        nlinarith [Nat.cast_nonneg (α := ℤ) (N.choose d)]
      have hlow := (abs_le.mp (hlow_abs N)).2
      have hch := hchoose_lb N hN2
      have hNpos : 0 < N := by omega
      have hpow : (N + 1) ^ (d - 1) ≤ 2 ^ d * N ^ (d - 1) := by
        calc (N + 1) ^ (d - 1) ≤ (2 * N) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
          _ = 2 ^ (d - 1) * N ^ (d - 1) := mul_pow 2 N (d - 1)
          _ ≤ 2 ^ d * N ^ (d - 1) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le d 1))
      have hdom : B * (N + 1) ^ (d - 1) < N.choose d := by
        have hmul1 : 2 * d.factorial * (B * (N + 1) ^ (d - 1)) < N ^ d := by
          calc 2 * d.factorial * (B * (N + 1) ^ (d - 1))
              ≤ 2 * d.factorial * (B * (2 ^ d * N ^ (d - 1))) := by gcongr
            _ = (2 * d.factorial * B * 2 ^ d) * N ^ (d - 1) := by ring
            _ < N * N ^ (d - 1) := by
                have hltN : 2 * d.factorial * B * 2 ^ d < N := by
                  have h4 : 2 * d.factorial * B * 2 ^ d ≤ 4 * d.factorial * B * 2 ^ d := by
                    have : 2 * (d.factorial * B * 2 ^ d) ≤ 4 * (d.factorial * B * 2 ^ d) :=
                      Nat.mul_le_mul_right _ (by omega)
                    linarith
                  omega
                exact Nat.mul_lt_mul_of_pos_right hltN (Nat.pow_pos hNpos)
            _ = N ^ d := by rw [← pow_succ', Nat.sub_add_cancel hdpos]
        have hfacpos : 0 < 2 * d.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos d)
        nlinarith
      have : (F N : ℤ) < 0 := by omega
      omega
    let N₁ := max (max N₀ (4 * d * d)) (8 * d.factorial * B * 2 ^ d + 1)
    refine ⟨N₁, fun n hn => ?_⟩
    have hn0 : n ≥ N₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn1 : n ≥ 4 * d * d := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn2 : n ≥ 8 * d.factorial * B * 2 ^ d + 1 := (le_max_right _ _).trans hn
    have hFn := hF n hn0
    rw [Finset.sum_range_succ] at hFn
    have hlow := (abs_le.mp (hlow_abs n)).1
    have htop : (n.choose d : ℤ) ≤ (n.choose d : ℤ) * a d := by
      nlinarith [Nat.cast_nonneg (α := ℤ) (n.choose d)]
    have hdesc : n.choose d * d.factorial = n.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h1 : (n - d) ^ d ≤ n.descFactorial d := by
      rw [Nat.descFactorial_eq_prod_range]
      calc (n - d) ^ d = ∏ _i ∈ Finset.range d, (n - d) := by simp
        _ ≤ ∏ i ∈ Finset.range d, (n - i) :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
              Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_range.mp hi)) n
    have hbern : ∀ k : ℕ, n ^ k ≤ (n - d) ^ k + k * d * n ^ (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp; omega
        · have hnd : n = (n - d) + d := (Nat.sub_add_cancel (by nlinarith)).symm
          calc n ^ (k + 1) = n ^ k * (n - d) + n ^ k * d := by
                rw [pow_succ]; nth_rw 2 [hnd]; rw [mul_add]
            _ ≤ ((n - d) ^ k + k * d * n ^ (k - 1)) * (n - d) + n ^ k * d := by gcongr
            _ ≤ (n - d) ^ (k + 1) + k * d * n ^ (k - 1) * n + n ^ k * d := by
                have hle : n - d ≤ n := Nat.sub_le n d
                have := Nat.mul_le_mul_left (k * d * n ^ (k - 1)) hle
                rw [add_mul, ← pow_succ]; omega
            _ = (n - d) ^ (k + 1) + (k + 1) * d * n ^ k := by
                have hnk : n ^ (k - 1) * n = n ^ k := by
                  rw [← pow_succ, Nat.sub_add_cancel hkpos]
                calc (n - d) ^ (k + 1) + k * d * n ^ (k - 1) * n + n ^ k * d
                    = (n - d) ^ (k + 1) + k * d * (n ^ (k - 1) * n) + n ^ k * d := by ring
                  _ = (n - d) ^ (k + 1) + k * d * n ^ k + n ^ k * d := by rw [hnk]
                  _ = (n - d) ^ (k + 1) + (k + 1) * d * n ^ k := by ring
    have h3 : 3 * n ^ d ≤ 4 * d.factorial * n.choose d := by
      have hb := hbern d
      have hdd : 4 * (d * d * n ^ (d - 1)) ≤ n ^ d := by
        have : 4 * (d * d) * n ^ (d - 1) ≤ n * n ^ (d - 1) :=
          Nat.mul_le_mul_right _ (by linarith)
        rwa [← pow_succ', Nat.sub_add_cancel hdpos, mul_assoc] at this
      have h4 : 3 * n ^ d ≤ 4 * (n - d) ^ d := by omega
      calc 3 * n ^ d ≤ 4 * (n - d) ^ d := h4
        _ ≤ 4 * n.descFactorial d := Nat.mul_le_mul_left 4 h1
        _ = 4 * d.factorial * n.choose d := by rw [← hdesc]; ring
    have hn_pos : 0 < n := by omega
    have hpow : (n + 1) ^ (d - 1) ≤ 2 ^ d * n ^ (d - 1) := by
      calc (n + 1) ^ (d - 1) ≤ (2 * n) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (d - 1) * n ^ (d - 1) := mul_pow 2 n (d - 1)
        _ ≤ 2 ^ d * n ^ (d - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le d 1))
    have hB : 4 * d.factorial * (B * (n + 1) ^ (d - 1)) ≤ n ^ d := by
      have hleN : 4 * d.factorial * B * 2 ^ d ≤ n := by
        have h8 : 4 * (d.factorial * B * 2 ^ d) ≤ 8 * (d.factorial * B * 2 ^ d) :=
          Nat.mul_le_mul_right _ (by omega)
        linarith
      calc 4 * d.factorial * (B * (n + 1) ^ (d - 1))
          ≤ 4 * d.factorial * (B * (2 ^ d * n ^ (d - 1))) := by gcongr
        _ = (4 * d.factorial * B * 2 ^ d) * n ^ (d - 1) := by ring
        _ ≤ n * n ^ (d - 1) := Nat.mul_le_mul_right _ hleN
        _ = n ^ d := by rw [← pow_succ', Nat.sub_add_cancel hdpos]
    have hF_ge : (n.choose d : ℤ) - ((B * (n + 1) ^ (d - 1) : ℕ) : ℤ) ≤ (F n : ℤ) := by omega
    have hF_mul : ((4 * d.factorial : ℕ) : ℤ) * ((n.choose d : ℤ) - ((B * (n + 1) ^ (d - 1) : ℕ) : ℤ)) ≤
        ((4 * d.factorial : ℕ) : ℤ) * (F n : ℤ) :=
      mul_le_mul_of_nonneg_left hF_ge (Nat.cast_nonneg _)
    have hfinal : 2 * n ^ d ≤ 4 * d.factorial * F n := by
      have : (2 * (n ^ d : ℤ)) ≤ ((4 * d.factorial * F n : ℕ) : ℤ) := by
        have h3z : (3 * (n ^ d : ℤ)) ≤ ((4 * d.factorial : ℕ) : ℤ) * (n.choose d : ℤ) := by
          exact_mod_cast h3
        have hBz : ((4 * d.factorial : ℕ) : ℤ) * ((B * (n + 1) ^ (d - 1) : ℕ) : ℤ) ≤ (n ^ d : ℤ) := by
          exact_mod_cast hB
        push_cast at hF_mul ⊢
        linarith
      exact_mod_cast this
    have : 2 * n ^ d ≤ 2 * (2 * d.factorial * F n) := by linarith
    have : n ^ d ≤ 2 * d.factorial * F n := by omega
    omega

/-- The Krull dimension of the local ring of `ℂ[σ]/J` at the origin is at most that of `ℂ[σ]/J`. -/
private theorem ringKrullDim_locQuot_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (J : Ideal (MvPolynomial σ ℂ)) :
    ringKrullDim (WGA.LocQuot J (0 : σ → ℂ)) ≤ krullDim J := by
  let P0 := WGA.ptIdeal (0 : σ → ℂ)
  let A := Localization.AtPrime P0
  let φ : MvPolynomial σ ℂ ⧸ J →+* WGA.LocQuot J (0 : σ → ℂ) :=
    Ideal.Quotient.lift J
      ((Ideal.Quotient.mk _).comp (algebraMap (MvPolynomial σ ℂ) A))
      (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
  have hstrict : StrictMono (PrimeSpectrum.comap φ) := by
    intro p₁ p₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨f, ⟨s, hs⟩⟩, ha⟩ := IsLocalization.surj P0.primeCompl a
    have hus : IsUnit (Ideal.Quotient.mk (J.map (algebraMap _ A)) (algebraMap _ A s)) :=
      (IsLocalization.map_units A (⟨s, hs⟩ : P0.primeCompl)).map _
    have hax : Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (algebraMap _ A s) =
        φ (Ideal.Quotient.mk _ f) := by
      rw [← map_mul, ha]; rfl
    have hiff : ∀ p : PrimeSpectrum (WGA.LocQuot J (0 : σ → ℂ)),
        Ideal.Quotient.mk _ a ∈ p.asIdeal ↔
          Ideal.Quotient.mk _ f ∈ (PrimeSpectrum.comap φ p).asIdeal := fun p => by
      constructor
      · intro hmem
        change φ (Ideal.Quotient.mk _ f) ∈ p.asIdeal
        rw [← hax]
        exact p.asIdeal.mul_mem_right _ hmem
      · intro hmem
        have hmul : Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (algebraMap _ A s) ∈ p.asIdeal := by
          rw [hax]; exact hmem
        exact (p.isPrime.mul_mem_iff_mem_or_mem.mp hmul).resolve_right
          (fun hs_mem => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs_mem hus))
    rw [hiff p₁, hiff p₂, heq]
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ) hstrict

/-- Let `A → R` be a surjective map of `ℂ`-algebras and let the ideal `mR` of `R` be generated by
the image of the ideal `mA` of `A`. The space `Jets mA R k`, the quotient of `R` by `mA^k R`, is
isomorphic to `R ⧸ mR ^ k` over `ℂ`. -/
private theorem finrank_jets_eq_finrank_quot_pow {A R : Type*} [CommRing A] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
    (mA : Ideal A) (mR : Ideal R)
    (hsurj : Function.Surjective (algebraMap A R)) (hmap : mR = mA.map (algebraMap A R)) (k : ℕ) :
    Nonempty (FilteredTrace.Jets mA R k ≃ₗ[ℂ] (R ⧸ mR ^ k)) := by
  have hsub : ((mA ^ k • (⊤ : Submodule A R)).restrictScalars ℂ) =
      ((mR ^ k : Ideal R) : Submodule R R).restrictScalars ℂ := by
    have hpow : mR ^ k = (mA ^ k).map (algebraMap A R) := by
      rw [hmap, Ideal.map_pow]
    ext x
    change x ∈ mA ^ k • (⊤ : Submodule A R) ↔ x ∈ mR ^ k
    rw [hpow]
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx (fun a ha r _ => ?_) (fun _ _ h1 h2 => add_mem h1 h2)
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right r _ (Ideal.mem_map_of_mem _ ha)
    · intro hx
      refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
        (fun r y _ hy => ?_) hx
      · rintro _ ⟨a, ha, rfl⟩
        simpa [Algebra.smul_def] using Submodule.smul_mem_smul ha (Submodule.mem_top (x := (1 : R)))
      · obtain ⟨a, rfl⟩ := hsurj r
        simpa [Algebra.smul_def] using Submodule.smul_mem _ a hy
  let f₁ : R →ₗ[ℂ] FilteredTrace.Jets mA R k := FilteredTrace.jet (M := R) mA k
  let f₂ : R →ₗ[ℂ] (R ⧸ mR ^ k) := (mR ^ k).mkQ.restrictScalars ℂ
  have hf₁ : Function.Surjective f₁ := FilteredTrace.jet_surjective (M := R) mA k
  have hf₂ : Function.Surjective f₂ := Submodule.mkQ_surjective (mR ^ k)
  have hker_eq : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext x
    have h1 : x ∈ LinearMap.ker f₁ ↔ x ∈ (mA ^ k • (⊤ : Submodule A R)).restrictScalars ℂ := by
      change FilteredTrace.jet (M := R) mA k x = 0 ↔ _
      simp [FilteredTrace.jet, FilteredTrace.project, Submodule.Quotient.mk_eq_zero]
    have h2 : x ∈ LinearMap.ker f₂ ↔ x ∈ ((mR ^ k : Ideal R) : Submodule R R).restrictScalars ℂ := by
      change (mR ^ k).mkQ x = 0 ↔ _
      exact Submodule.Quotient.mk_eq_zero (mR ^ k)
    rw [h1, h2, hsub]
  exact ⟨(f₁.quotKerEquivOfSurjective hf₁).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker_eq).trans (f₂.quotKerEquivOfSurjective hf₂))⟩

/-- **The tangent cone has the dimension of the local ring.** Let `J` be an ideal of `ℂ[σ]` whose
elements vanish at the origin, homogeneous for the torus weights `w`. The tangent cone of `J` at the
origin and the local ring `WGA.LocQuot J 0` of `ℂ[σ]/J` at the origin have the same Krull dimension.
The hypothesis `hw` says that the weights `w` have no component along the total degree. -/
theorem krullDim_tangentCone_eq_locQuot {σ : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → TBasis →₀ ℤ) (hw : ∀ i, w i .deg = 0)
    (J : Ideal (MvPolynomial σ ℂ)) (hJ : IsHomogeneousIdeal w J)
    (hJ0 : J ≤ WGA.ptIdeal (0 : σ → ℂ)) :
    krullDim (tangentConeIdeal J) = ringKrullDim (WGA.LocQuot J (0 : σ → ℂ)) := by
  classical
  let w' := refineW TBasis.deg w
  let χ : (TBasis →₀ ℤ) →+ ℤ := Finsupp.applyAddHom TBasis.deg
  have hχ : ∀ i, 0 < χ (w' i) := fun i => by simp [χ, w', refineW, hw]
  have hw'pos : IsPositiveGrading w' := ⟨χ, hχ⟩
  have hIhom : IsHomogeneousIdeal w' (tangentConeIdeal J) :=
    StairTC.isHomogeneousIdeal_tangentConeIdeal TBasis.deg w hw J hJ
  have hIne : tangentConeIdeal J ≠ ⊤ := by
    intro htop
    have hle : tangentConeIdeal J ≤ WGA.ptIdeal (0 : σ → ℂ) := by
      rw [tangentConeIdeal, Ideal.span_le]
      rintro _ ⟨f, hfJ, rfl⟩
      rw [SetLike.mem_coe, WGA.mem_ptIdeal, eval_zero]
      have h0 : constantCoeff f = 0 := by rw [← eval_zero]; exact WGA.mem_ptIdeal.mp (hJ0 hfJ)
      by_cases hf0 : f = 0
      · subst hf0; simp [lowForm]
      · have hdeg : 0 < lowDeg f := by
          unfold lowDeg
          have hs : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
          rw [dite_eq_left hs]
          rw [Finset.lt_min'_iff]
          rintro d hd
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
          by_contra hle0
          have ha0 : a = 0 := by
            ext x
            have hle_deg : a x ≤ a.degree := by
              by_cases hx : x ∈ a.support
              · exact Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) hx
              · simp [Finsupp.notMem_support_iff.mp hx]
            have h0x : (0 : σ →₀ ℕ) x = 0 := rfl
            omega
          subst ha0
          exact (mem_support_iff.mp ha) (by rwa [← constantCoeff_eq])
        rw [lowForm, constantCoeff_eq, coeff_homogeneousComponent]
        simp [hdeg.ne]
    have h1 : (1 : MvPolynomial σ ℂ) ∈ WGA.ptIdeal (0 : σ → ℂ) := hle (htop ▸ Submodule.mem_top)
    rw [WGA.mem_ptIdeal, map_one] at h1
    exact one_ne_zero h1
  let P0 := WGA.ptIdeal (0 : σ → ℂ)
  let A := Localization.AtPrime P0
  let JL : Ideal A := J.map (algebraMap (MvPolynomial σ ℂ) A)
  let R := WGA.LocQuot J (0 : σ → ℂ)
  have hJL_le : JL ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hJ0 hf)
  have hJL_ne : JL ≠ ⊤ := fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top (eq_top_iff.mpr (htop ▸ hJL_le))
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hJL_ne
  have : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk JL)
    Ideal.Quotient.mk_surjective
  let evA : A →ₐ[ℂ] ℂ :=
    IsLocalization.liftAlgHom (M := P0.primeCompl) (f := aeval (0 : σ → ℂ)) (fun ⟨s, hs⟩ => by
      change IsUnit (eval (0 : σ → ℂ) s)
      exact isUnit_iff_ne_zero.mpr (fun h0 => hs (WGA.mem_ptIdeal.mpr h0)))
  have hker_evA : RingHom.ker evA.toRingHom = IsLocalRing.maximalIdeal A := by
    have hmax : (RingHom.ker evA.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ A c, evA.commutes c⟩
    exact IsLocalRing.eq_maximalIdeal hmax
  have hJL_ker : JL ≤ RingHom.ker evA.toRingHom := hker_evA.symm ▸ hJL_le
  let evR : R →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ JL evA (fun a ha => hJL_ker ha)
  have hker_evR : RingHom.ker evR.toRingHom = IsLocalRing.maximalIdeal R := by
    have hmax : (RingHom.ker evR.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ R c, evR.commutes c⟩
    exact IsLocalRing.eq_maximalIdeal hmax
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
    have hJ_ne : J ≠ ⊤ := fun htop => by
      have h1 : (1 : MvPolynomial σ ℂ) ∈ WGA.ptIdeal (0 : σ → ℂ) := hJ0 (htop ▸ Submodule.mem_top)
      rw [WGA.mem_ptIdeal, map_one] at h1
      exact one_ne_zero h1
    have hle_glob : ringKrullDim R ≤ krullDim J := ringKrullDim_locQuot_le J
    have hglob_lt : krullDim J ≤ (Fintype.card σ : WithBot ℕ∞) := by
      rw [MultidegreeProofs.krullDim_eq_krullDimNat J hJ_ne]
      exact_mod_cast (MultidegreeProofs.krullDimNat_le_card J hJ_ne)
    have hbot : ringKrullDim R ≠ ⊥ := by
      rw [ringKrullDim]
      exact Order.krullDim_ne_bot_iff.mpr inferInstance
    rcases WithBot.ne_bot_iff_exists.mp hbot with ⟨m, hm⟩
    have hm_le : m ≤ (Fintype.card σ : ℕ∞) := by
      have : (m : WithBot ℕ∞) ≤ ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
        simpa [← hm] using hle_glob.trans hglob_lt
      exact WithBot.coe_le_coe.mp this
    have hmtop : m ≠ ⊤ := fun h => by
      rw [h] at hm_le
      exact ENat.natCast_ne_top (Fintype.card σ) (top_le_iff.mp hm_le)
    rcases ENat.ne_top_iff_exists.mp hmtop with ⟨d, hd⟩
    exact ⟨d, by rw [← hm, ← hd]; rfl⟩
  let D := MultidegreeProofs.krullDimNat (tangentConeIdeal J) hIne
  have hD : krullDim (tangentConeIdeal J) = (D : WithBot ℕ∞) :=
    MultidegreeProofs.krullDim_eq_krullDimNat (tangentConeIdeal J) hIne
  let E := fun n : ℕ =>
    (KrullAux.box n).filter (fun a : σ →₀ ℕ => χ (Finsupp.weight w' a) ≤ n)
  let Γ := fun n : ℕ => (E n).image (Finsupp.weight w')
  let F : ℕ → ℕ := fun n => ∑ γ ∈ Γ n, hilb w' (tangentConeIdeal J) γ
  have hlen_eq : ∀ n : ℕ,
      Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (n + 1)) = (F n : ℕ∞) := by
    intro n
    let q : A →ₗ[A] R := JL.mkQ
    have hq : Function.Surjective q := Submodule.mkQ_surjective JL
    have hqker : LinearMap.ker q = J.map ((algebraMap (MvPolynomial σ ℂ) A).comp
        (AlgHom.id ℂ (MvPolynomial σ ℂ)).toRingHom) := by
      change LinearMap.ker JL.mkQ = JL
      exact Submodule.ker_mkQ JL
    have hI_eq : IsLocalRing.maximalIdeal A = P0.map ((algebraMap (MvPolynomial σ ℂ) A).comp
        (AlgHom.id ℂ (MvPolynomial σ ℂ)).toRingHom) :=
      (Localization.AtPrime.map_eq_maximalIdeal (I := P0)).symm
    have hD_const : ∀ f : MvPolynomial σ ℂ, (AlgHom.id ℂ _) f ∈ P0.primeCompl →
        constantCoeff f ≠ 0 := fun f hf h0 => hf (WGA.mem_ptIdeal.mpr (by rwa [eval_zero]))
    have hpres := FilteredTrace.polynomialJetMap_presentation (R := A) P0.primeCompl
      Function.surjective_id (by
        intro f hf
        rw [RingHom.mem_ker] at hf
        have hf0 : f = 0 := hf
        subst hf0
        exact J.zero_mem) hD_const q hq hqker hI_eq (n + 1)
    let V := FilteredTrace.Jets (IsLocalRing.maximalIdeal A) R (n + 1)
    have : Module.Finite ℂ V :=
      FilteredTrace.finiteJets_of_point (R := A) (M := R) evA hker_evA (n + 1)
    have hmaxR : IsLocalRing.maximalIdeal R =
        (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk JL) := by
      have hsurj := Ideal.Quotient.mk_surjective (I := JL)
      have hmax : ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk JL)).IsMaximal := by
        have hcomap : ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk JL)).comap
            (Ideal.Quotient.mk JL) = IsLocalRing.maximalIdeal A :=
          (Ideal.comap_map_of_surjective' _ hsurj _).trans
            (sup_eq_left.mpr (by rw [Ideal.mk_ker]; exact hJL_le))
        rw [Ideal.isMaximal_iff]
        refine ⟨fun h1 => (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (by
            rw [← hcomap]; exact h1) isUnit_one), fun I x hle hx hxI => ?_⟩
        obtain ⟨a, rfl⟩ := hsurj x
        have ha : a ∉ IsLocalRing.maximalIdeal A := fun h => hx (Ideal.mem_map_of_mem _ h)
        have hcomap_le : IsLocalRing.maximalIdeal A ≤ I.comap (Ideal.Quotient.mk JL) :=
          hcomap ▸ Ideal.comap_mono hle
        have hne_m : I.comap (Ideal.Quotient.mk JL) ≠ IsLocalRing.maximalIdeal A := fun heq =>
          ha (heq ▸ hxI)
        have htopA : I.comap (Ideal.Quotient.mk JL) = ⊤ := by
          by_contra hntop
          exact hne_m ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le hntop hcomap_le).symm
        have h1 : (1 : A) ∈ I.comap (Ideal.Quotient.mk JL) := htopA ▸ trivial
        simpa using h1
      exact (IsLocalRing.eq_maximalIdeal hmax).symm
    obtain ⟨eV⟩ := finrank_jets_eq_finrank_quot_pow (A := A) (R := R)
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal R)
      Ideal.Quotient.mk_surjective hmaxR (n + 1)
    have : Module.Finite ℂ (R ⧸ IsLocalRing.maximalIdeal R ^ (n + 1)) :=
      Module.Finite.equiv eV
    rw [length_eq_finrank_of_residue_C evR hker_evR, ← eV.finrank_eq]
    -- Now compute `Module.finrank ℂ V` via `trace_polynomial_jet` + `truncDim_sum_eq_hilbertPrefix`.
    have htr := FilteredTrace.trace_polynomial_jet hJ (n + 1)
      (FilteredTrace.polynomialJetMap (AlgHom.id ℂ _) q (IsLocalRing.maximalIdeal A) (n + 1))
      hpres.1 hpres.2 (LinearMap.id : V →ₗ[ℂ] V) (fun _ => (1 : ℂ))
      (fun _ _ _ => by simp)
    rw [LinearMap.trace_id, FilteredTrace.truncDim_sum_eq_hilbertPrefix hw hJ (fun _ => 1)
      (fun _ _ => rfl) (n + 1)] at htr
    -- Show `hilbertPrefix w' (tangentConeIdeal J) χ (fun _ => 1) (n + 1) = (F n : ℂ)`.
    have hpref : FilteredTrace.hilbertPrefix w' (tangentConeIdeal J) χ (fun _ => (1 : ℂ)) (n + 1) =
        (F n : ℂ) := by
      unfold FilteredTrace.hilbertPrefix F
      rw [finsum_eq_sum_of_support_subset _ (s := Γ n)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hγ
        have hlt : χ (Finsupp.weight w' a) < ((n + 1 : ℕ) : ℤ) := by
          have := (Finset.mem_filter.mp ha).2
          omega
        change (if χ (Finsupp.weight w' a) < ((n + 1 : ℕ) : ℤ) then
          (hilb w' (tangentConeIdeal J) (Finsupp.weight w' a) : ℂ) * 1 else 0) = _
        rw [ite_eq_left hlt, mul_one]
      · intro γ hγ
        rw [Function.mem_support, ne_eq] at hγ
        have hlt : χ γ < ((n + 1 : ℕ) : ℤ) := by
          by_contra hge; exact hγ (ite_eq_right hge)
        have hpos : hilb w' (tangentConeIdeal J) γ ≠ 0 := by
          intro h0; apply hγ; simp [h0]
        have hpiece : 0 < Module.finrank ℂ (gradedPiece w' γ) := by
          have hle : hilb w' (tangentConeIdeal J) γ ≤ Module.finrank ℂ (gradedPiece w' γ) := by
            have := ProductAux.gradedPiece_finite w' hw'pos γ
            exact Submodule.finrank_quotient_le _
          omega
        have hex_a : ∃ a : σ →₀ ℕ, Finsupp.weight w' a = γ := by
          by_contra hnone
          push Not at hnone
          have hbot : gradedPiece w' γ = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro p hp
            ext a
            rw [coeff_zero]
            by_contra ha0
            exact hnone a (hp ha0)
          rw [hbot, finrank_bot] at hpiece
          omega
        obtain ⟨a, rfl⟩ := hex_a
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨KrullAux.mem_box.mpr fun i => ?_,
          by omega⟩, rfl⟩
        have := KrullAux.le_chi_weight χ w' hχ a i
        omega
    rw [hpref] at htr
    have hfin_eq : Module.finrank ℂ V = F n := by exact_mod_cast htr
    rw [hfin_eq]
  -- Extract the Hilbert–Samuel polynomial of `R` of degree `d`.
  obtain ⟨a, had, hev⟩ := ((IsLocalRing.ringKrullDim_eq_tfae (R := R) d).out 1 2).mp hd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hF_poly : ∀ n ≥ N₀, (F n : ℤ) = ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * a i := by
    intro n hn
    obtain ⟨p, hp1, hp2⟩ := hN₀ n hn
    rw [hlen_eq n] at hp1
    have hpF : F n = p := by exact_mod_cast hp1
    rwa [hpF]
  -- Get the polynomial bounds on `F` from `D = krullDim (tangentConeIdeal J)`.
  obtain ⟨C_D, hF_D⟩ := hilb_prefix_bounds w' χ hχ (tangentConeIdeal J) hIhom hIne D hD
  -- Prove `D ≤ d`.
  have hD_le_d : D ≤ d := by
    by_contra hgt
    push Not at hgt
    obtain ⟨C_d, hup_d⟩ := binomial_poly_upper_bound d a
    let Kχ := max 1 (∑ i : σ, (χ (w' i)).toNat)
    let C₀ := C_d + ∑ n ∈ Finset.range N₀, F n
    have hbound : ∀ n : ℕ, (n / Kχ + 1) ^ D ≤ C₀ * (n + 1) ^ d := fun n => by
      have hlow : (n / Kχ + 1) ^ D ≤ F n := (hF_D n).1
      by_cases hn : n ≥ N₀
      · have hup : F n ≤ C_d * (n + 1) ^ d := by
          have := hup_d n
          rw [← hF_poly n hn] at this
          exact_mod_cast this
        exact hlow.trans (hup.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
      · have hlt : n < N₀ := not_le.mp hn
        have hle : F n ≤ ∑ m ∈ Finset.range N₀, F m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
        have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
        calc (n / Kχ + 1) ^ D ≤ F n := hlow
          _ ≤ ∑ m ∈ Finset.range N₀, F m := hle
          _ ≤ C₀ := Nat.le_add_left _ _
          _ = C₀ * 1 := (mul_one C₀).symm
          _ ≤ C₀ * (n + 1) ^ d := Nat.mul_le_mul_left C₀ hpow
    exact KrullAux.arith_contra Kχ C₀ d D (le_max_left _ _) hgt hbound
  -- Prove `d ≤ D`.
  have hd_le_D : d ≤ D := by
    by_contra hgt
    push Not at hgt
    obtain ⟨N₁, hlow_d⟩ := binomial_poly_lower_bound had hF_poly
    let C₁ := 2 * d.factorial * C_D * 2 ^ D + 1 + (N₁ + 1) ^ d
    have hbound : ∀ n : ℕ, (n / 1 + 1) ^ d ≤ C₁ * (n + 1) ^ D := fun n => by
      rw [Nat.div_one]
      have hpow : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) (Nat.succ_pos n)
      by_cases hn : n + 1 ≥ N₁
      · have h1 := hlow_d (n + 1) hn
        have h2 : F (n + 1) ≤ C_D * (n + 2) ^ D := (hF_D (n + 1)).2
        have h3 : (n + 2) ^ D ≤ (2 * (n + 1)) ^ D := Nat.pow_le_pow_left (by omega) D
        have h4 : (2 * (n + 1)) ^ D = 2 ^ D * (n + 1) ^ D := mul_pow 2 (n + 1) D
        calc (n + 1) ^ d ≤ 2 * d.factorial * F (n + 1) + 1 := h1
          _ ≤ 2 * d.factorial * (C_D * (n + 2) ^ D) + 1 := by gcongr
          _ ≤ 2 * d.factorial * (C_D * (2 ^ D * (n + 1) ^ D)) + 1 := by rw [← h4]; gcongr
          _ ≤ 2 * d.factorial * C_D * 2 ^ D * (n + 1) ^ D + 1 * (n + 1) ^ D := by
              rw [one_mul]; nlinarith
          _ = (2 * d.factorial * C_D * 2 ^ D + 1) * (n + 1) ^ D := by ring
          _ ≤ C₁ * (n + 1) ^ D := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · have hlt : n + 1 ≤ N₁ + 1 := by omega
        calc (n + 1) ^ d ≤ (N₁ + 1) ^ d := Nat.pow_le_pow_left hlt d
          _ ≤ C₁ := Nat.le_add_left _ _
          _ = C₁ * 1 := (mul_one C₁).symm
          _ ≤ C₁ * (n + 1) ^ D := Nat.mul_le_mul_left C₁ hpow
    exact KrullAux.arith_contra 1 C₁ D d le_rfl hgt hbound
  rw [hD, hd, le_antisymm hD_le_d hd_le_D]

/-- **The tangent cone of the union correspondence has dimension `2|λ|`.** Let `|λ| = |μ| + |ν|` and
let `I_T` be on the union correspondence. By `krullDim_tangentCone_eq_locQuot` it is enough to know
the dimension of the local ring at `I_T`. It is at least `2|λ|` by
`UnionDim.unionDimLowerBound_proved`. It is at most `2|λ|` because the union ideal contains the
ideal of `Isospectral.cycleAdditionIdeal_le_unionIdeal`, whose quotient has dimension at most
`2|λ|` (`Isospectral.ringKrullDim_tripleChartCycleAddition_le`). -/
theorem krullDim_tangentCone_unionIdeal (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) :
    krullDim (tangentConeIdeal (unionIdeal μ ν lam)) = ((2 * lam.size : ℕ) : WithBot ℕ∞) := by
  have hw0 : ∀ v : TVar μ ν lam, wT μ ν lam v .deg = 0 := wT_deg μ ν lam
  have hJ0 : unionIdeal μ ν lam ≤ WGA.ptIdeal (0 : TVar μ ν lam → ℂ) := fun f hf =>
    WGA.mem_ptIdeal.mpr (by rw [eval_zero]; exact hon f hf)
  have hJhom : IsHomogeneousIdeal (wT μ ν lam) (unionIdeal μ ν lam) :=
    LinCone.unionIdeal_homogeneous μ ν lam
  rw [krullDim_tangentCone_eq_locQuot (wT μ ν lam) hw0 (unionIdeal μ ν lam) hJhom hJ0]
  apply le_antisymm
  · let P0 := WGA.ptIdeal (0 : TVar μ ν lam → ℂ)
    let A := Localization.AtPrime P0
    let π := Isospectral.tripleChartCoordinateMap μ ν lam
    have hsurj_π : Function.Surjective π := Isospectral.tripleChartCoordinateMap_surjective μ ν lam
    have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
      exact hs
    let eCell : Cell lam ≃ Cell μ ⊕ Cell ν := Fintype.equivOfCardEq hcard
    have hker_π : RingHom.ker π.toRingHom ≤ unionIdeal μ ν lam :=
      Isospectral.ker_tripleChartCoordinateMap_le_unionIdeal eCell
    have hcyc_le : Isospectral.tripleChartCycleAdditionIdeal μ ν lam ≤
        (unionIdeal μ ν lam).map π.toRingHom := by
      rw [Isospectral.tripleChartCycleAdditionIdeal]
      exact Ideal.map_mono (Isospectral.cycleAdditionIdeal_le_unionIdeal μ ν lam)
    let qMap : MvPolynomial (TVar μ ν lam) ℂ ⧸ unionIdeal μ ν lam →+*
        Isospectral.TripleChartRing μ ν lam ⧸ (unionIdeal μ ν lam).map π.toRingHom :=
      Ideal.Quotient.lift (unionIdeal μ ν lam) ((Ideal.Quotient.mk _).comp π.toRingHom)
        (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
    have hqMap_bij : Function.Bijective qMap := by
      constructor
      · intro x y hxy
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.eq]
        have hfg : π (f - g) ∈ (unionIdeal μ ν lam).map π.toRingHom := by
          rw [map_sub]
          exact Ideal.Quotient.eq.mp hxy
        have hcomap : ((unionIdeal μ ν lam).map π.toRingHom).comap π.toRingHom =
            unionIdeal μ ν lam :=
          (Ideal.comap_map_of_surjective' π.toRingHom hsurj_π _).trans
            (sup_eq_left.mpr hker_π)
        rw [← hcomap]; exact hfg
      · intro y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨f, rfl⟩ := hsurj_π a
        exact ⟨Ideal.Quotient.mk _ f, rfl⟩
    let eQ := RingEquiv.ofBijective qMap hqMap_bij
    have hdim_glob : krullDim (unionIdeal μ ν lam) ≤ ((2 * lam.size : ℕ) : WithBot ℕ∞) := by
      calc krullDim (unionIdeal μ ν lam)
          = ringKrullDim (Isospectral.TripleChartRing μ ν lam ⧸
              (unionIdeal μ ν lam).map π.toRingHom) := ringKrullDim_eq_of_ringEquiv eQ
        _ ≤ ringKrullDim (Isospectral.TripleChartRing μ ν lam ⧸
              Isospectral.tripleChartCycleAdditionIdeal μ ν lam) :=
            ringKrullDim_le_of_surjective (Ideal.Quotient.factor hcyc_le)
              (Ideal.Quotient.factor_surjective hcyc_le)
        _ ≤ ((2 * (μ.size + ν.size) : ℕ) : WithBot ℕ∞) :=
            Isospectral.ringKrullDim_tripleChartCycleAddition_le μ ν lam
        _ = ((2 * lam.size : ℕ) : WithBot ℕ∞) := by rw [hs]
    have hloc_le : ringKrullDim (WGA.LocQuot (unionIdeal μ ν lam) (0 : TVar μ ν lam → ℂ)) ≤
        krullDim (unionIdeal μ ν lam) := ringKrullDim_locQuot_le (unionIdeal μ ν lam)
    exact hloc_le.trans hdim_glob
  · exact UnionDim.unionDimLowerBound_proved μ ν lam hs hon

end TangentConeKrullDim

/-! ## Section 3: The limit of a `K`-polynomial at `q = 1 + α ε`, `t = 1 + ε` -/

section KEvalLimit

open JackLimit

/-- The binomial coefficient `n(n-1)⋯(n-k+1) / k!` for an integer `n`, as a rational number. -/
def chooseZ (n : ℤ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) / (k.factorial : ℚ)

/-- `chooseZ n 0 = 1`. -/
@[simp]
theorem chooseZ_zero (n : ℤ) : chooseZ n 0 = 1 := by simp [chooseZ]

/-- `chooseZ 0 k = 0` for `k > 0`. -/
theorem chooseZ_zero_left {k : ℕ} (hk : 0 < k) : chooseZ 0 k = 0 := by
  unfold chooseZ
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [Finset.prod_eq_zero h0 (by simp), zero_div]

/-- Pascal's rule `chooseZ (n + 1) (k + 1) = chooseZ n (k + 1) + chooseZ n k`. -/
theorem chooseZ_pascal (n : ℤ) (k : ℕ) :
    chooseZ (n + 1) (k + 1) = chooseZ n (k + 1) + chooseZ n k := by
  unfold chooseZ
  have hfac1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hshift : ∏ i ∈ Finset.range (k + 1), (((n + 1 : ℤ) : ℚ) - (i : ℚ)) =
      ((n : ℚ) + 1) * ∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Int.cast_add, Int.cast_one, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by ring
  have htail : ∏ i ∈ Finset.range (k + 1), ((n : ℚ) - (i : ℚ)) =
      (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) * ((n : ℚ) - (k : ℚ)) :=
    Finset.prod_range_succ _ k
  have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [hshift, htail, hfac]
  field_simp
  push_cast
  ring

/-- The binomial series `∑_{k ≥ 0} chooseZ n k · c^k X^k`, the expansion of `(1 + c X)^n`. -/
def binomPS (c : K) (n : ℤ) : PowerSeries K :=
  PowerSeries.mk fun k => algebraMap ℚ K (chooseZ n k) * c ^ k

/-- `binomPS c 0 = 1`. -/
@[simp]
theorem binomPS_zero (c : K) : binomPS c 0 = 1 := by
  ext k
  rw [binomPS, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases k with
  | zero => simp
  | succ k => simp [chooseZ_zero_left (Nat.succ_pos k)]

/-- `binomPS c (n + 1) = (1 + c X) * binomPS c n`. -/
theorem binomPS_succ (c : K) (n : ℤ) :
    binomPS c (n + 1) = (1 + PowerSeries.C c * PowerSeries.X) * binomPS c n := by
  ext k
  rw [binomPS, PowerSeries.coeff_mk, add_mul, one_mul, map_add, mul_assoc,
    PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    simp [binomPS]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [binomPS, PowerSeries.coeff_mk, chooseZ_pascal, map_add, add_mul, pow_succ]
    ring

/-- In `K((ε))` the series `binomPS c n` at `X = ε` is `(1 + c ε)^n`, for every integer `n`. -/
theorem ofPowerSeries_binomPS (c : K) (n : ℤ) :
    HahnSeries.ofPowerSeries ℤ K (binomPS c n) = (1 + HahnSeries.C c * JackLimit.eps) ^ n := by
  have hC_eq : HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c) = HahnSeries.C c := by
    ext k
    rw [PowerSeries.coeff_coe, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hk : k < 0
    · simp [hk, show k ≠ 0 by omega]
    · simp only [hk, ↓reduceIte, PowerSeries.coeff_C]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have : k.natAbs ≠ 0 := by omega
        simp [hk0, this]
  have hX_eq : HahnSeries.ofPowerSeries ℤ K PowerSeries.X = JackLimit.eps := by
    ext k
    rw [PowerSeries.coeff_coe, JackLimit.eps, HahnSeries.coeff_single]
    by_cases hk : k < 0
    · simp [hk, show k ≠ 1 by omega]
    · simp only [hk, ↓reduceIte, PowerSeries.coeff_X]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have : k.natAbs ≠ 1 := by omega
        simp [hk1, this]
  have hbase : HahnSeries.ofPowerSeries ℤ K (1 + PowerSeries.C c * PowerSeries.X) =
      1 + HahnSeries.C c * JackLimit.eps := by
    rw [map_add, map_one, map_mul, hC_eq, hX_eq]
  have hne : (1 + HahnSeries.C c * JackLimit.eps : L) ≠ 0 := by
    intro h0
    have := congrArg (fun x : L => x.coeff 0) h0
    simp [JackLimit.eps, HahnSeries.C_apply, HahnSeries.single_mul_single] at this
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [binomPS_succ, map_mul, hbase, ih, zpow_add_one₀ hne, mul_comm]
  | pred n ih =>
    have hstep := congrArg (HahnSeries.ofPowerSeries ℤ K) (binomPS_succ c (-(n : ℤ) - 1))
    rw [sub_add_cancel, map_mul, hbase, ih] at hstep
    rw [zpow_sub_one₀ hne]
    apply mul_left_cancel₀ hne
    rw [← hstep, mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- The polynomial `∏_{i < k} (X - i) / k!` in `ℚ[X]`. Its value at an integer `n` is
`chooseZ n k`. -/
def choosePoly (k : ℕ) : Polynomial ℚ :=
  ((k.factorial : ℚ)⁻¹) • ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))

/-- The value of `choosePoly k` at an integer `n` is `chooseZ n k`. -/
theorem eval_choosePoly (n : ℤ) (k : ℕ) :
    (choosePoly k).eval (n : ℚ) = chooseZ n k := by
  unfold choosePoly chooseZ
  rw [Polynomial.eval_smul, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul, div_eq_inv_mul]

/-- The degree of `choosePoly k` is at most `k`. -/
theorem natDegree_choosePoly_le (k : ℕ) : (choosePoly k).natDegree ≤ k := by
  unfold choosePoly
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  calc (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
      ≤ ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ = ∑ _i ∈ Finset.range k, 1 :=
        Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C (i : ℚ)
    _ = k := by simp

/-- The coefficient of `X^k` in `choosePoly k` is `1 / k!`. -/
theorem coeff_choosePoly_self (k : ℕ) :
    (choosePoly k).coeff k = (k.factorial : ℚ)⁻¹ := by
  unfold choosePoly
  rw [Polynomial.coeff_smul, smul_eq_mul]
  let Q := ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ))
  have hmon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : Q.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    calc ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree
        = ∑ _i ∈ Finset.range k, 1 :=
          Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C (i : ℚ)
      _ = k := by simp
  change (k.factorial : ℚ)⁻¹ * Q.coeff k = (k.factorial : ℚ)⁻¹
  rw [← hdeg, hmon.coeff_natDegree, mul_one]

/-- Let `F` be supported in the finite set `s`. If the moment of `F` of degree `u + v` vanishes,
then `∑ γ ∈ s, F γ · a^u b^v = 0`, where `a` and `b` are the coefficients of `ε₁` and `ε₂` in `γ`.
This sum is, up to a binomial coefficient, a coefficient of the moment. -/
theorem sum_mul_pow_eq_zero_of_mom_zero {F : (TBasis →₀ ℤ) → ℤ} {s : Finset (TBasis →₀ ℤ)}
    (hs : Function.support F ⊆ ↑s) {u v : ℕ} (hmom : Geo.mom F (u + v) = 0) :
    ∑ γ ∈ s, (F γ : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v = 0 := by
  let a : TBasis →₀ ℕ := Finsupp.single .e1 u + Finsupp.single .e2 v
  have hcoeff := congrArg (MvPolynomial.coeff a) hmom
  rw [coeff_zero] at hcoeff
  have hlin : ∀ γ : TBasis →₀ ℤ,
      coeff a (Geo.lin γ ^ (u + v)) =
        (((u + v).choose u : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) := by
    intro γ
    have hlin_eq : Geo.lin γ =
        (γ .e1 : ℚ) • X .e1 + (γ .e2 : ℚ) • X .e2 + (γ .deg : ℚ) • X .deg := by
      unfold Geo.lin
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have huniv : (Finset.univ : Finset TBasis) = {.e1, .e2, .deg} := by
        ext b; cases b <;> simp
      rw [huniv]
      simp [add_assoc, smul_eq_C_mul]
    rw [hlin_eq, add_pow, coeff_sum]
    rw [Finset.sum_eq_single (u + v)]
    · rw [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, mul_one, add_pow,
        coeff_sum, Finset.sum_eq_single u]
      · simp only [smul_eq_C_mul, mul_pow, ← map_pow, Nat.add_sub_cancel_left]
        have hX : (X TBasis.e1 : MvPolynomial TBasis ℚ) ^ u * (X TBasis.e2) ^ v =
            monomial a (1 : ℚ) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        have hre : C ((γ .e1 : ℚ) ^ u) * X TBasis.e1 ^ u * (C ((γ .e2 : ℚ) ^ v) * X TBasis.e2 ^ v) *
            ((u + v).choose u : MvPolynomial TBasis ℚ) =
            monomial a (((u + v).choose u : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) := by
          rw [← map_natCast C]
          calc C ((γ .e1 : ℚ) ^ u) * X TBasis.e1 ^ u * (C ((γ .e2 : ℚ) ^ v) * X TBasis.e2 ^ v) *
                C (((u + v).choose u : ℚ))
              = C (((u + v).choose u : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) *
                (X TBasis.e1 ^ u * X TBasis.e2 ^ v) := by rw [map_mul, map_mul]; ring
            _ = monomial a (((u + v).choose u : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) := by
                rw [hX, C_mul_monomial, mul_one]
        rw [hre, coeff_monomial, ite_eq_left rfl]
      · intro i hi hiu
        simp only [smul_eq_C_mul, mul_pow, ← map_pow]
        have hre : C ((γ .e1 : ℚ) ^ i) * X TBasis.e1 ^ i * (C ((γ .e2 : ℚ) ^ (u + v - i)) *
            X TBasis.e2 ^ (u + v - i)) * ((u + v).choose i : MvPolynomial TBasis ℚ) =
            monomial (Finsupp.single TBasis.e1 i + Finsupp.single TBasis.e2 (u + v - i))
              (((u + v).choose i : ℚ) * (γ .e1 : ℚ) ^ i * (γ .e2 : ℚ) ^ (u + v - i)) := by
          rw [← map_natCast C, X_pow_eq_monomial, X_pow_eq_monomial]
          calc C ((γ .e1 : ℚ) ^ i) * monomial (Finsupp.single TBasis.e1 i) 1 *
                (C ((γ .e2 : ℚ) ^ (u + v - i)) * monomial (Finsupp.single TBasis.e2 (u + v - i)) 1) *
                C (((u + v).choose i : ℚ))
              = C (((u + v).choose i : ℚ) * (γ .e1 : ℚ) ^ i * (γ .e2 : ℚ) ^ (u + v - i)) *
                (monomial (Finsupp.single TBasis.e1 i) 1 * monomial (Finsupp.single TBasis.e2 (u + v - i)) 1) := by
                  rw [map_mul, map_mul]; ring
            _ = _ := by rw [monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
        rw [hre, coeff_monomial, ite_eq_right]
        intro heq
        have := DFunLike.congr_fun heq .e1
        simp [a] at this
        exact hiu this
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro k hk hkne
      have hklt : k < u + v := by have := Finset.mem_range.mp hk; omega
      have hdeg0 : a .deg = 0 := by simp [a]
      simp only [smul_eq_C_mul, mul_pow, ← map_pow]
      have hfac : (C (γ .e1 : ℚ) * X TBasis.e1 + C (γ .e2 : ℚ) * X TBasis.e2) ^ k *
          (C ((γ .deg : ℚ) ^ (u + v - k)) * X TBasis.deg ^ (u + v - k)) *
          ((u + v).choose k : MvPolynomial TBasis ℚ) =
          monomial (Finsupp.single TBasis.deg (u + v - k)) (1 : ℚ) *
          ((C (γ .e1 : ℚ) * X TBasis.e1 + C (γ .e2 : ℚ) * X TBasis.e2) ^ k *
            C ((γ .deg : ℚ) ^ (u + v - k) * ((u + v).choose k : ℚ))) := by
        rw [← map_natCast C, X_pow_eq_monomial, map_mul]; ring
      rw [hfac, coeff_monomial_mul', ite_eq_right]
      intro hle
      have := hle .deg
      simp [hdeg0] at this
      omega
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hmom_sum : Geo.mom F (u + v) = ∑ γ ∈ s, (F γ : ℚ) • Geo.lin γ ^ (u + v) := by
    unfold Geo.mom
    refine finsum_eq_sum_of_support_subset _ ?_
    exact (MultidegreeProofs.support_fnMoment_term_subset F (u + v)).trans hs
  rw [hmom_sum, coeff_sum] at hcoeff
  simp_rw [coeff_smul, hlin, smul_eq_mul] at hcoeff
  have hch_ne : (((u + v).choose u : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right u v)).ne'
  have hfac : ((u + v).choose u : ℚ) *
      ∑ γ ∈ s, (F γ : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v = 0 := by
    rw [Finset.mul_sum]
    convert hcoeff using 2 with γ _
    ring
  exact (mul_eq_zero.mp hfac).resolve_left hch_ne

/-- **The limit of a `K`-polynomial.** Let `F` have finite support and let its moments of degree
below `c` vanish. The value of `F` at `u = q`, `v = 1/t`, with `q = 1 + α ε` and `t = 1 + ε`, is
`ε^c` times a power series `y` in `ε`. The constant term of `y` is the moment of `F` of degree `c`
at `ε₁ = α`, `ε₂ = -1`, divided by `c!`. -/
theorem kEval_limit (F : (TBasis →₀ ℤ) → ℤ) (hF : (Function.support F).Finite)
    (c : ℕ) (hzero : ∀ k < c, Geo.mom F k = 0) :
    ∃ y : L, IsInt y ∧ res y = ((c.factorial : K)⁻¹) * evalJack (Geo.mom F c) ∧
      ι (kEval macQ macT⁻¹ F) = JackLimit.eps ^ c * y := by
  classical
  let s := hF.toFinset
  have hs : Function.support F ⊆ ↑s := by simp [s]
  let P : PowerSeries K :=
    ∑ γ ∈ s, PowerSeries.C (algebraMap ℚ K (F γ : ℚ)) *
      (binomPS jackAlpha (γ .e1) * binomPS 1 (-γ .e2))
  have hι_eq : ι (kEval macQ macT⁻¹ F) = HahnSeries.ofPowerSeries ℤ K P := by
    unfold kEval
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, map_inv₀, inv_zpow',
        ι_macQ, ι_macT, map_mul, ofPowerSeries_binomPS, ofPowerSeries_binomPS]
      have hC : HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (algebraMap ℚ K (F γ : ℚ))) =
          ι (F γ : QQt) := by
        simp only [map_intCast]
      have h1 : (1 + HahnSeries.C (1 : K) * JackLimit.eps : L) = 1 + JackLimit.eps := by simp
      have ha : (1 + HahnSeries.C jackAlpha * JackLimit.eps : L) = 1 + alphaL * JackLimit.eps := rfl
      rw [hC, h1, ha, mul_assoc]
    · intro γ hγ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      simp only [Function.mem_support, ne_eq] at hγ ⊢
      intro h0; apply hγ; simp [h0]
  have hcoeff_lt : ∀ k < c, PowerSeries.coeff k P = 0 := by
    intro k hk
    rw [map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, binomPS, PowerSeries.coeff_mk]
    have hterm : ∀ γ ∈ s,
        algebraMap ℚ K (F γ : ℚ) *
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            algebraMap ℚ K (chooseZ (γ .e1) p.1) * jackAlpha ^ p.1 *
              (algebraMap ℚ K (chooseZ (-γ .e2) p.2) * (1 : K) ^ p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ∑ u ∈ Finset.range (p.1 + 1), ∑ v ∈ Finset.range (p.2 + 1),
          algebraMap ℚ K ((choosePoly p.1).coeff u * (choosePoly p.2).coeff v * (-1 : ℚ) ^ v) *
            jackAlpha ^ p.1 * algebraMap ℚ K ((F γ : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) := by
      intro γ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_pow, mul_one, ← eval_choosePoly (γ .e1) p.1, ← eval_choosePoly (-γ .e2) p.2]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_choosePoly_le p.1)),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_choosePoly_le p.2))]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hneg : ((-γ .e2 : ℤ) : ℚ) ^ v = (-1 : ℚ) ^ v * (γ .e2 : ℚ) ^ v := by
        rw [Int.cast_neg, neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      simp only [map_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [← Finset.mul_sum, ← map_sum]
    have huv : u + v < c := by
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hu' := Finset.mem_range.mp hu
      have hv' := Finset.mem_range.mp hv
      omega
    rw [sum_mul_pow_eq_zero_of_mom_zero hs (hzero (u + v) huv), map_zero, mul_zero]
  have hcoeff_c : PowerSeries.coeff c P = ((c.factorial : K)⁻¹) * evalJack (Geo.mom F c) := by
    rw [map_sum]
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, binomPS, PowerSeries.coeff_mk]
    have hterm : ∀ γ ∈ s,
        algebraMap ℚ K (F γ : ℚ) *
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal c,
            algebraMap ℚ K (chooseZ (γ .e1) p.1) * jackAlpha ^ p.1 *
              (algebraMap ℚ K (chooseZ (-γ .e2) p.2) * (1 : K) ^ p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal c,
          ∑ u ∈ Finset.range (p.1 + 1), ∑ v ∈ Finset.range (p.2 + 1),
          algebraMap ℚ K ((choosePoly p.1).coeff u * (choosePoly p.2).coeff v * (-1 : ℚ) ^ v) *
            jackAlpha ^ p.1 * algebraMap ℚ K ((F γ : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) := by
      intro γ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [one_pow, mul_one, ← eval_choosePoly (γ .e1) p.1, ← eval_choosePoly (-γ .e2) p.2]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_choosePoly_le p.1)),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_choosePoly_le p.2))]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hneg : ((-γ .e2 : ℤ) : ℚ) ^ v = (-1 : ℚ) ^ v * (γ .e2 : ℚ) ^ v := by
        rw [Int.cast_neg, neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      simp only [map_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hkill : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal c,
        ∑ γ ∈ s, ∑ u ∈ Finset.range (p.1 + 1), ∑ v ∈ Finset.range (p.2 + 1),
          algebraMap ℚ K ((choosePoly p.1).coeff u * (choosePoly p.2).coeff v * (-1 : ℚ) ^ v) *
            jackAlpha ^ p.1 * algebraMap ℚ K ((F γ : ℚ) * (γ .e1 : ℚ) ^ u * (γ .e2 : ℚ) ^ v) =
        ∑ γ ∈ s,
          algebraMap ℚ K ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.2) *
            jackAlpha ^ p.1 * algebraMap ℚ K ((F γ : ℚ) * (γ .e1 : ℚ) ^ p.1 * (γ .e2 : ℚ) ^ p.2) := by
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_comm, Finset.sum_eq_single p.2]
        · rw [coeff_choosePoly_self, coeff_choosePoly_self]
        · intro v hv hvne
          rw [← Finset.mul_sum, ← map_sum]
          have hvlt : p.1 + v < c := by have := Finset.mem_range.mp hv; omega
          rw [sum_mul_pow_eq_zero_of_mom_zero hs (hzero _ hvlt), map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      · intro u hu hune
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [← Finset.mul_sum, ← map_sum]
        have huv : u + v < c := by
          have := Finset.mem_range.mp hu
          have := Finset.mem_range.mp hv
          omega
        rw [sum_mul_pow_eq_zero_of_mom_zero hs (hzero _ huv), map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    rw [Finset.sum_congr rfl hkill, Finset.sum_comm]
    have hmom_sum : Geo.mom F c = ∑ γ ∈ s, (F γ : ℚ) • Geo.lin γ ^ c := by
      unfold Geo.mom
      exact finsum_eq_sum_of_support_subset _ ((MultidegreeProofs.support_fnMoment_term_subset F c).trans hs)
    rw [hmom_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have heval_lin : evalJack (Geo.lin γ) =
        algebraMap ℚ K (γ .e1 : ℚ) * jackAlpha - algebraMap ℚ K (γ .e2 : ℚ) := by
      unfold Geo.lin
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have huniv : (Finset.univ : Finset TBasis) = {.e1, .e2, .deg} := by
        ext b; cases b <;> simp
      rw [huniv]
      simp [evalJack, sub_eq_add_neg]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, show evalJack (C _) = algebraMap ℚ K _ from MvPolynomial.aeval_C _ _,
      map_pow, heval_lin, sub_eq_add_neg, add_pow,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => algebraMap ℚ K ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ j) *
          jackAlpha ^ i * algebraMap ℚ K ((F γ : ℚ) * (γ .e1 : ℚ) ^ i * (γ .e2 : ℚ) ^ j))]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hic : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (c.choose i : K) = (c.factorial : K) * ((i.factorial : K)⁻¹ * ((c - i).factorial : K)⁻¹) := by
      have h1 : (c.choose i : K) * ((i.factorial : K) * ((c - i).factorial : K)) = (c.factorial : K) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hic
      have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj0 : ((c - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      linear_combination h1
    have hc0 : (c.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hneg : (-algebraMap ℚ K (γ .e2 : ℚ)) ^ (c - i) =
        (-1 : K) ^ (c - i) * algebraMap ℚ K (γ .e2 : ℚ) ^ (c - i) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [mul_pow, hneg, hch]
    simp only [map_mul, map_inv₀, map_natCast, map_pow, map_neg, map_one]
    field_simp
  let Q : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff (n + c) P
  have hP_eq : P = PowerSeries.X ^ c * Q := by
    ext k
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hk : c ≤ k
    · rw [ite_eq_left hk, PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
    · rw [ite_eq_right hk]
      exact hcoeff_lt k (not_le.mp hk)
  have hXpow : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ c) = JackLimit.eps ^ c := by
    rw [map_pow]
    congr 1
    ext k
    rw [PowerSeries.coeff_coe, JackLimit.eps, HahnSeries.coeff_single]
    by_cases hk : k < 0
    · simp [hk, show k ≠ 1 by omega]
    · simp only [hk, ↓reduceIte, PowerSeries.coeff_X]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have : k.natAbs ≠ 1 := by omega
        simp [hk1, this]
  refine ⟨HahnSeries.ofPowerSeries ℤ K Q, isInt_ofPowerSeries Q, ?_, ?_⟩
  · rw [res_ofPowerSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk, zero_add, hcoeff_c]
  · rw [hι_eq, hP_eq, map_mul, hXpow]

end KEvalLimit

/-! ## Section 4: The Jack equality and Statement F -/

section Main

open JackLimit

/-- Let the moments of `f` of degree below `a` vanish and the moment of degree `a` be nonzero. Then
the same holds for `altSumM M f`, the product of `f` and the factors `1 - e^v` for `v` in `M`, with
`a + |M|` in place of `a`. The elements of `M` must be nonzero. -/
private theorem mom_altSumM_least {G : Type*} [DecidableEq G] (M : Multiset (G →₀ ℤ))
    (hM : ∀ v ∈ M, v ≠ 0) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite)
    (a : ℕ) (h0 : ∀ k < a, Geo.mom f k = 0) (ha : Geo.mom f a ≠ 0) :
    (∀ k < a + M.card, Geo.mom (altSumM M f) k = 0) ∧
    Geo.mom (altSumM M f) (a + M.card) ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty =>
    simpa [StairTC.altSumM_zero] using ⟨h0, ha⟩
  | cons v M ih =>
    have hv : v ≠ 0 := hM v (Multiset.mem_cons_self v M)
    have hM' : ∀ w ∈ M, w ≠ 0 := fun w hw => hM w (Multiset.mem_cons_of_mem hw)
    obtain ⟨h1, h2⟩ := ih hM'
    rw [StairTC.altSumM_cons, Multiset.card_cons, ← Nat.add_assoc]
    have hfin : (Function.support (altSumM M f)).Finite :=
      StairTC.altSumM_support_finite M f hf
    obtain ⟨h3, h4⟩ := Geo.mom_dOp v (altSumM M f) hfin (a + M.card) h1
    refine ⟨h3, ?_⟩
    rw [h4]
    refine smul_ne_zero ?_ (mul_ne_zero (Geo.Identification.lin_ne_zero hv) h2)
    rw [neg_ne_zero]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (a + M.card))

/-- **The lowest moment of the `K`-polynomial of `V_T`.** Let `M` be the number of coordinates of
the chart at `I_T` and let `|λ| = |μ| + |ν|`. Then `4|λ| ≤ M`. With `c = M - 4|λ|`, the moments of
`𝒦(V_T)` of degree below `c` vanish, the moment of degree `c` is nonzero, and `[V_T]` is
`(-1)^c / c!` times it. The proof counts the factors `1 - e^v` on the two sides of
`tangentSpaceKPoly`. -/
theorem kTS_least_moment (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size) :
    let M := Fintype.card (TVar μ ν lam)
    let cTS := M - 4 * lam.size
    4 * lam.size ≤ M ∧
    (∀ k < cTS, Geo.mom (kTS μ ν lam) k = 0) ∧
    Geo.mom (kTS μ ν lam) cTS ≠ 0 ∧
    classTS μ ν lam = ((-1 : ℚ) ^ cTS / (cTS.factorial : ℚ)) • Geo.mom (kTS μ ν lam) cTS := by
  classical
  intro M cTS
  have hpoly := tangentSpaceKPoly μ ν lam
  have hwT'pos : IsPositiveGrading (wT' μ ν lam) :=
    isPositive_of_deg (wT' μ ν lam) (refineW_deg (wT μ ν lam) (wT_deg μ ν lam))
  have hTS_hom : IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam)) :=
    StairTC.isHomogeneousIdeal_tangentConeIdeal TBasis.deg (wT μ ν lam) (wT_deg μ ν lam)
      _ (chartIdealT_homogeneous μ ν lam)
  have hfinTS : (Function.support (kTS μ ν lam)).Finite :=
    Geo.kPoly_support_finite (wT' μ ν lam) hwT'pos _ hTS_hom
  have hfinD0 : (Function.support (delta0 (G := TBasis))).Finite := by
    refine ({(0 : TBasis →₀ ℤ)} : Finset _).finite_toSet.subset ?_
    intro γ hγ; simp [delta0] at hγ ⊢; exact hγ
  have hmomD0 : Geo.mom (delta0 (G := TBasis)) 0 ≠ 0 := by
    have : Geo.mom (delta0 (G := TBasis)) 0 = 1 := by
      unfold Geo.mom
      rw [finsum_eq_sum_of_support_subset _ (s := {(0 : TBasis →₀ ℤ)})]
      · simp [delta0]
      · intro γ hγ; simp [delta0] at hγ ⊢; exact hγ
    rw [this]; exact one_ne_zero
  have hv_ne0 : ∀ v ∈ (vtWts μ ν lam).map addDeg, v ≠ 0 := by
    intro v hv h0
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
    exact addDeg_ne_zero u (vtWts_mem μ ν lam u hu).1 h0
  have hw_ne0 : ∀ v ∈ (Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam), v ≠ 0 :=
    wT'_ne_zero μ ν lam
  have hRHS := mom_altSumM_least ((Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam))
    hw_ne0 delta0 hfinD0 0 (fun _ hk => absurd hk (Nat.not_lt_zero _)) hmomD0
  have hcardR : ((Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam)).card = M := by
    simp [M]
  have hcard_tw : ∀ ρ : YoungDiagram, (tangentWts ρ).card = 2 * ρ.size := by
    intro ρ
    unfold tangentWts
    rw [Multiset.card_bind]
    have hmap : Multiset.map (Multiset.card ∘ fun c =>
        ({wt2 (ρ.arm c + 1 : ℤ) (-ρ.leg c), wt2 (-ρ.arm c : ℤ) (ρ.leg c + 1)} :
          Multiset (TBasis →₀ ℤ))) ρ.cells.val = ρ.cells.val.map (fun _ => 2) :=
      Multiset.map_congr rfl fun _ _ => rfl
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Finset.card_val,
      ← YoungDiagram.size, mul_comm]
  have hcardL : ((vtWts μ ν lam).map addDeg).card = 4 * lam.size := by
    rw [Multiset.card_map]
    unfold vtWts
    rw [Multiset.card_add, Multiset.card_add, hcard_tw, hcard_tw, hcard_tw]
    omega
  rw [zero_add, hcardR] at hRHS
  have hex : ∃ k, Geo.mom (kTS μ ν lam) k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ k, Geo.mom (altSumM ((vtWts μ ν lam).map addDeg) (kTS μ ν lam)) k = 0 := by
      have hgen : ∀ (S : Multiset (TBasis →₀ ℤ)) (g : (TBasis →₀ ℤ) → ℤ),
          (Function.support g).Finite → (∀ k, Geo.mom g k = 0) →
          ∀ k, Geo.mom (altSumM S g) k = 0 := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro g _ hg k; simpa [StairTC.altSumM_zero] using hg k
        | cons v S ih =>
          intro g hg h0 k
          rw [StairTC.altSumM_cons]
          have hfinS := StairTC.altSumM_support_finite S g hg
          exact (Geo.mom_dOp v _ hfinS k (fun j _ => ih g hg h0 j)).1 k (Nat.lt_succ_self k)
      exact hgen _ _ hfinTS hall
    rw [hpoly] at h0
    exact hRHS.2 (h0 M)
  let a := Nat.find hex
  have ha0 : ∀ k < a, Geo.mom (kTS μ ν lam) k = 0 := fun k hk => not_not.mp (Nat.find_min hex hk)
  have hane : Geo.mom (kTS μ ν lam) a ≠ 0 := Nat.find_spec hex
  have hLHS := mom_altSumM_least ((vtWts μ ν lam).map addDeg) hv_ne0
    (kTS μ ν lam) hfinTS a ha0 hane
  rw [hpoly, hcardL] at hLHS
  have ha_eq : a + 4 * lam.size = M := by
    rcases lt_trichotomy (a + 4 * lam.size) M with hlt | heq | hgt
    · exact absurd (hRHS.1 _ hlt) hLHS.2
    · exact heq
    · exact absurd (hLHS.1 _ hgt) hRHS.2
  have hle : 4 * lam.size ≤ M := by omega
  have hacTS : a = cTS := by omega
  rw [hacTS] at ha0 hane
  exact ⟨hle, ha0, hane, MultidegreeProofs.mdeg_eq_of_lowest_moment (wT' μ ν lam) _ cTS ha0 hane⟩

/-- At `q = 1 + α ε`, `t = 1 + ε` the monomial of Claim K is a power series in `ε` with constant
term `1`. -/
theorem macMono_limit (μ ν lam : YoungDiagram) :
    IsInt (ι (macMono macQ macT μ ν lam)) ∧ res (ι (macMono macQ macT μ ν lam)) = 1 := by
  have hpow : ∀ (x : L), IsInt x → res x = 1 → ∀ k : ℕ, IsInt (x ^ k) ∧ res (x ^ k) = 1 := by
    intro x hx hr k
    induction k with
    | zero => exact ⟨IsInt.one, res_one⟩
    | succ k ih =>
      rw [pow_succ]
      exact ⟨ih.1.mul hx, by rw [res_mul ih.1 hx, ih.2, hr, mul_one]⟩
  have hprod : ∀ {β : Type} (s : Finset β) (f : β → L),
      (∀ i ∈ s, IsInt (f i) ∧ res (f i) = 1) →
      IsInt (∏ i ∈ s, f i) ∧ res (∏ i ∈ s, f i) = 1 := by
    intro β s f hf
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨IsInt.one, res_one⟩
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact ⟨h1.1.mul h2.1, by rw [res_mul h1.1 h2.1, h1.2, h2.2, mul_one]⟩
  unfold macMono
  rw [map_mul, map_mul, map_prod, map_prod, map_prod]
  have h1 := hprod (β := ℕ × ℕ) μ.cells (fun c => ι (macQ ^ μ.arm c)) fun c _ => by
    rw [map_pow]; exact hpow _ isInt_ι_macQ res_ι_macQ _
  have h2 := hprod (β := ℕ × ℕ) ν.cells (fun c => ι (macQ ^ ν.arm c)) fun c _ => by
    rw [map_pow]; exact hpow _ isInt_ι_macQ res_ι_macQ _
  have h3 := hprod (β := ℕ × ℕ) lam.cells (fun c => ι (macT ^ (lam.leg c + 1))) fun c _ => by
    rw [map_pow]; exact hpow _ isInt_ι_macT res_ι_macT _
  exact ⟨(h1.1.mul h2.1).mul h3.1, by
    rw [res_mul (h1.1.mul h2.1) h3.1, res_mul h1.1 h2.1, h1.2, h2.2, h3.2, mul_one, mul_one]⟩

/-- **The Jack equality from Claim K.** For every triple `T = (μ, ν; λ)` with `|λ| = |μ| + |ν|`,
`[TC_T] = (-1)^|λ| g_T [V_T]` at `ε₁ = α`, `ε₂ = -1`, with both classes taken in the chart space.
The proof compares the coefficients of the lowest power of `ε` in Claim K (`unionMacAll`) at
`q = 1 + α ε`, `t = 1 + ε`. The library name for the result is `UnionCorr.unionJack`
(`UnionJackTheorem.lean`). It uses Theorems 1 and 2 of Haiman, through `unionMacAll`. -/
theorem unionJack_from_fk : UnionJack := by
  intro P hP μ ν lam hs
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  have hK := unionMacAll Q hQ μ ν lam hs
  by_cases hon : OnUnion μ ν lam
  · let M := Fintype.card (TVar μ ν lam)
    let N := lam.size
    let cTS := M - 4 * N
    let cTC := M - 2 * N
    obtain ⟨h4N, hTS0, _, hclassTS⟩ := kTS_least_moment μ ν lam hs
    have hcTC_eq : cTC = cTS + 2 * N := by omega
    have hwT'pos : IsPositiveGrading (wT' μ ν lam) :=
      isPositive_of_deg (wT' μ ν lam) (refineW_deg (wT μ ν lam) (wT_deg μ ν lam))
    have hdimTC : krullDim (tangentConeIdeal (unionIdeal μ ν lam)) = ((2 * N : ℕ) : WithBot ℕ∞) :=
      krullDim_tangentCone_unionIdeal μ ν lam hs hon
    have hTC_hom : IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) :=
      LinCone.tc_homogeneous μ ν lam
    have hTC_ne : tangentConeIdeal (unionIdeal μ ν lam) ≠ ⊤ := by
      intro htop
      have hsub : Subsingleton (MvPolynomial (TVar μ ν lam) ℂ ⧸
          tangentConeIdeal (unionIdeal μ ν lam)) :=
        Ideal.Quotient.subsingleton_iff.mpr htop
      have hbot : krullDim (tangentConeIdeal (unionIdeal μ ν lam)) = ⊥ :=
        Order.krullDim_eq_bot_iff.mpr (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hsub)
      rw [hbot] at hdimTC
      exact WithBot.bot_ne_coe hdimTC
    have hcTC_add : (cTC : WithBot ℕ∞) + krullDim (tangentConeIdeal (unionIdeal μ ν lam)) = M := by
      rw [hdimTC]
      exact_mod_cast Nat.sub_add_cancel (by omega : 2 * N ≤ M)
    obtain ⟨hTC0, _, hclassTC⟩ :=
      codim_moment_eq (wT' μ ν lam) hwT'pos (tangentConeIdeal (unionIdeal μ ν lam))
        hTC_hom hTC_ne cTC hcTC_add
    have hTS_hom : IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam)) :=
      StairTC.isHomogeneousIdeal_tangentConeIdeal TBasis.deg (wT μ ν lam) (wT_deg μ ν lam)
        _ (chartIdealT_homogeneous μ ν lam)
    have hfinTS : (Function.support (kTS μ ν lam)).Finite :=
      Geo.kPoly_support_finite (wT' μ ν lam) hwT'pos _ hTS_hom
    have hfinTC : (Function.support (kTC μ ν lam)).Finite :=
      Geo.kPoly_support_finite (wT' μ ν lam) hwT'pos _ hTC_hom
    obtain ⟨yTS, hyTS_int, hyTS_res, hyTS_eq⟩ := kEval_limit (kTS μ ν lam) hfinTS cTS hTS0
    obtain ⟨yTC, hyTC_int, hyTC_res, hyTC_eq⟩ := kEval_limit (kTC μ ν lam) hfinTC cTC hTC0
    obtain ⟨yP, hyP_int, hyP_res, hyP_eq⟩ := JackLimit.macPair_limit hQ hP hs.symm
    obtain ⟨hyM_int, hyM_res⟩ := macMono_limit μ ν lam
    have hι := congrArg ι hK
    rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, hyP_eq, hyTS_eq, hyTC_eq] at hι
    have heps_ne : (JackLimit.eps : L) ^ cTC ≠ 0 := pow_ne_zero cTC (by
      intro h0
      have := congrArg (fun x : L => x.coeff 1) h0
      simp [JackLimit.eps] at this)
    have hcancel : yP * yTS = (-1 : L) ^ N * ι (macMono macQ macT μ ν lam) * yTC := by
      apply mul_left_cancel₀ heps_ne
      calc JackLimit.eps ^ cTC * (yP * yTS)
          = JackLimit.eps ^ (2 * N) * yP * (JackLimit.eps ^ cTS * yTS) := by
              rw [hcTC_eq, pow_add]; ring
        _ = (-1) ^ N * ι (macMono macQ macT μ ν lam) * (JackLimit.eps ^ cTC * yTC) := hι
        _ = JackLimit.eps ^ cTC * ((-1) ^ N * ι (macMono macQ macT μ ν lam) * yTC) := by ring
    have hneg1_int : IsInt ((-1 : L) ^ N) ∧ res ((-1 : L) ^ N) = (-1 : K) ^ N := by
      induction N with
      | zero => exact ⟨IsInt.one, res_one⟩
      | succ k ih =>
        rw [pow_succ, pow_succ]
        have hm1 : IsInt (-1 : L) := IsInt.one.neg
        have hrm1 : res (-1 : L) = -1 := by rw [res_neg, res_one]
        exact ⟨ih.1.mul hm1, by rw [res_mul ih.1 hm1, ih.2, hrm1]⟩
    have hres := congrArg res hcancel
    rw [res_mul hyP_int hyTS_int, res_mul (hneg1_int.1.mul hyM_int) hyTC_int,
      res_mul hneg1_int.1 hyM_int, hyP_res, hyTS_res, hneg1_int.2, hyM_res, mul_one, hyTC_res] at hres
    have hTS_mdeg : ((cTS.factorial : K)⁻¹) * evalJack (Geo.mom (kTS μ ν lam) cTS) =
        (-1 : K) ^ cTS * evalJack (classTS μ ν lam) := by
      rw [hclassTS, MvPolynomial.smul_eq_C_mul, map_mul,
        show evalJack (C _) = algebraMap ℚ K _ from MvPolynomial.aeval_C _ _]
      simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
      change ((cTS.factorial : K)⁻¹) * evalJack (Geo.mom (kTS μ ν lam) cTS) =
        (-1 : K) ^ cTS * ((-1 : K) ^ cTS / (cTS.factorial : K) * evalJack (Geo.mom (kTS μ ν lam) cTS))
      have hsq : (-1 : K) ^ cTS * (-1 : K) ^ cTS = 1 := by
        rw [← mul_pow]; norm_num
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero cTS)]
      linear_combination (evalJack (Geo.mom (kTS μ ν lam) cTS)) * hsq.symm
    have hTC_mdeg : ((cTC.factorial : K)⁻¹) * evalJack (Geo.mom (kTC μ ν lam) cTC) =
        (-1 : K) ^ cTS * evalJack (classTC μ ν lam) := by
      change ((cTC.factorial : K)⁻¹) * evalJack (Geo.mom (kTC μ ν lam) cTC) =
        (-1 : K) ^ cTS * evalJack (mdeg (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)))
      rw [hclassTC, MvPolynomial.smul_eq_C_mul, map_mul,
        show evalJack (C _) = algebraMap ℚ K _ from MvPolynomial.aeval_C _ _]
      simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
      have heven : (-1 : K) ^ cTC = (-1 : K) ^ cTS := by
        rw [hcTC_eq, pow_add, Even.neg_one_pow (even_two_mul N), mul_one]
      rw [heven]
      have hsq : (-1 : K) ^ cTS * (-1 : K) ^ cTS = 1 := by
        rw [← mul_pow]; norm_num
      have hmom_eq : kMoment (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) cTC =
          Geo.mom (kTC μ ν lam) cTC := rfl
      rw [hmom_eq]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero cTC)]
      linear_combination (evalJack (Geo.mom (kTC μ ν lam) cTC)) * hsq.symm
    rw [hTS_mdeg, hTC_mdeg] at hres
    have hsign_ne : (-1 : K) ^ cTS ≠ 0 := pow_ne_zero _ (by norm_num)
    have hres' : jackPair jackAlpha P μ ν lam * evalJack (classTS μ ν lam) =
        (-1 : K) ^ N * evalJack (classTC μ ν lam) := by
      apply mul_left_cancel₀ hsign_ne
      linear_combination hres
    have hNsq : (-1 : K) ^ N * (-1 : K) ^ N = 1 := by rw [← mul_pow]; norm_num
    calc evalJack (classTC μ ν lam)
        = ((-1 : K) ^ N * (-1 : K) ^ N) * evalJack (classTC μ ν lam) := by rw [hNsq, one_mul]
      _ = (-1 : K) ^ N * ((-1 : K) ^ N * evalJack (classTC μ ν lam)) := by ring
      _ = (-1 : K) ^ N * (jackPair jackAlpha P μ ν lam * evalJack (classTS μ ν lam)) := by
            rw [← hres']
      _ = (-1 : K) ^ N * jackPair jackAlpha P μ ν lam * evalJack (classTS μ ν lam) := by ring
  · have htop : tangentConeIdeal (unionIdeal μ ν lam) = ⊤ :=
      FKProofs.tangentConeIdeal_eq_top_of_not_onUnion hon
    have hclass0 : classTC μ ν lam = 0 := by
      unfold classTC Geo.mdeg
      have hmom0 : ∀ k, Geo.kMoment (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) k = 0 := by
        intro k
        rw [htop]
        unfold Geo.kMoment Geo.kPoly
        have hhilb0 : ∀ γ, Geo.hilb (wT' μ ν lam) (⊤ : Ideal _) γ = 0 := fun γ =>
          Geo.KTheory.hilb_eq_zero_of_le _ ⊤ γ (fun _ _ => trivial)
        simp [hhilb0]
      simp [hmom0]
    have hpair0 : jackPair jackAlpha P μ ν lam = 0 := by
      rw [FKProofs.kEval_kTC_of_not_onUnion hon, mul_zero] at hK
      have hTS_ne : kEval macQ macT⁻¹ (kTS μ ν lam) ≠ 0 :=
        tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs
      have hmac0 : macPair macQ macT Q μ ν lam = 0 :=
        (mul_eq_zero.mp hK).resolve_right hTS_ne
      obtain ⟨yP, _, hyP_res, hyP_eq⟩ := JackLimit.macPair_limit hQ hP hs.symm
      rw [hmac0, map_zero] at hyP_eq
      have heps_ne : (JackLimit.eps : L) ^ (2 * lam.size) ≠ 0 := pow_ne_zero _ (by
        intro h0
        have := congrArg (fun x : L => x.coeff 1) h0
        simp [JackLimit.eps] at this)
      have hyP0 : yP = 0 := (mul_eq_zero.mp hyP_eq.symm).resolve_left heps_ne
      rw [← hyP_res, hyP0, res, HahnSeries.coeff_zero]
    rw [hclass0, map_zero, hpair0, mul_zero, zero_mul]

/-- **Statement F from Claim K.** It follows from `unionJack_from_fk` and `[V_T] ≠ 0`
(`tangentSpaceNonzero`) by `unionJackImpliesF`. The library name for the result is
`UnionCorr.statementF` (`UnionJackTheorem.lean`). -/
theorem statementF_from_fk : StatementF :=
  unionJackImpliesF tangentSpaceNonzero unionJack_from_fk

end Main

end

end JackFromFK

end UnionCorr
