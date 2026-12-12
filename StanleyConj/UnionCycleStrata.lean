import StanleyConj.UnionCycleLocus
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Punctual factors of a Hilbert–Chow stratum

For prescribed distinct residue points, an ordered spectrum with given
multiplicities splits into one punctual family at each support point.
We iterate the two-block splitting used in
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9).
This is the factorization needed before applying the punctual dimension
theorem in the stratum count of Appendix F.1, Step 2.
-/

open MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

variable {R : Type*} [CommRing R]

/-- Finite free plane families with the prescribed list of spectral points.
Their multiplication characteristic polynomials record every repetition. -/
abbrev spectrumFamilies {α : Type*} [Fintype α] (P : α → Fin 2 → R) :=
  {I : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum I P}

/-- A punctual factor of multiplicity `d` at the section `P`. All `d`
ordered labels coincide with `P`. Multiplicity zero gives the empty family. -/
abbrev punctualSpectrumFamilies (P : Fin 2 → R) (d : ℕ) :=
  spectrumFamilies (fun _ : Fin d => P)

/-- The ordered spectrum with `m i` copies of the section `P i`. This
description allows an input to have multiplicity zero at some of the
support points of the combined cycle. -/
abbrev groupedSpectrumFamilies {n : ℕ} (P : Fin n → Fin 2 → R) (m : Fin n → ℕ) :=
  spectrumFamilies (fun t : (i : Fin n) × Fin (m i) => P t.1)

/-- With an empty label set, the sole plane ideal having the prescribed
spectrum is the unit ideal. Cayley–Hamilton puts the empty product in the
ideal, and the zero quotient has characteristic polynomial one. -/
theorem hasOrderedSpectrum_empty_iff [Nontrivial R] {α : Type*} [Fintype α] [IsEmpty α]
    (I : Ideal (MvPolynomial (Fin 2) R)) (P : α → Fin 2 → R) : HasOrderedSpectrum I P ↔ I = ⊤ := by
  classical
  constructor
  · intro h
    apply (Ideal.eq_top_iff_one _).mpr
    simpa [blockEquation] using h.blockEquation_mem 0
  · rintro rfl
    let B := MvPolynomial (Fin 2) R ⧸ (⊤ : Ideal (MvPolynomial (Fin 2) R))
    have : Subsingleton B := Ideal.Quotient.subsingleton_iff.mpr rfl
    refine ⟨inferInstanceAs (Module.Finite R B), inferInstanceAs (Module.Free R B), ?_⟩
    intro f
    rw [show Algebra.lmul R B (Ideal.Quotient.mk ⊤ f) = 0 from Subsingleton.elim _ _]
    simp only [LinearMap.charpoly_zero, orderedPolynomial, Finset.univ_eq_empty, Finset.prod_empty]
    change Polynomial.X ^ Module.finrank R B = 1
    rw [Module.finrank_zero_of_subsingleton, pow_zero]

/-- A length-one family with prescribed point `P` is exactly the graph of
that section, even over a base with nilpotents. Cayley–Hamilton sends
`f - f(P)` to zero and the characteristic polynomial detects the constant
`f(P)` for every relation. -/
theorem hasOrderedSpectrum_one_iff [Nontrivial R] (I : Ideal (MvPolynomial (Fin 2) R)) (P : Fin 2 → R) :
    HasOrderedSpectrum I (fun _ : Fin 1 => P) ↔ I = RingHom.ker (aeval (R := R) P).toRingHom := by
  let t := aeval (R := R) P
  constructor
  · intro h
    let := h.finite
    let := h.free
    apply le_antisymm
    · intro f hf
      have hc := h.charpoly_eq f
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, LinearMap.charpoly_zero, h.finrank_eq] at hc
      simp only [Fintype.card_fin, pow_one, orderedPolynomial, Fin.prod_univ_one] at hc
      have hv := congrArg (Polynomial.eval 0) hc
      simpa [RingHom.mem_ker, aeval_eq_eval] using hv
    · intro f hf
      change eval P f = 0 at hf
      simpa only [blockEquation, Fin.prod_univ_one, hf, map_zero, sub_zero] using h.blockEquation_mem f
  · rintro rfl
    let J := RingHom.ker t.toRingHom
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := t) (fun c => ⟨C c, aeval_C _ _⟩)
    let := Module.Finite.equiv e.symm.toLinearEquiv
    let := Module.Free.of_equiv e.symm.toLinearEquiv
    refine ⟨‹Module.Finite R (_ ⧸ J)›, ‹Module.Free R (_ ⧸ J)›, fun f => ?_⟩
    refine (charpoly_lmul_congr e (Ideal.Quotient.mk J f)).trans ?_
    change (Algebra.lmul R R (t f)).charpoly = _
    have hd : Algebra.lmul R R (t f) = 0 - (-(t f)) • (1 : Module.End R R) := by
      apply LinearMap.ext
      intro r
      change t f * r = 0 - (-(t f)) * r
      simp
    rw [hd, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self]
    simp [t, orderedPolynomial, aeval_eq_eval, sub_eq_add_neg]

/-- Two enumerations giving the same characteristic polynomial for every
plane polynomial define the same families. The equivalence preserves the
underlying plane ideal. -/
private def spectrumFamiliesCongr {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Fin 2 → R) (Q : β → Fin 2 → R)
    (h : ∀ f, orderedPolynomial P f = orderedPolynomial Q f) : spectrumFamilies P ≃ spectrumFamilies Q :=
  Equiv.subtypeEquivRight fun _ =>
    ⟨fun a => ⟨a.finite, a.free, fun f => (a.charpoly_eq f).trans (h f)⟩,
     fun a => ⟨a.finite, a.free, fun f => (a.charpoly_eq f).trans (h f).symm⟩⟩

/-- Translate plane coordinates by the section `P`, sending `Xᵢ` to
`Xᵢ + Pᵢ`. Applying this substitution to a family ideal moves its support
by `-P`; the inverse substitution adds the section back. -/
def planeTranslation (P : Fin 2 → R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R := by
  let τ (Q : Fin 2 → R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    aeval fun i => X i + C (Q i)
  have h (Q : Fin 2 → R) : (τ Q).comp (τ (-Q)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [τ]
  exact AlgEquiv.ofAlgHom (τ P) (τ (-P)) (h P) (by simpa using h (-P))

/-- Evaluating a translated polynomial at the origin recovers evaluation at
the translating section. This is the identity on spectral points needed for
the relative punctual-fibre comparison. -/
theorem eval_zero_planeTranslation (P : Fin 2 → R) (f : MvPolynomial (Fin 2) R) :
    eval 0 (planeTranslation P f) = eval P f := by
  have h : (aeval (R := R) (0 : Fin 2 → R)).comp (planeTranslation P).toAlgHom = aeval P := by
    apply MvPolynomial.algHom_ext
    intro i
    change aeval (R := R) (0 : Fin 2 → R) ((aeval (fun j => X j + C (P j))) (X i)) = _
    simp
  exact DFunLike.congr_fun h f

/-- A change of plane coordinates transports a prescribed spectrum when
evaluation after the change agrees label by label. The quotient algebras
are isomorphic and their multiplication operators are conjugate. -/
theorem HasOrderedSpectrum.map_planeEquiv {α : Type*} [Fintype α] {P Q : α → Fin 2 → R}
    {I : Ideal (MvPolynomial (Fin 2) R)} (h : HasOrderedSpectrum I P)
    (e : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R)
    (he : ∀ i f, eval (Q i) (e f) = eval (P i) f) :
    HasOrderedSpectrum (I.map e.toRingEquiv.toRingHom) Q := by
  let J := I.map e.toRingEquiv.toRingHom
  let E := Ideal.quotientEquivAlg I J e rfl
  let := h.finite
  let := h.free
  let := Module.Finite.equiv E.toLinearEquiv
  let := Module.Free.of_equiv E.toLinearEquiv
  refine ⟨‹Module.Finite R (_ ⧸ J)›, ‹Module.Free R (_ ⧸ J)›, ?_⟩
  intro v
  obtain ⟨f, rfl⟩ := e.surjective v
  change (Algebra.lmul R _ (E (Ideal.Quotient.mk I f))).charpoly = _
  rw [← charpoly_lmul_congr, h.charpoly_eq]
  simp only [orderedPolynomial, he]

/-- Translation identifies the punctual families of a given length at any
section with those at the origin, over any commutative base. Combined with
splitting, this makes all punctual factors independent of the positions of
the support points. -/
def punctualSpectrumOriginEquiv (P : Fin 2 → R) (d : ℕ) :
    punctualSpectrumFamilies P d ≃ punctualSpectrumFamilies (0 : Fin 2 → R) d := by
  let e := planeTranslation P
  let E := (Ideal.relIsoOfBijective e.toRingEquiv.toRingHom e.bijective).symm
  refine Equiv.subtypeEquiv E.toEquiv fun I => ⟨fun h => h.map_planeEquiv e
    (fun _ f => eval_zero_planeTranslation P f), fun h => ?_⟩
  have hc (i : Fin d) (f : MvPolynomial (Fin 2) R) : eval P (e.symm f) = eval 0 f := by
    rw [← eval_zero_planeTranslation P, show planeTranslation P (e.symm f) = f from e.apply_symm_apply f]
  have ht := h.map_planeEquiv (Q := fun _ => P) e.symm hc
  have hi : (E I).map e.symm.toRingEquiv.toRingHom = I := by
    change (I.map e.toRingEquiv.toRingHom).map e.symm.toRingEquiv.toRingHom = I
    rw [Ideal.map_map, show e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom =
      RingHom.id _ from RingHom.ext (fun f => e.symm_apply_apply f), Ideal.map_id]
  exact hi ▸ ht

variable [IsLocalRing R] [Algebra ℂ R]

/-- Over a local complex algebra, a family with prescribed multiplicities
at sections with pairwise distinct residues splits into its punctual factors.
Their disjoint union is the inverse. The residue hypothesis ensures a
separating coordinate at each split, including for nonreduced test rings.
This iterates the disjoint-family construction of
[Haiman, Lemma 3.3.1](https://arxiv.org/pdf/math/0010246v2#page=9). -/
def groupedSpectrumEquivPunctual {n : ℕ} (P : Fin n → Fin 2 → R) (m : Fin n → ℕ)
    (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i)) :
    groupedSpectrumFamilies P m ≃ ((i : Fin n) → punctualSpectrumFamilies (P i) (m i)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ i => i.elim0, fun _ => ⟨⊤, (hasOrderedSpectrum_empty_iff _ _).mpr rfl⟩, ?_, ?_⟩
    · intro I
      exact Subtype.ext ((hasOrderedSpectrum_empty_iff _ _).mp I.2).symm
    · exact fun _ => Subsingleton.elim _ _
  | succ n ih =>
    let A := fun _ : Fin (m 0) => P 0
    let B := fun t : (i : Fin n) × Fin (m i.succ) => P t.1.succ
    let e := spectrumFamiliesCongr (fun t : (i : Fin (n+1)) × Fin (m i) => P t.1)
      (Sum.elim A B) fun f => by
        rw [orderedPolynomial_sumElim]
        simp only [orderedPolynomial, Fintype.prod_sigma, Fin.prod_univ_succ, A, B]
    let d := orderedSpectrumProductOfDisjoint ℂ A B fun _ j h =>
      Fin.succ_ne_zero j.1 (hP h).symm
    let tail := ih (fun i => P i.succ) (fun i => m i.succ) (hP.comp (Fin.succ_injective n))
    exact e.trans (d.trans ((Equiv.prodCongr (Equiv.refl _) tail).trans (Fin.consEquiv (fun i => punctualSpectrumFamilies (P i) (m i)))))

/-- The inverse of the punctual factorization takes the intersection of the
factor ideals. This specifies the disjoint-union operation independently of
the separating polynomials chosen in the construction. -/
theorem groupedSpectrumEquivPunctual_symm_ideal {n : ℕ} (P : Fin n → Fin 2 → R) (m : Fin n → ℕ)
    (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i))
    (J : (i : Fin n) → punctualSpectrumFamilies (P i) (m i)) :
    ((groupedSpectrumEquivPunctual P m hP).symm J).1 = ⨅ i, (J i).1 := by
  induction n with
  | zero => exact (iInf_of_empty _).symm
  | succ n ih =>
    change (J 0).1 ⊓ ((groupedSpectrumEquivPunctual (fun i => P i.succ) (fun i => m i.succ)
      (hP.comp (Fin.succ_injective n))).symm (fun i => J i.succ)).1 = _
    rw [ih]
    exact le_antisymm (le_iInf (Fin.cases inf_le_left (fun i => inf_le_right.trans (iInf_le _ i))))
      (le_inf (iInf_le _ 0) (le_iInf (fun i => iInf_le _ i.succ)))

/-- On the simple-spectrum stratum the unique family ideal is the
intersection of the section ideals, with zero-multiplicity sections omitted.
This describes infinitesimal families over local complex algebras as well as
closed points. -/
theorem groupedSpectrum_ideal_of_simple {n : ℕ} (P : Fin n → Fin 2 → R) (m : Fin n → ℕ)
    (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i)) (hm : ∀ i, m i ≤ 1)
    (I : groupedSpectrumFamilies P m) :
    I.val = ⨅ i, if m i = 0 then ⊤ else RingHom.ker (aeval (R := R) (P i)).toRingHom := by
  let e := groupedSpectrumEquivPunctual P m hP
  have h := groupedSpectrumEquivPunctual_symm_ideal P m hP (e I)
  change (e.symm (e I)).val = _ at h
  rw [e.symm_apply_apply] at h
  rw [h]
  congr 1
  funext i
  have hi := (e I i).property
  by_cases hz : m i = 0
  · rw [if_pos hz]
    exact (hasOrderedSpectrum_empty_iff _ (fun _ : Fin 0 => P i)).mp (hz ▸ hi)
  · rw [if_neg hz]
    have he : m i = 1 := by have := hm i; omega
    exact (hasOrderedSpectrum_one_iff _ _).mp (he ▸ hi)

/-- For an ordered configuration of sections with distinct residues over a
local complex algebra, suppose every point occurs at most once in the sum
of the input spectra. Any output with that sum is the scheme-theoretic
union of the inputs. This identifies the output ideal on the simple-spectrum
stratum over infinitesimal bases as well as over the complex numbers. -/
theorem groupedSpectrum_simple_union {n : ℕ} (P : Fin n → Fin 2 → R) (a b : Fin n → ℕ)
    (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i))
    (hs : ∀ i, a i + b i ≤ 1) (I₁ : groupedSpectrumFamilies P a)
    (I₂ : groupedSpectrumFamilies P b) (I : groupedSpectrumFamilies P (fun i => a i + b i)) :
    I.val = I₁.val ⊓ I₂.val := by
  have ha (i) : a i ≤ 1 := by have := hs i; omega
  have hb (i) : b i ≤ 1 := by have := hs i; omega
  rw [groupedSpectrum_ideal_of_simple P _ hP hs I, groupedSpectrum_ideal_of_simple P a hP ha I₁,
    groupedSpectrum_ideal_of_simple P b hP hb I₂, ← iInf_inf_eq]
  congr 1
  funext i
  by_cases h₁ : a i = 0 <;> by_cases h₂ : b i = 0 <;> simp [h₁, h₂]

/-- An ordered configuration of sections of the plane with distinct images
in the residue field. It parametrizes the moving support of a stratum over
a local base. -/
abbrev distinctSupportSections (R : Type*) [CommRing R] [IsLocalRing R] (k : ℕ) :=
  {P : Fin k → Fin 2 → R // Function.Injective (fun i => IsLocalRing.residue R ∘ P i)}

/-- For fixed input multiplicities, triples of plane families with a specified
ordered configuration and additive cycles are parametrized by that configuration
and three products of punctual families at the origin. This is a bijection
on families over each local complex algebra. It supplies the factors in the
dimension count before taking reduced schemes. -/
def cycleStratumFamiliesEquiv {k : ℕ} (a b : Fin k → ℕ) :
    ((P : distinctSupportSections R k) ×
      (groupedSpectrumFamilies P.val a × groupedSpectrumFamilies P.val b ×
        groupedSpectrumFamilies P.val (fun i => a i + b i))) ≃
    distinctSupportSections R k ×
      ((i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (a i)) ×
      ((i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (b i)) ×
      ((i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (a i + b i)) := by
  let factor (P : distinctSupportSections R k) (m : Fin k → ℕ) :=
    (groupedSpectrumEquivPunctual P.val m P.property).trans
      (Equiv.piCongrRight fun i => punctualSpectrumOriginEquiv (P.val i) (m i))
  exact Equiv.sigmaEquivProdOfEquiv fun P => Equiv.prodCongr (factor P a)
    (Equiv.prodCongr (factor P b) (factor P (fun i => a i + b i)))

section ChartStrata
variable {F : Type*} [Field F] [IsAlgClosed F] [Algebra ℂ F] [CharZero F]
variable {ρ μ ν lam : YoungDiagram} {n : ℕ}

/-- For a Hilbert-chart point over an algebraically closed complex extension field the multiplicities of a prescribed
ordered spectrum can be tested by weighted sums of polynomial evaluations
over the support sections. The trace on the chart records local lengths as
in [Haiman, Proposition 3.2.3](https://arxiv.org/pdf/math/0010246v2#page=9). -/
theorem groupedSpectrum_iff_cycle_sums (p : ChartRing ρ →ₐ[ℂ] F) (P : Fin n → Fin 2 → F) (m : Fin n → ℕ) :
    HasOrderedSpectrum (chartFamilyEquiv ρ p).1 (fun t : (i : Fin n) × Fin (m i) => P t.1) ↔
      ∀ f : MvPolynomial (Fin 2) F, ((chartSupportCycle p).map (fun x => eval x f)).sum = ∑ i, m i • eval (P i) f := by
  rw [show (chartFamilyEquiv ρ p).1 = pointIdeal ρ (chartHomEquiv ρ p).1 from rfl,
    hasOrderedSpectrum_pointIdeal_iff (chartHomEquiv ρ p).2, charpoly_eq_iff_trace_eq]
  simp only [sum_eval_chartSupportCycle, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

omit [IsAlgClosed F] [CharZero F] in
/-- Over any field extension of ℂ the multiplicities of a grouped spectrum
sum to the size of the chart diagram. Both numbers are the dimension of the
plane quotient, computed from the spectrum and from the monomial basis. -/
theorem sum_grouped_multiplicities (p : ChartRing ρ →ₐ[ℂ] F) (P : Fin n → Fin 2 → F) (m : Fin n → ℕ)
    (h : HasOrderedSpectrum (chartFamilyEquiv ρ p).1 (fun t : (i : Fin n) × Fin (m i) => P t.1)) :
    ∑ i, m i = ρ.size := by
  have he := h.finrank_eq.symm.trans (Module.finrank_eq_card_basis (chartFamilyEquiv ρ p).2.basis)
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, YoungDiagram.size] using he

/-- Once the input multiplicities at a common list of points have been
fixed, cycle addition is precisely the condition that the output has the
pointwise sums of those multiplicities. This identifies the output family
in the three punctual factors of the stratum. -/
theorem cycle_add_iff_grouped_output (p : ChartRing lam →ₐ[ℂ] F)
    (p₁ : ChartRing μ →ₐ[ℂ] F) (p₂ : ChartRing ν →ₐ[ℂ] F) (P : Fin n → Fin 2 → F) (a b : Fin n → ℕ)
    (ha : HasOrderedSpectrum (chartFamilyEquiv μ p₁).1 (fun t : (i : Fin n) × Fin (a i) => P t.1))
    (hb : HasOrderedSpectrum (chartFamilyEquiv ν p₂).1 (fun t : (i : Fin n) × Fin (b i) => P t.1)) :
    chartSupportCycle p = chartSupportCycle p₁ + chartSupportCycle p₂ ↔
      HasOrderedSpectrum (chartFamilyEquiv lam p).1 (fun t : (i : Fin n) × Fin (a i + b i) => P t.1) := by
  rw [groupedSpectrum_iff_cycle_sums p P (fun i => a i + b i)]
  have h (f : MvPolynomial (Fin 2) F) : ((chartSupportCycle p₁ + chartSupportCycle p₂).map (fun x => eval x f)).sum =
      ∑ i, (a i + b i) • eval (P i) f := by
    rw [Multiset.map_add, Multiset.sum_add, (groupedSpectrum_iff_cycle_sums p₁ P a).mp ha,
      (groupedSpectrum_iff_cycle_sums p₂ P b).mp hb]
    simp only [add_nsmul, Finset.sum_add_distrib]
  exact ⟨fun he f => he ▸ h f, fun he => cycle_eq_of_sum_eval_eq _ _ fun f => (he f).trans (h f).symm⟩

omit [IsAlgClosed F] [Algebra ℂ F] [CharZero F] in
/-- Enumerating a finite set containing the support of a multiset computes
every sum by weighting the enumerated points by their multiplicities.
The extra points have weight zero. -/
private theorem sum_eval_enumerated_support {α : Type*} [DecidableEq α] (Z : Multiset α)
    (s : Finset α) (hs : Z.toFinset ⊆ s) (f : α → F) :
    (Z.map f).sum = ∑ i : Fin s.card, Z.count (s.equivFin.symm i).val • f (s.equivFin.symm i).val := by
  rw [Finset.sum_multiset_map_count]
  calc
    _ = ∑ a ∈ s, Z.count a • f a := Finset.sum_subset hs fun x _ hx => by
      rw [Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h)), zero_smul]
    _ = ∑ x : s, Z.count x.val • f x.val := (Finset.sum_attach s _).symm
    _ = _ := (s.equivFin.symm.sum_comp (fun x : s => Z.count x.val • f x.val)).symm

/-- Every pair of Hilbert-chart points over an algebraically closed complex extension field occurs in one of the prescribed
multiplicity strata. The sections enumerate the union of the input supports,
so they are distinct and at least one multiplicity at each section is positive.
This also covers the empty pair, with zero sections. -/
theorem exists_grouped_input_spectra (p₁ : ChartRing μ →ₐ[ℂ] F) (p₂ : ChartRing ν →ₐ[ℂ] F) :
    ∃ (k : ℕ) (P : Fin k → Fin 2 → F) (a b : Fin k → ℕ), Function.Injective P ∧
      (∀ i, 0 < a i + b i) ∧
      HasOrderedSpectrum (chartFamilyEquiv μ p₁).1 (fun t : (i : Fin k) × Fin (a i) => P t.1) ∧
      HasOrderedSpectrum (chartFamilyEquiv ν p₂).1 (fun t : (i : Fin k) × Fin (b i) => P t.1) := by
  classical
  let Z := chartSupportCycle p₁
  let W := chartSupportCycle p₂
  let s := Z.toFinset ∪ W.toFinset
  let P (i : Fin s.card) := (s.equivFin.symm i).val
  refine ⟨s.card, P, fun i => Z.count (P i), fun i => W.count (P i),
    Subtype.val_injective.comp s.equivFin.symm.injective, ?_, ?_, ?_⟩
  · intro i
    change 0 < Z.count (P i) + W.count (P i)
    rcases Finset.mem_union.mp (s.equivFin.symm i).property with h | h
    · have : 0 < Z.count (P i) := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)
      omega
    · have : 0 < W.count (P i) := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)
      omega
  · exact (groupedSpectrum_iff_cycle_sums p₁ P _).mpr fun f =>
      sum_eval_enumerated_support Z s Finset.subset_union_left (fun x => eval x f)
  · exact (groupedSpectrum_iff_cycle_sums p₂ P _).mpr fun f =>
      sum_eval_enumerated_support W s Finset.subset_union_right (fun x => eval x f)
end ChartStrata

/-- The stratum parameter count loses one dimension for each point shared by
the inputs. Its summands are two moving-point coordinates and the punctual
dimensions for multiplicities `aᵢ`, `bᵢ`, and `aᵢ+bᵢ`. The geometric
dimension of a positive-length reduced punctual fibre is the input from
[Briançon, Corollaire V.3.3](https://doi.org/10.1007/BF01390164).
This equality evaluates the count used in Appendix F.1, Step 2. -/
theorem cycleStratum_parameterCount_add_shared {k : ℕ} (a b : Fin k → ℕ) (h : ∀ i, 0 < a i + b i) :
    (∑ i, (2 + (a i - 1) + (b i - 1) + (a i + b i - 1))) +
        (Finset.univ.filter (fun i => 0 < a i ∧ 0 < b i)).card = 2 * ∑ i, (a i + b i) := by
  have hcard : (Finset.univ.filter (fun i => 0 < a i ∧ 0 < b i)).card =
      ∑ i, if 0 < a i ∧ 0 < b i then 1 else 0 :=
    (Finset.sum_boole (R := ℕ) _ _).symm
  rw [hcard, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := h i
  split_ifs <;> omega

end
end UnionCorr.Isospectral
