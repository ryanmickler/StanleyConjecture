import StanleyConj.UnionFibreAmplitude
import Mathlib.RingTheory.Depth.Rees

/-!
# The local acyclicity argument for the restriction kernel

In Step 3 of Theorem F.1 of the union correspondence note, localize a finite free complex
at a minimal point of the support of its positive homology. There the positive homology has
finite length. The acyclicity lemma of Peskine and Szpiro
([*Dimension projective finie et cohomologie locale*, I, Lemma 1.8](https://numdam.org/articles/10.1007/BF02685877/),
also [Stacks Project, Tag 00N0](https://stacks.math.columbia.edu/tag/00N0))
forces that homology to vanish under the termwise depth inequalities.

We express depth bounds by vanishing of Ext from the residue field, as in the
[Stacks Project, Tag 00LW](https://stacks.math.columbia.edu/tag/00LW). Descending through
the complex also gives the depth bound at degree zero used for the Cohen–Macaulay conclusion.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace UnionCorr.Isospectral

noncomputable section

variable {R : Type} [CommRing R]

/-- Over a local ring, if Ext from the residue field vanishes in a given degree, Ext from
every finite-length module vanishes in that degree. Every simple factor is the residue
field, and the contravariant long exact sequence passes the vanishing through extensions. -/
theorem subsingleton_ext_finiteLength_of_residue [IsLocalRing R] (T : ModuleCat R) (j : ℕ)
    (hk : Subsingleton (Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) T j))
    (M : Type) [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Subsingleton (Ext (ModuleCat.of R M) T j) := by
  induction hM with
  | @of_subsingleton M _ _ _ =>
    have hz : IsZero (ModuleCat.of R M) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    apply subsingleton_of_forall_eq 0
    intro x
    rw [← x.mk₀_id_comp, hz.eq_zero_of_src (𝟙 _), Ext.mk₀_zero, Ext.zero_comp]
  | @of_simple_quotient M _ _ N hQ _ ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hQ
    obtain rfl := IsLocalRing.eq_maximalIdeal hI
    let u := ((extFunctor j).mapIso e.toModuleIso.op).app T
    have hq : Subsingleton (Ext (ModuleCat.of R (M ⧸ N)) T j) :=
      u.addCommGroupIsoToAddEquiv.subsingleton_congr.mp hk
    have hex : Function.Exact N.subtype N.mkQ := fun x => by simp
    let S := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ hex.linearMap_comp_eq_zero
    have hS := ModuleCat.shortComplex_shortExact S hex N.injective_subtype N.mkQ_surjective
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS T x
      (show (Ext.mk₀ S.f).comp x (zero_add j) = 0 from @Subsingleton.elim _ ih _ _)
    rw [show y = 0 from @Subsingleton.elim _ hq _ _, Ext.comp_zero]

variable (L : ChainComplex (ModuleCat.{0} R) ℕ)

/-- When homology in degree `i+1` vanishes, the differential gives a short exact sequence
from the opcycles in degree `i+1` through the term in degree `i` to its opcycles. Here
opcycles are the quotient of the term by incoming boundaries. -/
private theorem shortExact_opcycles_of_isZero_homology (i : ℕ) (hz : IsZero (L.homology (i + 1))) :
    (ShortComplex.mk (L.fromOpcycles (i + 1) i) (L.pOpcycles i) (by
      rw [← cancel_epi (L.pOpcycles (i + 1)), ← Category.assoc, L.p_fromOpcycles,
        L.d_pOpcycles, comp_zero])).ShortExact := by
  have hm : Mono (L.fromOpcycles (i + 1) i) :=
    Preadditive.mono_of_isZero_kernel' _ (L.homologyIsKernel (i + 1) i (by simp)) hz
  refine ShortComplex.ShortExact.mk' ?_ hm (inferInstanceAs (Epi (L.pOpcycles i)))
  apply ShortComplex.exact_of_g_is_cokernel
  apply CokernelCofork.IsColimit.ofπ'
  intro A k hk
  refine ⟨L.descOpcycles k (i + 1) (by simp) ?_, L.p_descOpcycles ..⟩
  rw [← L.p_fromOpcycles (i + 1) i, Category.assoc, hk, comp_zero]

/-- In a bounded complex with finite-length positive homology, depth at least `c+i` in
each term of degree `i` forces exactness in positive degrees and depth at least `c` in
degree zero. The bounds are expressed by Ext from the residue field. Taking `c=0` is
the finite-length acyclicity lemma of Peskine–Szpiro (Lemma 1.8). -/
theorem kernel_acyclicity_and_depth [IsLocalRing R] (n c : ℕ)
    (hb : ∀ i, n < i → IsZero (L.X i))
    (hf : ∀ i, 0 < i → IsFiniteLength R (L.homology i))
    (hd : ∀ i ≤ n, ∀ j < c + i,
      Subsingleton (Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) (L.X i) j)) :
    (∀ i, 0 < i → L.ExactAt i) ∧
      ∀ j < c, Subsingleton (Ext (ModuleCat.of R (IsLocalRing.ResidueField R)) (L.homology 0) j) := by
  let k := ModuleCat.of R (IsLocalRing.ResidueField R)
  have off (i : ℕ) (hi : n < i) : IsZero (L.opcycles i) :=
    IsZero.of_epi_eq_zero _ ((hb i hi).eq_zero_of_src (L.pOpcycles i))
  have kill (i : ℕ) (hi : 0 < i) (h : Subsingleton (Ext k (L.opcycles i) 0)) :
      IsZero (L.homology i) := by
    have h' := subsingleton_ext_finiteLength_of_residue (L.opcycles i) 0 h _ (hf i hi)
    apply IsZero.of_mono_eq_zero (L.homologyι i)
    exact (Ext.mk₀_bijective _ _).1 (Subsingleton.elim _ _)
  have descent (i : ℕ) (hi : i ≤ n + 1) :
      ∀ j < c + i, Subsingleton (Ext k (L.opcycles i) j) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro j _
      apply subsingleton_of_forall_eq 0
      intro x
      rw [← x.comp_mk₀_id, (off _ (Nat.lt_succ_self n)).eq_zero_of_tgt (𝟙 _),
        Ext.mk₀_zero, Ext.comp_zero]
    | of_succ i hi ih =>
      have hz := kill (i + 1) (by omega) (ih 0 (by omega))
      have hS := shortExact_opcycles_of_isZero_homology L i hz
      intro j hj
      have h₁ := ih (j + 1) (by omega)
      have h₂ := hd i (by omega) j hj
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ k hS x rfl
        (show x.comp hS.extClass rfl = 0 from @Subsingleton.elim _ h₁ _ _)
      rw [show y = 0 from @Subsingleton.elim _ h₂ _ _, Ext.zero_comp]
  constructor
  · intro i hi
    rw [L.exactAt_iff_isZero_homology]
    by_cases hin : i ≤ n + 1
    · exact kill i hi (descent i hin 0 (by omega))
    · exact IsZero.of_mono_eq_zero _ ((off i (by omega)).eq_zero_of_tgt (L.homologyι i))
  · intro j hj
    let u := (extFunctorObj k j).mapIso L.isoHomologyι₀
    exact u.addCommGroupIsoToAddEquiv.subsingleton_congr.mpr (descent 0 (by omega) j (by omega))

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

variable [IsLocalRing R]

/-- The residue field is supported exactly at the closed point of the local spectrum. -/
private theorem support_residueField :
    Module.support R (ResidueField R) = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
  rw [Module.support_eq_zeroLocus]
  change PrimeSpectrum.zeroLocus (R := R) (Module.annihilator R (R ⧸ maximalIdeal R)) = _
  rw [Ideal.annihilator_quotient]

/-- Nakayama's lemma makes the closed fibre of a nonzero finite module nonzero. -/
private theorem maximalIdeal_smul_lt_top (M : ModuleCat R) [Module.Finite R M] [Nontrivial M] :
    maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
  (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    (maximalIdeal_le_jacobson (Module.annihilator R M))).symm.lt_top

variable [IsNoetherianRing R]

/-- A regular sequence on the local ring gives the same lower Ext-vanishing bound on
every finite flat term. Flat base change preserves successive nonzerodivisors, and the
Rees characterization of depth converts this sequence into vanishing from the residue field. -/
private theorem subsingleton_ext_residue_of_flat (M : ModuleCat R) [Module.Finite R M]
    [Module.Flat R M] (rs : List R) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (reg : IsWeaklyRegular R rs) (j : ℕ) (hj : j < rs.length) :
    Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M j) := by
  rcases subsingleton_or_nontrivial M with h | h
  · have hz : IsZero M := ModuleCat.isZero_iff_subsingleton.mpr h
    apply subsingleton_of_forall_eq 0
    intro x
    rw [← x.comp_mk₀_id, hz.eq_zero_of_tgt (𝟙 _), Ext.mk₀_zero, Ext.comp_zero]
  · have hM := ((TensorProduct.lid R M).isWeaklyRegular_congr rs).mp
      (reg.isWeaklyRegular_rTensor (M₂ := M))
    exact ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R)
      (ModuleCat.of R (ResidueField R)) (support_residueField (R := R)).subset
      M (maximalIdeal_smul_lt_top M) rs mem
      ((isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal mem).mpr hM) j hj

/-- Let a finite flat complex over a Noetherian local ring be supported in degrees
`0,…,n`, with finite-length positive homology. If the maximal ideal contains a ring
regular sequence of length `d ≥ n`, the complex is exact in positive degrees and its
nonzero degree-zero homology has a regular sequence of length `d - n`.
In Appendix F.1, Step 3, the first conclusion applies at a minimal point of the support
of positive homology. After exactness is known, the second applies at closed points. -/
theorem kernel_acyclicity_of_flat_terms (n : ℕ) (rs : List R)
    (mem : ∀ r ∈ rs, r ∈ maximalIdeal R) (reg : IsWeaklyRegular R rs) (hn : n ≤ rs.length)
    (hb : ∀ i, n < i → IsZero (L.X i))
    (hf : ∀ i, 0 < i → IsFiniteLength R (L.homology i))
    (hfin : ∀ i ≤ n, Module.Finite R (L.X i)) (hflat : ∀ i ≤ n, Module.Flat R (L.X i)) :
    (∀ i, 0 < i → L.ExactAt i) ∧ (Nontrivial (L.homology 0) →
      ∃ s : List R, s.length = rs.length - n ∧ (∀ r ∈ s, r ∈ maximalIdeal R) ∧
        IsRegular (L.homology 0) s) := by
  obtain ⟨hex, hdepth⟩ := kernel_acyclicity_and_depth L n (rs.length - n) hb hf (by
    intro i hi j hj
    let := hfin i hi
    let := hflat i hi
    exact subsingleton_ext_residue_of_flat (L.X i) rs mem reg j (by omega))
  refine ⟨hex, fun _ => ?_⟩
  let := hfin 0 (Nat.zero_le n)
  let g := L.pOpcycles 0 ≫ L.isoHomologyι₀.inv
  have : Module.Finite R (L.homology 0) :=
    Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp inferInstance)
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) _
    (L.homology 0) (maximalIdeal_smul_lt_top _) (ModuleCat.of R (ResidueField R))
    support_residueField hdepth

end
end UnionCorr.Isospectral
