import StanleyConj.WGAFlatT1
import StanleyConj.WGAFlatFibre

/-!
# Window germ note: Lemma 4.2 (ii) without completions (`reducedTransfer`)

Proves Lemma 4.2 (ii) of `window_germ_algebraic.tex` (version of 8 December 2026, ours,
unpublished, called the note below) by the route of Remark `rem:nocompl`, in the form
`ReducedTransfer` (`WGAFlatDefs.lean`) that the proof of Proposition 6.1 uses. The Stacks Project
(version of 14 July 2026) is used through `WGAFlatStacks.lean`: Lemmas 10.106.3, 10.99.3, 10.140.2,
10.137.16, 10.163.7 (tags 00NQ, 00MG, 00TS, 00TF, 033B).

Notation: `R = ℂ[α]/𝔧`, `S = ℂ[α ⊕ β]/𝔞` (`RingS`, an `R`-algebra of finite presentation),
`q ⊂ S` the maximal ideal of the point `p = (a, b)` (`primeS`), `𝔪_a = ptIdealQ 𝔧 a` the maximal
ideal of `a` in `R`, `S/𝔪_a S` the fibre and `q/𝔪_a S` its maximal ideal at `p` (`primeF`).

* `flat_locS`: `S_q` is flat over `R` (from `flat_quotC`).
* `regular_fibre`: the local ring of the fibre at `q/𝔪_a S` is regular (Stacks 00NQ, through
  `fibreEquiv`).
* `smooth_at_primeS`: `R → S` is smooth at `q` (Stacks 00TS and 00TF).
* `reducedTransfer_of_isAlgClosed : ReducedTransfer` from `IsAlgClosed ℂ` (Stacks 033B); the
  statement `reducedTransfer` is in `WGAFlat.lean`.
-/

open MvPolynomial IsLocalRing

namespace UnionCorr

namespace WGA

noncomputable section

-- In Mathlib v4.33.1, the quotients and localizations of `RingS 𝔧 𝔠 f` need nested instance
-- problems for `HasQuotient`, `Algebra` and `Semiring`; Mathlib itself builds with depth 3.
set_option maxSynthPendingDepth 3

section Setting

variable {α β : Type} [Fintype α] [Fintype β] (𝔧 : Ideal (MvPolynomial α ℂ))
  (𝔠 : Ideal (MvPolynomial β ℂ)) {r : ℕ} (f : Fin r → MvPolynomial (α ⊕ β) ℂ) (a : α → ℂ)
  (b : β → ℂ)

omit [Fintype α] [Fintype β] in
theorem idealJ_le [h𝔧 : Fact (𝔧 ≤ ptIdeal a)] [h𝔠 : Fact (𝔠 ≤ ptIdeal b)]
    (hf : ∀ i, eval (Sum.elim a b) (f i) = 0) :
    idealJ 𝔧 𝔠 f ≤ ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b) := by
  rw [idealJ, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact (mk_mem_ptIdealQ_iff (idealK_le h𝔧.out h𝔠.out) _).mpr (hf i)

instance factJ [Fact (𝔧 ≤ ptIdeal a)] [Fact (𝔠 ≤ ptIdeal b)]
    [hf : Fact (∀ i, eval (Sum.elim a b) (f i) = 0)] :
    Fact (idealJ 𝔧 𝔠 f ≤ ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b)) :=
  ⟨idealJ_le 𝔧 𝔠 f a b hf.out⟩

/-- The maximal ideal `q` of `S = ℂ[α ⊕ β]/𝔞` at the point `p = (a, b)`. -/
def primeS : Ideal (RingS 𝔧 𝔠 f) :=
  (ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b)).map (Ideal.Quotient.mk (idealJ 𝔧 𝔠 f))

variable [h𝔧 : Fact (𝔧 ≤ ptIdeal a)] [h𝔠 : Fact (𝔠 ≤ ptIdeal b)]
  [hf : Fact (∀ i, eval (Sum.elim a b) (f i) = 0)]

instance primeS.isPrime : (primeS 𝔧 𝔠 f a b).IsPrime :=
  map_mk_isPrime _ _

omit [Fintype α] [Fintype β] in
theorem mem_primeS_iff (g : MvPolynomial (α ⊕ β) ℂ) :
    Ideal.Quotient.mk _ (Ideal.Quotient.mk (idealK 𝔧 𝔠) g) ∈ primeS 𝔧 𝔠 f a b ↔
      eval (Sum.elim a b) g = 0 := by
  rw [primeS, mk_mem_map_mk_iff, mk_mem_ptIdealQ_iff (idealK_le h𝔧.out h𝔠.out)]

omit [Fintype α] [Fintype β] in
theorem comap_primeS :
    (primeS 𝔧 𝔠 f a b).comap (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f)) =
      ptIdealQ 𝔧 a := by
  ext z
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.mem_comap, algebraMap_RS'_mk, mem_primeS_iff, mk_mem_ptIdealQ_iff h𝔧.out,
    eval_rename]
  rfl

omit [Fintype α] [Fintype β] h𝔧 h𝔠 hf in
/-- `S` is of finite presentation over `R` (Stacks 00FP (3), Mathlib
`Algebra.FinitePresentation.of_finiteType`, since `R` is Noetherian). -/
theorem finitePresentation_RS [Finite α] [Finite β] :
    Algebra.FinitePresentation (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f) := by
  haveI : Algebra.FiniteType ℂ (RingS 𝔧 𝔠 f) :=
    Algebra.FiniteType.of_surjective (A := MvPolynomial (α ⊕ β) ℂ)
      ((Ideal.Quotient.mkₐ ℂ (idealJ 𝔧 𝔠 f)).comp (Ideal.Quotient.mkₐ ℂ (idealK 𝔧 𝔠)))
      (fun z => by
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨g, rfl⟩)
  exact Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _)

/- The instance search for the `R`-module structure of `S_q` and the elaboration of this proof
need more than the default numbers of heartbeats. -/
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **`S_q` is flat over `R`**: `S_q = C/(f_1, …, f_r)` (`quotLocEquiv`), which is flat over `A`
(`flat_quotC`), and `A` is flat over `R` (Stacks 00HT, 00HC). -/
theorem flat_locS (hR : IsRegularLocalRing (LocQuot 𝔠 b))
    (hli : LinIndepMod 𝔠 b fun i => substPt a (f i)) :
    Module.Flat (MvPolynomial α ℂ ⧸ 𝔧) (Localization.AtPrime (primeS 𝔧 𝔠 f a b)) := by
  letI := algAC (𝔧 := 𝔧) (𝔠 := 𝔠) a b
  have hflatA := flat_quotC (𝔧 := 𝔧) a b f hR hli hf.out
  have hJC : Ideal.span (Set.range (fC a b f)) =
      (idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)) := by
    rw [idealJ, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hJC] at hflatA
  haveI := hflatA
  -- `S_q = C/J C` as rings, through which `S_q` is an `A`-algebra
  let e : Localization.AtPrime (primeS 𝔧 𝔠 f a b) ≃ₐ[MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠]
      RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b ⧸
        (idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)) :=
    quotLocEquiv (ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b)) (idealJ 𝔧 𝔠 f)
  letI algALoc : Algebra (RingA (𝔧 := 𝔧) a) (Localization.AtPrime (primeS 𝔧 𝔠 f a b)) :=
    ((e.symm : _ →+* Localization.AtPrime (primeS 𝔧 𝔠 f a b)).comp
      (algebraMap (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b ⧸
        (idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b))))).toAlgebra
  let eA : Localization.AtPrime (primeS 𝔧 𝔠 f a b) ≃ₐ[RingA (𝔧 := 𝔧) a]
      RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b ⧸
        (idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun x => by
      change e (e.symm _) = _
      exact e.apply_symm_apply _)
  haveI hflatLoc : Module.Flat (RingA (𝔧 := 𝔧) a) (Localization.AtPrime (primeS 𝔧 𝔠 f a b)) :=
    Module.Flat.of_linearEquiv eA.toLinearEquiv
  have htower : ∀ z : MvPolynomial α ℂ ⧸ 𝔧,
      algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (Localization.AtPrime (primeS 𝔧 𝔠 f a b)) z =
        algebraMap (RingA (𝔧 := 𝔧) a) (Localization.AtPrime (primeS 𝔧 𝔠 f a b))
          (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a) z) := by
    intro z
    change _ = e.symm (algebraMap (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b ⧸
      (idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)))
        (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a) z))
    rw [← Ideal.Quotient.mk_algebraMap]
    change _ = e.symm (Ideal.Quotient.mk
      ((idealJ 𝔧 𝔠 f).map (algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)))
      (mapAC a b (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a) z)))
    rw [mapAC_algebraMap, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f),
      IsScalarTower.algebraMap_apply (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) (RingS 𝔧 𝔠 f),
      IsScalarTower.algebraMap_apply (MvPolynomial α ℂ ⧸ 𝔧)
        (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) (RingS 𝔧 𝔠 f)]
    rfl
  haveI : IsScalarTower (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a)
      (Localization.AtPrime (primeS 𝔧 𝔠 f a b)) := IsScalarTower.of_algebraMap_eq htower
  exact (Module.flat_iff_of_isLocalization (RingA (𝔧 := 𝔧) a) (ptIdealQ 𝔧 a).primeCompl
    (Localization.AtPrime (primeS 𝔧 𝔠 f a b))).mp hflatLoc

/-! ### The fibre over `a` -/

/-- The ideal `𝔪_a S` of `S`. -/
abbrev idealPS : Ideal (RingS 𝔧 𝔠 f) :=
  (ptIdealQ 𝔧 a).map (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f))

/-- The ideal `𝔠 + (f_1(a, ·), …, f_r(a, ·))` of `ℂ[β]`. -/
abbrev fibIdeal : Ideal (MvPolynomial β ℂ) :=
  𝔠 ⊔ Ideal.span (Set.range fun i => substPt a (f i))

omit [Fintype α] [Fintype β] h𝔧 in
theorem fibIdeal_le : fibIdeal 𝔠 f a ≤ ptIdeal b := by
  refine sup_le h𝔠.out ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact mem_ptIdeal.mpr (by rw [eval_substPt]; exact hf.out i)

omit h𝔧 in
instance factFib : Fact (fibIdeal 𝔠 f a ≤ ptIdeal b) :=
  ⟨fibIdeal_le 𝔠 f a b⟩

/-- The maximal ideal `q/𝔪_a S` of the fibre `S/𝔪_a S` at `p`. -/
def primeF : Ideal (RingS 𝔧 𝔠 f ⧸ idealPS 𝔧 𝔠 f a) :=
  (primeS 𝔧 𝔠 f a b).map (Ideal.Quotient.mk _)

omit [Fintype α] [Fintype β] in
theorem idealPS_le : idealPS 𝔧 𝔠 f a ≤ primeS 𝔧 𝔠 f a b := by
  rw [idealPS, Ideal.map_le_iff_le_comap, comap_primeS]

omit [Fintype α] [Fintype β] in
theorem mem_primeF_iff (g : MvPolynomial (α ⊕ β) ℂ) :
    Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (Ideal.Quotient.mk (idealK 𝔧 𝔠) g)) ∈
        primeF 𝔧 𝔠 f a b ↔ eval (Sum.elim a b) g = 0 := by
  rw [primeF, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr (idealPS_le 𝔧 𝔠 f a b),
    mem_primeS_iff]

omit [Fintype α] [Fintype β] in
theorem primeF_eq_comap :
    primeF 𝔧 𝔠 f a b = (ptIdealQ (fibIdeal 𝔠 f a) b).comap (fibreEquiv 𝔧 𝔠 f a h𝔧.out) := by
  ext z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [Ideal.mem_comap, fibreEquiv_mk, mem_primeF_iff,
    mk_mem_ptIdealQ_iff (fibIdeal_le 𝔠 f a b), eval_substPt]

instance primeF.isMaximal : (primeF 𝔧 𝔠 f a b).IsMaximal := by
  rw [primeF_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (fibreEquiv 𝔧 𝔠 f a h𝔧.out).surjective

omit [Fintype α] [Fintype β] in
theorem map_primeCompl_primeF :
    Submonoid.map (fibreEquiv 𝔧 𝔠 f a h𝔧.out).toMonoidHom (primeF 𝔧 𝔠 f a b).primeCompl =
      (ptIdealQ (fibIdeal 𝔠 f a) b).primeCompl := by
  ext x
  rw [Submonoid.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    intro hx
    apply hz
    rw [primeF_eq_comap]
    exact hx
  · intro hx
    refine ⟨(fibreEquiv 𝔧 𝔠 f a h𝔧.out).symm x, ?_, ?_⟩
    · intro hx'
      rw [primeF_eq_comap] at hx'
      have hx'' : fibreEquiv 𝔧 𝔠 f a h𝔧.out ((fibreEquiv 𝔧 𝔠 f a h𝔧.out).symm x) ∈
          ptIdealQ (fibIdeal 𝔠 f a) b := hx'
      rw [RingEquiv.apply_symm_apply] at hx''
      exact hx hx''
    · exact (fibreEquiv 𝔧 𝔠 f a h𝔧.out).apply_symm_apply x

omit [Fintype α] [Fintype β] h𝔧 in
/-- `ℂ[β]_b/(𝔠 + (f̄)) = R_0/(f̄)`, with `f̄_i = f_i(a, ·)`: the second step of
`fibreLocEquiv`. -/
def fibreLocEquiv₂ :
    Localization.AtPrime (ptIdealQ (fibIdeal 𝔠 f a) b) ≃+*
      LocQuot 𝔠 b ⧸ Ideal.span (Set.range fun i => locQuotMk 𝔠 b (substPt a (f i))) :=
  let e2 : Localization.AtPrime (ptIdealQ (fibIdeal 𝔠 f a) b) ≃+*
      Localization.AtPrime (ptIdeal b) ⧸
        (fibIdeal 𝔠 f a).map (algebraMap _ (Localization.AtPrime (ptIdeal b))) :=
    (quotLocEquiv (ptIdeal b) (fibIdeal 𝔠 f a)).toRingEquiv
  let e3 : Localization.AtPrime (ptIdeal b) ⧸
        (fibIdeal 𝔠 f a).map (algebraMap _ (Localization.AtPrime (ptIdeal b))) ≃+*
      (Localization.AtPrime (ptIdeal b) ⧸
        𝔠.map (algebraMap _ (Localization.AtPrime (ptIdeal b)))) ⧸
        ((Ideal.span (Set.range fun i => substPt a (f i))).map
          (algebraMap _ (Localization.AtPrime (ptIdeal b)))).map
          (Ideal.Quotient.mk (𝔠.map (algebraMap _ (Localization.AtPrime (ptIdeal b))))) :=
    (Ideal.quotEquivOfEq (Ideal.map_sup (algebraMap _ (Localization.AtPrime (ptIdeal b)))
      𝔠 (Ideal.span (Set.range fun i => substPt a (f i))))).trans
    (DoubleQuot.quotQuotEquivQuotSup _ _).symm
  let e4 : (Localization.AtPrime (ptIdeal b) ⧸
        𝔠.map (algebraMap _ (Localization.AtPrime (ptIdeal b)))) ⧸
        ((Ideal.span (Set.range fun i => substPt a (f i))).map
          (algebraMap _ (Localization.AtPrime (ptIdeal b)))).map
          (Ideal.Quotient.mk (𝔠.map (algebraMap _ (Localization.AtPrime (ptIdeal b))))) ≃+*
      LocQuot 𝔠 b ⧸ Ideal.span (Set.range fun i => locQuotMk 𝔠 b (substPt a (f i))) :=
    Ideal.quotEquivOfEq (by
      rw [Ideal.map_map, Ideal.map_span, ← Set.range_comp]
      rfl)
  e2.trans (e3.trans e4)

set_option synthInstance.maxHeartbeats 60000 in
omit [Fintype α] [Fintype β] in
/-- The local ring of the fibre at `q/𝔪_a S` is `R_0/(f_1(a, ·), …, f_r(a, ·))`. -/
def fibreLocEquiv :
    Localization.AtPrime (primeF 𝔧 𝔠 f a b) ≃+*
      LocQuot 𝔠 b ⧸ Ideal.span (Set.range fun i => locQuotMk 𝔠 b (substPt a (f i))) :=
  (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (primeF 𝔧 𝔠 f a b))
      (Localization.AtPrime (ptIdealQ (fibIdeal 𝔠 f a) b)) (fibreEquiv 𝔧 𝔠 f a h𝔧.out)
      (map_primeCompl_primeF 𝔧 𝔠 f a b)).trans (fibreLocEquiv₂ 𝔠 f a b)

-- Transporting generators across the fibre localization equivalence requires
-- the scalar actions on two nested quotients and their localizations.
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 60000 in
set_option maxSynthPendingDepth 4 in
omit [Fintype α] [Fintype β] in
/-- **The local ring of the fibre at `q/𝔪_a S` is regular** (Stacks 00NQ: `R_0/(f̄_1, …, f̄_r)` is
regular of dimension `dim R_0 - r`). -/
theorem regular_fibre (hR : IsRegularLocalRing (LocQuot 𝔠 b))
    (hli : LinIndepMod 𝔠 b fun i => substPt a (f i)) :
    ∃ (k : ℕ) (x : Fin k → Localization.AtPrime (primeF 𝔧 𝔠 f a b)),
      Ideal.span (Set.range x) = maximalIdeal _ ∧
        ringKrullDim (Localization.AtPrime (primeF 𝔧 𝔠 f a b)) = k := by
  set fbar : Fin r → MvPolynomial β ℂ := fun i => substPt a (f i) with hfbar
  have hg : ∀ i, fbar i ∈ ptIdeal b := fun i => mem_ptIdeal.mpr (by
    rw [hfbar, eval_substPt]; exact hf.out i)
  obtain ⟨_, k, t, hspan, hdim⟩ := exists_generators_locQuot hR fbar hg hli
  haveI : IsNoetherianRing (LocQuot 𝔠 b) := hR.1
  obtain ⟨-, hdimq⟩ := stacks_00nq_lem_regular_system_of_parameters_regular_sequence_holds (LocQuot 𝔠 b) (r + k) _ hspan hdim
  have hd := hdimq r (Nat.le_add_right r k)
  rw [image_append_lt, Nat.add_sub_cancel_left] at hd
  have hyle : Ideal.span (Set.range fun i => locQuotMk 𝔠 b (fbar i)) ≤
      maximalIdeal (LocQuot 𝔠 b) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locQuotMk_mem_maximalIdeal (hg i)
  haveI := isLocalRing_quot _ hyle
  have hgen := span_append_quot (fun i => locQuotMk 𝔠 b (fbar i)) t hspan
  let e := fibreLocEquiv 𝔧 𝔠 f a b
  refine ⟨k, e.symm ∘ (Ideal.Quotient.mk _ ∘ t), span_range_ringEquiv e.symm _ hgen, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact hd

omit [Fintype α] [Fintype β] h𝔠 hf in
/-- For `𝔧 ⊆ 𝔪_a`, the residue field `R/𝔪_a` of `R = ℂ[α]/𝔧` at the maximal ideal `𝔪_a/𝔧` is `ℂ`:
the map `ℂ → R/𝔪_a` is bijective. -/
theorem bijective_algebraMap_residue :
    Function.Bijective (algebraMap ℂ ((MvPolynomial α ℂ ⧸ 𝔧) ⧸ ptIdealQ 𝔧 a)) := by
  letI := Ideal.Quotient.field (ptIdealQ 𝔧 a)
  refine ⟨(algebraMap ℂ _).injective, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨eval a g, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial α ℂ ⧸ 𝔧), Ideal.Quotient.algebraMap_eq,
    IsScalarTower.algebraMap_apply ℂ (MvPolynomial α ℂ), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq, ← map_sub, MvPolynomial.algebraMap_eq,
    mk_mem_ptIdealQ_iff h𝔧.out]
  simp

omit [Fintype α] [Fintype β] h𝔠 hf in
theorem isAlgClosed_residue [IsAlgClosed ℂ] :
    letI := Ideal.Quotient.field (ptIdealQ 𝔧 a)
    IsAlgClosed ((MvPolynomial α ℂ ⧸ 𝔧) ⧸ ptIdealQ 𝔧 a) := by
  letI := Ideal.Quotient.field (ptIdealQ 𝔧 a)
  exact IsAlgClosed.of_ringEquiv ℂ _
    (RingEquiv.ofBijective (algebraMap ℂ _) (bijective_algebraMap_residue 𝔧 a))

/-- **`R → S` is smooth at `q`** (note, Remark `rem:nocompl`, part (ii): Stacks 00TS for the
fibre, then 00TF). -/
theorem smooth_at_primeS [IsAlgClosed ℂ] (hR : IsRegularLocalRing (LocQuot 𝔠 b))
    (hli : LinIndepMod 𝔠 b fun i => substPt a (f i)) :
    ∃ s : RingS 𝔧 𝔠 f, s ∉ primeS 𝔧 𝔠 f a b ∧
      Algebra.Smooth (MvPolynomial α ℂ ⧸ 𝔧) (Localization.Away s) := by
  haveI := finitePresentation_RS 𝔧 𝔠 f
  letI := Ideal.Quotient.field (ptIdealQ 𝔧 a)
  haveI := isAlgClosed_residue 𝔧 a
  haveI : Algebra.FiniteType (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f ⧸ idealPS 𝔧 𝔠 f a) :=
    Algebra.FiniteType.of_surjective (A := RingS 𝔧 𝔠 f)
      (Ideal.Quotient.mkₐ _ _) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType ((MvPolynomial α ℂ ⧸ 𝔧) ⧸ ptIdealQ 𝔧 a)
      (RingS 𝔧 𝔠 f ⧸ idealPS 𝔧 𝔠 f a) :=
    Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial α ℂ ⧸ 𝔧) _ _
  obtain ⟨k, x, hx, hk⟩ := regular_fibre 𝔧 𝔠 f a b hR hli
  obtain ⟨s', hs', hsm⟩ := stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds ((MvPolynomial α ℂ ⧸ 𝔧) ⧸ ptIdealQ 𝔧 a)
    (RingS 𝔧 𝔠 f ⧸ idealPS 𝔧 𝔠 f a) (primeF 𝔧 𝔠 f a b) k x hx hk
  have hcomap := comap_primeS 𝔧 𝔠 f a b
  have hmax : ((primeS 𝔧 𝔠 f a b).comap
      (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f))).IsMaximal := by
    rw [hcomap]; infer_instance
  refine stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f) (primeS 𝔧 𝔠 f a b) hmax
    (flat_locS 𝔧 𝔠 f a b hR hli) ?_
  -- `rw [hcomap]` fails here: the goal contains a proof of `IsTwoSided` whose type mentions the
  -- left side of `hcomap`; so the statement is proved for every ideal equal to `𝔪_a`.
  have key : ∀ P : Ideal (MvPolynomial α ℂ ⧸ 𝔧), P = ptIdealQ 𝔧 a →
      ∃ g : RingS 𝔧 𝔠 f ⧸ P.map (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f)),
        g ∉ (primeS 𝔧 𝔠 f a b).map
          (Ideal.Quotient.mk (P.map (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingS 𝔧 𝔠 f)))) ∧
        Algebra.Smooth ((MvPolynomial α ℂ ⧸ 𝔧) ⧸ P) (Localization.Away g) := by
    rintro P rfl
    exact ⟨s', hs', hsm⟩
  exact key _ hcomap

end Setting

/-! ## Lemma 4.2 (ii) -/

/- Proof (source). Window germ note, Lemma 4.2 (ii) and Remark `rem:nocompl`; the notation is that
of `ReducedTransfer`. As in `nzdTransfer` we may assume `𝔧 ⊆ 𝔪_a`, `f_i(p) = 0` and `𝔠 ⊆ 𝔪_b`.
Put $R = \mathbb C[\alpha]/\mathfrak j$ (reduced, as $\mathfrak j$ is radical),
$S = \mathbb C[\alpha\sqcup\beta]/\mathfrak a$, and $q \subset S$ the maximal ideal of $p$, so that
$B = S_q$.

1. $S$ is a finitely generated, hence finitely presented, $R$-algebra (Stacks 00FP).
2. $S_q = C/(f_1,\dots,f_r)$ (`quotLocEquiv`) is flat over $A$ (`flat_quotC`, Stacks 00MG), hence
   over $R$ (00HT, 00HC); this is `flat_locS`.
3. The fibre $S/\mathfrak m_a S$ is $\mathbb C[\beta]/(\mathfrak c + (\bar f_1,\dots,\bar f_r))$
   (`fibreEquiv`), with $\bar f_i = f_i(a,\cdot)$, and its local ring at $q/\mathfrak m_a S$ is
   $R_0/(\bar f_1,\dots,\bar f_r)$ (`fibreLocEquiv`). By Nakayama's lemma and Stacks 00NQ
   (Lemma 10.106.3) this ring is regular (`regular_fibre`). The residue field
   $R/\mathfrak m_a = \mathbb C$ is algebraically closed, and the fibre is of finite type over
   it, so by Stacks 00TS (Lemma 10.140.2) the fibre is smooth over $R/\mathfrak m_a$ at
   $q/\mathfrak m_a S$.
4. By Stacks 00TF (Lemma 10.137.16), $R \to S$ is smooth at $q$: there is $s \in S \setminus q$
   with $S_s$ smooth over $R$ (`smooth_at_primeS`). By Stacks 033B (Lemma 10.163.7), $S_s$ is
   reduced.
5. Let $h g^N \in \mathfrak a$ with $h(p) \ne 0$, $N \ge 1$. Then $(hg)^N \in \mathfrak a$, so the
   class of $hg$ in $S_s$ is nilpotent, hence zero: $s^m h g \in \mathfrak a$ for some $m$. A lift
   $\tilde s$ of $s$ has $\tilde s(p) \ne 0$, so
   $g \in \mathfrak a\,\mathbb C[\alpha\sqcup\beta]_p$. For $N = 0$ the hypothesis says
   $1 \in \mathfrak a\,\mathbb C[\alpha\sqcup\beta]_p$.
-/
/-- **Lemma 4.2 (ii)** of the window germ note, in the form used by Proposition 6.1
(`ReducedTransfer`), from the algebraic closedness of `ℂ` (Mathlib `Complex.isAlgClosed`, applied
in `WGAFlat.lean`; it is a hypothesis here so that this file does not import the analysis
library, whose instances slow down instance search on the quotient rings here). -/
theorem reducedTransfer_of_isAlgClosed [IsAlgClosed ℂ] : ReducedTransfer := by
  intro α β _ _ 𝔧 𝔠 r f a b hR hli hrad g N hgN
  -- reductions
  by_cases h𝔧 : 𝔧 ≤ ptIdeal a
  swap
  · refine LocMem.of_not_le (fun hle => h𝔧 fun j hj => ?_) g
    have := hle (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem
      (rename Sum.inl) hj)))
    rw [mem_ptIdeal, eval_rename] at this
    exact mem_ptIdeal.mpr this
  by_cases hf : ∀ i, eval (Sum.elim a b) (f i) = 0
  swap
  · push_neg at hf
    obtain ⟨i, hi⟩ := hf
    refine LocMem.of_not_le (fun hle => hi ?_) g
    exact mem_ptIdeal.mp (hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))
  have h𝔠 : 𝔠 ≤ ptIdeal b := by
    obtain ⟨_, hloc, -⟩ := hR
    exact le_ptIdeal_of_nontrivial
  haveI : Fact (𝔧 ≤ ptIdeal a) := ⟨h𝔧⟩
  haveI : Fact (𝔠 ≤ ptIdeal b) := ⟨h𝔠⟩
  haveI : Fact (∀ i, eval (Sum.elim a b) (f i) = 0) := ⟨hf⟩
  cases N with
  | zero =>
    have := hgN.mul_left g
    rwa [pow_zero, mul_one] at this
  | succ n =>
    obtain ⟨h, hh, hm⟩ := hgN
    have hx : Ideal.Quotient.mk (idealJ 𝔧 𝔠 f)
        (Ideal.Quotient.mk (idealK 𝔧 𝔠) ((h * g) ^ (n + 1))) = 0 := by
      rw [mk_mk_eq_zero_iff, show (h * g) ^ (n + 1) = h ^ n * (h * g ^ (n + 1)) by ring]
      exact Ideal.mul_mem_left _ _ hm
    obtain ⟨s, hs, hsmooth⟩ := smooth_at_primeS 𝔧 𝔠 f a b hR hli
    haveI : IsReduced (MvPolynomial α ℂ ⧸ 𝔧) := (Ideal.isRadical_iff_quotient_reduced 𝔧).mp hrad
    haveI : IsReduced (Localization.Away s) := stacks_033b_lem_smooth_over_reduced_is_reduced_holds _ _ hsmooth inferInstance
    have h0 : algebraMap (RingS 𝔧 𝔠 f) (Localization.Away s)
        (Ideal.Quotient.mk _ (Ideal.Quotient.mk (idealK 𝔧 𝔠) (h * g))) = 0 := by
      apply IsNilpotent.eq_zero
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, ← map_pow, ← map_pow, hx, map_zero]
    obtain ⟨⟨_, ⟨m, rfl⟩⟩, hm'⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers s) _ _).mp h0
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨s'', rfl⟩ := Ideal.Quotient.mk_surjective s'
    have hs'' : eval (Sum.elim a b) s'' ≠ 0 := fun h0 => hs ((mem_primeS_iff 𝔧 𝔠 f a b s'').mpr h0)
    refine ⟨s'' ^ m * h, by simp [hs'', hh], ?_⟩
    rw [← mk_mk_eq_zero_iff, mul_assoc, map_mul, map_mul, map_pow, map_pow]
    exact hm'

end

end WGA

end UnionCorr
