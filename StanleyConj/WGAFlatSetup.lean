import StanleyConj.WGAFlatLoc

/-!
# Window germ note: the rings `A`, `C` of Lemma 4.2 in polynomials

Defines the rings `A` and `C` of Lemma 4.2 of `window_germ_algebraic.tex` (version of
8 December 2026, ours, unpublished, called the note below) as quotients and localizations of
polynomial rings. For ideals `𝔧 ⊆ ℂ[α]`, `𝔠 ⊆ ℂ[β]` and points `a`, `b` with `𝔧 ⊆ 𝔪_a`,
`𝔠 ⊆ 𝔪_b`:

* `R = ℂ[α]/𝔧` and `A = R_{𝔪_a/𝔧}` (`ptIdealQ 𝔧 a`), the local ring of the note;
* `K = 𝔧 ℂ[α ⊕ β] + 𝔠 ℂ[α ⊕ β]` (`idealK`), `S_0 = ℂ[α ⊕ β]/K`, an `R`-algebra by `baseMap`
  (`R → S_0` induced by `ℂ[α] → ℂ[α ⊕ β]`), and `C = (S_0)_{𝔪_p/K}` with `p = (a, b)`. This is the
  ring `C` of Lemma 4.2, the localization of `A ⊗_ℂ R_0` at its maximal ideal: `S_0` is
  `R ⊗_ℂ ℂ[β]/𝔠` (`WGAFlatTensor.lean`).
* the local homomorphism `A → C` (`algAC`).
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

noncomputable section

variable {α β : Type*} (𝔧 : Ideal (MvPolynomial α ℂ)) (𝔠 : Ideal (MvPolynomial β ℂ))

/-- `K = 𝔧 ℂ[α ⊕ β] + 𝔠 ℂ[α ⊕ β]`. -/
def idealK : Ideal (MvPolynomial (α ⊕ β) ℂ) :=
  𝔧.map (rename Sum.inl) ⊔ 𝔠.map (rename Sum.inr)

theorem le_comap_idealK : 𝔧 ≤ (idealK 𝔧 𝔠).comap (rename Sum.inl : _ →ₐ[ℂ] _).toRingHom :=
  fun _ hg => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg)

/-- The map `R = ℂ[α]/𝔧 → S_0 = ℂ[α ⊕ β]/K` induced by `ℂ[α] → ℂ[α ⊕ β]`. -/
def baseMap : MvPolynomial α ℂ ⧸ 𝔧 →+* MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠 :=
  Ideal.quotientMap _ (rename Sum.inl : _ →ₐ[ℂ] _).toRingHom (le_comap_idealK 𝔧 𝔠)

instance algRS : Algebra (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :=
  (baseMap 𝔧 𝔠).toAlgebra

/-- The map `R → S_0` sends the class of `g ∈ ℂ[α]` to the class of `g` as a polynomial in the
variables `α ⊕ β`. -/
theorem algebraMap_RS_mk (g : MvPolynomial α ℂ) :
    algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠)
        (Ideal.Quotient.mk 𝔧 g) = Ideal.Quotient.mk _ (rename Sum.inl g) :=
  rfl

instance isScalarTower_RS :
    IsScalarTower ℂ (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) := by
  have h : ∀ c : ℂ, algebraMap ℂ (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) c =
      algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠)
        (algebraMap ℂ (MvPolynomial α ℂ ⧸ 𝔧) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial α ℂ) (MvPolynomial α ℂ ⧸ 𝔧),
      Ideal.Quotient.algebraMap_eq, algebraMap_RS_mk,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (α ⊕ β) ℂ), Ideal.Quotient.algebraMap_eq]
    simp [MvPolynomial.algebraMap_eq]
  exact IsScalarTower.of_algebraMap_eq h

variable {𝔧 𝔠}

/-- If `𝔧 ⊆ 𝔪_a` and `𝔠 ⊆ 𝔪_b`, then `K = 𝔧 ℂ[α ⊕ β] + 𝔠 ℂ[α ⊕ β]` lies in the maximal ideal
of the point `(a, b)`. -/
theorem idealK_le {a : α → ℂ} {b : β → ℂ} (h𝔧 : 𝔧 ≤ ptIdeal a) (h𝔠 : 𝔠 ≤ ptIdeal b) :
    idealK 𝔧 𝔠 ≤ ptIdeal (Sum.elim a b) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, mem_ptIdeal, eval_rename]
    exact mem_ptIdeal.mp (h𝔧 hg)
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, mem_ptIdeal, eval_rename]
    exact mem_ptIdeal.mp (h𝔠 hg)

variable (a : α → ℂ) (b : β → ℂ) [h𝔧 : Fact (𝔧 ≤ ptIdeal a)] [h𝔠 : Fact (𝔠 ≤ ptIdeal b)]

instance factIdealK : Fact (idealK 𝔧 𝔠 ≤ ptIdeal (Sum.elim a b)) :=
  ⟨idealK_le h𝔧.out h𝔠.out⟩

theorem comap_ptIdealQ :
    ptIdealQ 𝔧 a = (ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b)).comap (baseMap 𝔧 𝔠) := by
  ext z
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.mem_comap, mk_mem_ptIdealQ_iff h𝔧.out]
  change _ ↔ algebraMap (MvPolynomial α ℂ ⧸ 𝔧) _ (Ideal.Quotient.mk 𝔧 g) ∈ _
  rw [algebraMap_RS_mk, mk_mem_ptIdealQ_iff (idealK_le h𝔧.out h𝔠.out), eval_rename]
  rfl

/-- `A = (ℂ[α]/𝔧)_{𝔪_a}`. -/
abbrev RingA : Type _ := Localization.AtPrime (ptIdealQ 𝔧 a)

/-- `C = (ℂ[α ⊕ β]/K)_{𝔪_p}`. -/
abbrev RingC : Type _ := Localization.AtPrime (ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b))

/-- The local homomorphism `A → C`. -/
def mapAC : RingA (𝔧 := 𝔧) a →+* RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b :=
  Localization.localRingHom _ _ (baseMap 𝔧 𝔠) (comap_ptIdealQ a b)

/-- `C` as an `A`-algebra. Not a global instance; used with `attribute [local instance]`. -/
def algAC : Algebra (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) :=
  (mapAC a b).toAlgebra

/-- The homomorphism `A → C` sends the image in `A` of `z ∈ R = ℂ[α]/𝔧` to the image in `C` of
`baseMap z ∈ S_0`. -/
theorem mapAC_algebraMap (z : MvPolynomial α ℂ ⧸ 𝔧) :
    mapAC (𝔠 := 𝔠) a b (algebraMap _ (RingA (𝔧 := 𝔧) a) z) =
      algebraMap _ (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) (baseMap 𝔧 𝔠 z) :=
  Localization.localRingHom_to_map _ _ _ _ z

instance isLocalHom_mapAC : IsLocalHom (mapAC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) :=
  Localization.isLocalHom_localRingHom _ _ _ _

section Instances

attribute [local instance] algAC

instance isScalarTower_RAC :
    IsScalarTower (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) := by
  have h : ∀ z : MvPolynomial α ℂ ⧸ 𝔧,
      algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) z =
        algebraMap (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)
          (algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (RingA (𝔧 := 𝔧) a) z) := by
    intro z
    change _ = mapAC a b _
    rw [mapAC_algebraMap, IsScalarTower.algebraMap_apply (MvPolynomial α ℂ ⧸ 𝔧)
      (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠)]
    rfl
  exact IsScalarTower.of_algebraMap_eq h

instance isLocalHom_algebraMap_AC :
    IsLocalHom (algebraMap (RingA (𝔧 := 𝔧) a) (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b)) :=
  isLocalHom_mapAC a b

end Instances

instance isNoetherianRing_ringA [Finite α] : IsNoetherianRing (RingA (𝔧 := 𝔧) a) :=
  IsLocalization.isNoetherianRing (ptIdealQ 𝔧 a).primeCompl _ inferInstance

instance isNoetherianRing_ringC [Finite α] [Finite β] :
    IsNoetherianRing (RingC (𝔧 := 𝔧) (𝔠 := 𝔠) a b) :=
  IsLocalization.isNoetherianRing (ptIdealQ (idealK 𝔧 𝔠) (Sum.elim a b)).primeCompl _
    inferInstance

end

end WGA

end UnionCorr
