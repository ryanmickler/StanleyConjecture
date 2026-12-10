import StanleyConj.GenMonSymmLemmas
import StanleyConj.GeoMoments

/-!
# The multidegree under a monomial symmetry and a bijection of the weights

This file proves that an element of the geometric Weyl group of an ideal `I` (a coordinate
permutation `e` with a monomial substitution `monHom e c` that maps `I` into `I`) fixes the
multidegree of `I` after the substitution of the weights it induces. This is the general lemma of
the invariance of the class under the geometric Weyl group. Its instances for `ν = (2, 1^k)` are in
`ZetaWeylInvariance.lean` (strips in `n` columns) and `S6WeylInvariance.lean` (`n = 3`), and the
instance at CASE2 is in `Case2Invariance.lean`.

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`), §58 (8 December 2026, refereed
on 8 December 2026, repairs applied), Proposition 58.3 (what the geometric Weyl group does to the
class), for one element of the group. The result is ours and unpublished.

* `linMap_comp_apply`, `linMap_id_apply`: `linMap` of a composite and of the identity.
* `linMap_injective_of_bijective`: `linMap ρ` is injective when `ρ` is bijective.
* `linMap_mdeg_eq_of_monHom`: if every `c m` is nonzero, `monHom e c` maps `I` into `I`, and a
  bijective homomorphism `ρ` of the lattice of weights satisfies `w (e m) = ρ (w m)` for every
  coordinate `m`, then `linMap ρ` fixes `mdeg w I`. It is `mdeg_twist_of_map_le`
  (`GenMonSymmLemmas.lean`) with `L = ⊤`, `κ = ρ` and `F = linMap ρ`.

Status: every declaration of this file is proved here, from the library and Mathlib, with no
`sorry` in its dependencies.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace MonSymm

noncomputable section

section LinMap

variable {G G' G'' : Type*}

/-- **`linMap` of a composite** (proved here): `linMap (ζ ∘ ρ) = linMap ζ ∘ linMap ρ`. -/
theorem linMap_comp_apply (ζ : (G' →₀ ℤ) →+ (G'' →₀ ℤ)) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (x : MvPolynomial G ℚ) : linMap (ζ.comp ρ) x = linMap ζ (linMap ρ x) := by
  have h : (linMap ζ).comp (linMap ρ) = linMap (ζ.comp ρ) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, linMap, aeval_X, AddMonoidHom.comp_apply]
    exact linMap_lin ζ _
  exact (AlgHom.congr_fun h x).symm

/-- **`linMap` of the identity** (proved here) is the identity. -/
theorem linMap_id_apply (x : MvPolynomial G ℚ) : linMap (AddMonoidHom.id (G →₀ ℤ)) x = x := by
  have h : linMap (AddMonoidHom.id (G →₀ ℤ)) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [linMap, aeval_X, AddMonoidHom.id_apply, AlgHom.id_apply]
    exact JackPoly.lin_single_one b
  exact AlgHom.congr_fun h x

/-- **`linMap` of a bijective homomorphism is injective** (proved here): `linMap` of the inverse
is a left inverse. -/
theorem linMap_injective_of_bijective (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : Function.Bijective ρ) :
    Function.Injective (linMap ρ) := by
  let e := AddEquiv.ofBijective ρ hρ
  have h : (e.symm.toAddMonoidHom).comp ρ = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun γ => e.symm_apply_apply γ
  intro x y hxy
  have := congrArg (linMap e.symm.toAddMonoidHom) hxy
  rwa [← linMap_comp_apply, ← linMap_comp_apply, h, linMap_id_apply, linMap_id_apply] at this

end LinMap

variable {σ G : Type*} [Fintype σ]

/-- **The class under a monomial symmetry and a bijection of the weights** (proved here). Let
`monHom e c` (`X m ↦ c m · X (e m)`, with every `c m` nonzero) map the ideal `I` into `I`, and let
`ρ` be a bijective homomorphism of the lattice of weights with `w (e m) = ρ (w m)` for every
coordinate `m`. Then `linMap ρ` fixes the multidegree `mdeg w I`. This is Proposition 58.3 of
`positivity_notes.md` for one element of the geometric Weyl group (in the form of Lemma 58.2: a
permutation of the coordinates for which a monomial matrix preserves the ideal), stated for the
multidegree `mdeg` of the library. It holds for every ideal `I`. For a homogeneous ideal and a
positive grading, `mdeg w I` is the class of the subscheme. -/
theorem linMap_mdeg_eq_of_monHom (w : σ → G →₀ ℤ) (e : Equiv.Perm σ)
    (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) (I : Ideal (MvPolynomial σ ℂ))
    (hI : I.map (monHom e c) ≤ I) (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : Function.Bijective ρ)
    (hw : ∀ m, w (e m) = ρ (w m)) :
    linMap ρ (mdeg w I) = mdeg w I :=
  mdeg_twist_of_map_le w e c hc I hI ⊤ (fun _ => AddSubgroup.mem_top _) ρ hρ
    (fun _ => iff_of_true (AddSubgroup.mem_top _) (AddSubgroup.mem_top _)) (map_zero ρ)
    (fun γ _ m => by rw [map_sub, hw]) (linMap ρ) (linMap_injective_of_bijective ρ hρ)
    (fun γ _ => linMap_lin ρ γ)

end

end MonSymm

end UnionCorr
