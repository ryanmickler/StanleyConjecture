import StanleyConj.GenMonSymmLemmas
import StanleyConj.S6MonSymm

/-!
# The geometric Weyl group at `C = 2` as an instance of the general definition

This file identifies the monomial symmetry group of `Yideal 3` of the `C = 2` files with the
general one. The statement is `positivity_notes.md` (`stanley/hidden_structure_2/`, version of
10 December 2026) §58: Lemma 58.2 and Theorem 58.4 (b) (refereed, repairs applied), ours and
unpublished. The `C = 2` files define the monomial symmetries of an ideal
of `ℂ[YCoord 3]` as `S6.monSymm` (`S6MonDefs.lean`), with the substitution `S6.sHom`
(`S6Plucker.lean`). This file identifies them with the general `MonSymm.monSymmSet` and
`MonSymm.monSymm` (`GenMonSymm.lean`, `GenMonSymmLemmas.lean`).

* `sHom_eq_monHom`: `S6.sHom e c = MonSymm.monHom e c`, by definition.
* `monSymmSet_eq`: `MonSymm.monSymmSet I = S6.monSymm I` for every ideal `I` of `ℂ[YCoord 3]`.
* `monSymm_Yideal`, `coe_monSymm_Yideal`: the monomial symmetry group of `Yideal 3` is the geometric
  Weyl group `S6.geomWeylGroup` (`S_6 × ℤ_2`), from `S6.monSymmY3`.
-/

open MvPolynomial

namespace UnionCorr

namespace S6

noncomputable section

/-- `S6.sHom e c` is the general substitution `MonSymm.monHom e c`: both send `X m` to
`c m · X (e m)`. -/
theorem sHom_eq_monHom (e : Equiv.Perm (YCoord 3)) (c : YCoord 3 → ℂ) :
    sHom e c = MonSymm.monHom e c :=
  rfl

/-- `S6.sT e c` is the general map of points `MonSymm.monPt e c`. -/
theorem sT_eq_monPt (e : Equiv.Perm (YCoord 3)) (c : YCoord 3 → ℂ) :
    sT e c = MonSymm.monPt e c :=
  rfl

/-- **The two definitions of the monomial symmetries agree** on every ideal of `ℂ[YCoord 3]`:
`MonSymm.monSymmSet I` asks `I.map (monHom e c) ≤ I`, and `S6.monSymm I` asks `sHom e c f ∈ I` for
every `f ∈ I`. -/
theorem monSymmSet_eq (I : Ideal (MvPolynomial (YCoord 3) ℂ)) :
    MonSymm.monSymmSet I = monSymm I := by
  ext e
  simp only [MonSymm.monSymmSet, monSymm, Set.mem_ofPred_eq, MonSymm.map_le_iff, sHom_eq_monHom]

/-- **The monomial symmetry group of `Yideal 3` is the geometric Weyl group** `S_6 × ℤ_2`
(`positivity_notes.md`, Theorem 58.4 (b), in the form of Lemma 58.2), as subgroups of the
permutations of the 20 coordinates. -/
theorem monSymm_Yideal : MonSymm.monSymm (Yideal 3) = geomWeylGroup := by
  ext e
  rw [MonSymm.mem_monSymm, monSymmSet_eq]
  exact monSymmY3 e

/-- **The monomial symmetries of `Yideal 3` are the geometric Weyl group**, as sets. -/
theorem coe_monSymm_Yideal :
    (MonSymm.monSymm (Yideal 3) : Set (Equiv.Perm (YCoord 3))) = geomWeylGroup := by
  rw [monSymm_Yideal]

end

end S6

end UnionCorr
