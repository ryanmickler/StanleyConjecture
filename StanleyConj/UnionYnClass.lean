import StanleyConj.UnionYnFacts
import StanleyConj.GeoKPolyFinite
import StanleyConj.WindowTools
import StanleyConj.ZetaReversal

/-!
# `𝒦(Y_n) = 𝒦(𝒫)` from the hyperplane section `a_p = 0`

This file proves Proposition 3.1 of `union_correspondence_note.tex` ("the note" below, `prop:Yn`)
for the variety `Y_n` of the staircase triples: the coordinate `a_p` is not a zero divisor on
`ℂ[Y_n]`, `ℂ[Y_n]/(a_p) = ℂ[𝒫]`, and so `𝒦(Y_n) = 𝒦(𝒫)` and `[Y_n] = [𝒫]`. The conclusion
`YnClassEq n` is used by `UnionStaircaseTC.lean`.

**Sources.**
* `union_correspondence_note.tex` (version of 7 December 2026), proof of Proposition 3.1 (ours,
  unpublished).
* [DEP80] C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. 56 (1980), 129–165, Theorem 7.1 (2) (p. 158), used through `DetColon n` in
  `UnionYnClassDEP.lean`.

Notation: `𝕍'` is the space of the `(A, B, B_p)`, with `A`, `B` matrices of size `n` and `B_p` a
scalar (coordinates `Coord n`), and `V'_n ⊕ ℂ` adds the coordinate `a_p` (`YCoord n`). `Y_n` is the
closure in `V'_n ⊕ ℂ` of the set of points with `B_p ≠ 0`, `A = adj(B)/B_p` and
`a_p = -det(B)/B_p²` (`Yideal n`, `UnionGerm.lean`). `𝒫 ⊂ 𝕍'` is the subscheme with ideal
`Pideal n`, the kernel of `A ↦ adj(B)/B_p`, `B ↦ B`, `B_p ↦ B_p` into
`(ℂ[B]/(det B))[B_p, B_p⁻¹]` (`GeoVarieties.lean`).

Proved here without any outside input:

* `YnClass.ap_nzd`: `a_p` is not a zero divisor modulo `Yideal n`.
* `YnClass.section_le_Pideal`: the ideal of the scheme `Y_n ∩ {a_p = 0}` in `𝕍'`, that is the
  set of the `g ∈ ℂ[𝕍']` with `g ∈ Yideal n + (a_p)`, is contained in `Pideal n`.
* `YnClass.kPoly_Yideal_eq_section`: for `n ≥ 3`, `𝒦(Y_n)` is the `K`-polynomial of that ideal.
* `ynClassEq_of_section`: `YnClassEq n` for `n ≥ 3` from the reverse inclusion `YnSection n`.

The reverse inclusion `YnSection n`, `Pideal n ⊆ Yideal n + (a_p)`, says that the scheme
`Y_n ∩ {a_p = 0}` is reduced. It is the only place where the note uses [DEP80].
`UnionYnClassDEP.lean` reduces it to a statement about the ideals of minors of the generic matrix
`B` (`DetColon n`), which is proved for `n ≥ 2` (`detColonN`, `UnionYnDetColonN.lean`).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

-- Mathlib builds with this depth; without it the `CommSemiring` instances of
-- `LaurentPolynomial (BRing n)` are stuck in `laurentLift` (`red`, `red_C`).
set_option maxSynthPendingDepth 3

open StairTC StairTC.YnFacts Geo.PLem

/-- The scheme `Y_n ∩ {a_p = 0}` is `𝒫`: every element of `Pideal n`, as a polynomial on
`V'_n ⊕ ℂ` that does not contain `a_p`, lies in `Yideal n + (a_p)`. The other inclusion is
`YnClass.section_le_Pideal`. In `union_correspondence_note.tex`, Prop. 3.1, this is
`ℂ[Y_n]/(a_p) = ℂ[𝒫]`. -/
def YnSection (n : ℕ) : Prop :=
  Pideal n ≤ (Yideal n ⊔ Ideal.span {X YCoord.ap}).comap (rename (YCoord.c (n := n)))

namespace YnClass

variable {n : ℕ}

/-! ## `a_p` is not a zero divisor -/

/-- `a_p` does not vanish on `Y_n`. -/
theorem X_ap_not_mem : (X YCoord.ap : MvPolynomial (YCoord n) ℂ) ∉ Yideal n := by
  intro h
  rw [Yideal, mem_vanishingIdeal_iff] at h
  have e := h _ (yOne_mem (n := n))
  rw [aeval_X] at e
  simp [yOne] at e

/-- `a_p` is not a zero divisor modulo `Yideal n`, the kernel of a map to the domain
`ℂ[B][b_p, b_p⁻¹]`. -/
theorem ap_nzd (f : MvPolynomial (YCoord n) ℂ) (h : X YCoord.ap * f ∈ Yideal n) :
    f ∈ Yideal n := by
  have hne : Ymap n (X YCoord.ap) ≠ 0 := by
    intro h0
    apply X_ap_not_mem (n := n)
    rw [Yideal_eq_ker, RingHom.mem_ker]
    exact h0
  rw [Yideal_eq_ker, RingHom.mem_ker] at h ⊢
  rw [_root_.map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hne

/-! ## Reduction modulo `det B` -/

/-- The reduction `ℂ[B][b_p, b_p⁻¹] → (ℂ[B]/(det B))[b_p, b_p⁻¹]`. -/
def red (n : ℕ) : LaurentPolynomial (BRing n) →+* LaurentPolynomial (BdetRing n) :=
  laurentLift (iotaB n) (AddMonoidAlgebra.of (BdetRing n) ℤ)

/-- The reduction sends a constant `x ∈ ℂ[B]` to the class of `x` modulo `det B`. -/
theorem red_C (x : BRing n) : red n (LaurentPolynomial.C x) = iotaB n x :=
  laurentLift_C _ _ _

/-- The reduction sends `b_p^k` to `b_p^k`, for every `k ∈ ℤ`. -/
theorem red_T (k : ℤ) : red n (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  rw [red, laurentLift_T]
  rfl

/-- The map `ℂ[B] → ℂ[B]/(det B) → (ℂ[B]/(det B))[b_p, b_p⁻¹]` (`iotaB n`) sends the determinant
of the generic matrix `B` to `0`. -/
theorem iotaB_det : iotaB n (Bgen n).det = 0 := by
  rw [iotaB, RingHom.comp_apply]
  have : Ideal.Quotient.mk (Ideal.span {(Bgen n).det}) (Bgen n).det = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [this, map_zero]

/-- The image of `a_p` reduces to `0`. -/
theorem red_Ymap_ap : red n (Ymap n (X YCoord.ap)) = 0 := by
  rw [Ymap, aeval_X, _root_.map_mul, red_C, map_neg, iotaB_det, neg_zero, zero_mul]

/-- On the polynomials that do not contain `a_p`, the reduction of `Ymap n` is `Pmap n`. -/
theorem red_Ymap_rename :
    (red n).comp ((Ymap n).toRingHom.comp (rename (YCoord.c (n := n))).toRingHom) =
      (Pmap n).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.algHom_C, LaurentPolynomial.algebraMap_apply, red_C,
      MvPolynomial.algebraMap_eq, iotaB]
    rfl
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    cases m with
    | A i j =>
      rw [Ymap, aeval_X, Pmap, aeval_X, _root_.map_mul, red_C, red_T]
      rfl
    | B j i =>
      rw [Ymap, aeval_X, Pmap, aeval_X, red_C]
      rfl
    | Bp =>
      rw [Ymap, aeval_X, Pmap, aeval_X, red_T]

/-- For a polynomial `g` on `𝕍'`, viewed as a polynomial on `V'_n ⊕ ℂ` that does not contain
`a_p`, the reduction of `Ymap n g` is `Pmap n g`. -/
theorem red_Ymap_rename_apply (g : MvPolynomial (Coord n) ℂ) :
    red n (Ymap n (rename YCoord.c g)) = Pmap n g :=
  RingHom.congr_fun red_Ymap_rename g

/-- The ideal of the scheme `Y_n ∩ {a_p = 0}` in `𝕍'` is contained in `Pideal n`. -/
theorem section_le_Pideal :
    (Yideal n ⊔ Ideal.span {X YCoord.ap}).comap (rename (YCoord.c (n := n))) ≤ Pideal n := by
  intro g hg
  rw [Ideal.mem_comap] at hg
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp hg
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [Yideal_eq_ker, RingHom.mem_ker] at hy
  rw [mem_Pideal, ← red_Ymap_rename_apply, ← e, map_add, hy, zero_add, _root_.map_mul,
    _root_.map_mul, red_Ymap_ap, mul_zero]

/-! ## The `K`-polynomial of the section -/

/-- `𝕍'` as the coordinates of `V'_n ⊕ ℂ` other than `a_p`. -/
def cEquiv (n : ℕ) : Coord n ≃ {x : YCoord n // x ≠ YCoord.ap} where
  toFun m := ⟨.c m, nofun⟩
  invFun x := match x with
    | ⟨.c m, _⟩ => m
    | ⟨.ap, h⟩ => (h rfl).elim
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_ | m, h⟩
    · exact (h rfl).elim
    · rfl

/-- For `n ≥ 3`, `𝒦(Y_n)` is the `K`-polynomial in `𝕍'` of the ideal of `Y_n ∩ {a_p = 0}`. -/
theorem kPoly_Yideal_eq_section (hn : 3 ≤ n) :
    kPoly wY (Yideal n) =
      kPoly wP ((Yideal n ⊔ Ideal.span {X YCoord.ap}).comap (rename (YCoord.c (n := n)))) := by
  funext γ
  rw [KPolyFinite.kPoly_of_nzd wY (wY_positive n hn) YCoord.ap (Yideal n) (Yideal_homogeneous n)
    ap_nzd γ]
  rw [← Window.kPoly_comap_renameEquiv (cEquiv n) (fun x : {x : YCoord n // x ≠ YCoord.ap} =>
    wY x.1)]
  have h : rename (YCoord.c (n := n)) =
      (rename (R := ℂ) (Subtype.val : {x : YCoord n // x ≠ YCoord.ap} → YCoord n)).comp
        (rename (cEquiv n)) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [cEquiv]
  have hI : ((Yideal n ⊔ Ideal.span {X YCoord.ap}).comap
      (rename (Subtype.val : {x : YCoord n // x ≠ YCoord.ap} → YCoord n))).comap
        (rename (cEquiv n)) =
      (Yideal n ⊔ Ideal.span {X YCoord.ap}).comap (rename (YCoord.c (n := n))) := by
    ext g
    simp only [Ideal.mem_comap]
    rw [h]
    rfl
  rw [hI]
  rfl

end YnClass

/- Proof (source). union_correspondence_note.tex, proof of Prop. 3.1 (`prop:Yn`), last sentence:

  "The last statement follows, because the $K$-polynomial of $D_n\times\{0\}$ in
  $V'_n\oplus\CC$ is $(1-e^{\hU_p})\cK(Y_n)$ and also $(1-e^{\hU_p})\cK(D_n)$."

The Lean proof follows it. That `a_p` is not a zero divisor is `YnClass.ap_nzd` (the note deduces
it from the description of `ℂ[Y_n]`; here it holds because `Yideal n` is the kernel of a map to a
domain and `a_p ∉ Yideal n`). Then `KPolyFinite.kPoly_of_nzd` gives that `𝒦(Y_n)` is the
`K`-polynomial in `𝕍'` of the ideal `(Yideal n + (a_p)) ∩ ℂ[𝕍']` (`kPoly_Yideal_eq_section`; it
needs the positive grading `wY_positive`, hence `n ≥ 3`). This ideal is contained in `Pideal n`
(`section_le_Pideal`), and the hypothesis `YnSection n` is the other inclusion, the note's
`ℂ[Y_n]/(a_p) = ℂ[D_n]`. The class is a function of the `K`-polynomial (`mdeg_congr_kPoly`). -/
/-- **`union_correspondence_note.tex`, Prop. 3.1**, from `YnSection n`: for `n ≥ 3`,
`𝒦(Y_n) = 𝒦(𝒫)` and `[Y_n] = [𝒫]`. -/
theorem ynClassEq_of_section (n : ℕ) (hn : 3 ≤ n) (h : YnSection n) : YnClassEq n := by
  have hk : kPoly wY (Yideal n) = kPoly wP (Pideal n) := by
    rw [YnClass.kPoly_Yideal_eq_section hn, le_antisymm YnClass.section_le_Pideal h]
  exact ⟨hk, Zeta.Reversal.mdeg_congr_kPoly _ _ _ _ hk⟩

end

end UnionCorr
