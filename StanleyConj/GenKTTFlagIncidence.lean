import StanleyConj.GenKTTAdapted
import StanleyConj.GenKTTFlagInterleave
import StanleyConj.GenKTTFlagMaps
import StanleyConj.GenKTTFlagCount

/-!
# Restricting Schubert determinants along an incidence plane

We construct the `RestrictionData` for a common summand of two factors `X` and `Y` of a triple
`T`, as in `notes/geometric_ktt/horn_separation.md`, §4. It uses the interleavings of
`GenKTTFlagInterleave`, the adapted bases of `GenKTTAdapted` and the maps of `GenKTTFlagMaps`. Two
inputs are hypotheses in this module.

* `FlagSpanUpper` bounds the dimension of the determinant spaces by the Schur coefficient. It is
  proved in `GenKTTSectionBound` from a cited theorem of Belkale.
* `IncidencePlanes` gives a plane with the required jumps for every row flag which admits a
  transverse column flag. It is proved in `GenKTTFlagAllocation` from a cited theorem of Fulton.

Rows of equal length can be interleaved in several ways, and the jumps of a plane may use an
interleaving different from the one fixed for the restriction maps. This does not affect the
argument, because transversality of a direct sum depends only on the two summands
(`IncidencePlanes.preservesTests`). The remainders of the common summand may have rank zero.
-/

noncomputable section
namespace UnionCorr.KTT

open Module StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags

variable {T X Y C : Triple} {r w a b : ℕ}

/-- The box pattern of a triple in the `r × w` rectangle, with the standard numbering of rows and
columns. -/
abbrev Triple.pattern (T : Triple) (r w : ℕ) :=
  boxes (Equiv.refl (Fin r)) (Equiv.refl (Fin w)) T.1 T.2.1 T.2.2

/-- The Schur coefficient of `T` is positive and the output fits in the `r × w` rectangle. The two
inputs then fit as well, because each is contained in the output (`SupportedBox.fits`). -/
structure SupportedBox (T : Triple) (r w : ℕ) : Prop where
  /-- The Schur coefficient is positive. -/
  positive : 0 < T.multiplicity
  /-- The output has at most `r` rows. -/
  height : T.2.2.length ≤ r
  /-- The output has at most `w` columns. -/
  width : T.2.2.rowLen 0 ≤ w

namespace SupportedBox

variable (h : SupportedBox T r w)
include h

/-- All three diagrams fit in the rectangle. A positive coefficient puts the monomial point on the
union correspondence, and both inputs are then contained in the output. -/
theorem fits : Fits r w T.1 ∧ Fits r w T.2.1 ∧ Fits r w T.2.2 := by
  have hs := (lrCoeff_ne_zero_size h.positive.ne').symm
  obtain ⟨hm,hn⟩ := Isospectral.diagrams_le_of_onUnion hs
    (onUnion_of_lrCoeff hs h.positive.ne')
  have f (ρ : YoungDiagram) (he : ρ ≤ T.2.2) : Fits r w ρ := by
    refine ⟨(length_le_of_le he).trans h.height, le_trans ?_ h.width⟩
    by_contra! hc
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
      (he (YoungDiagram.mem_iff_lt_rowLen.mpr hc)))
  exact ⟨f _ hm,f _ hn, h.height,h.width⟩

/-- All three diagrams have at most `r` rows. -/
theorem heights : T.1.length ≤ r ∧ T.2.1.length ≤ r ∧ T.2.2.length ≤ r :=
  ⟨h.fits.1.1, h.fits.2.1.1, h.height⟩

/-- A numbering of the box equations of `T` by the entries of an `r × w` matrix. -/
def order : FlagOrder (T.pattern r w) :=
  boxFlagOrder (Equiv.refl _) (Equiv.refl _) h.fits.1 h.fits.2.1 h.fits.2.2
    (lrCoeff_ne_zero_size h.positive.ne').symm

/-- In positive width the box pattern of a supported triple has a transverse pair of bases. This
includes rank zero, where the matrix of unknowns has no rows. -/
theorem realized (hw : 0 < w) : Realized (T.pattern r w) := by
  by_cases hr : 0 < r
  · exact realized_of_positive (Equiv.refl _) (Equiv.refl _) hr hw h.fits.1 h.fits.2.1
      h.fits.2.2 (lrCoeff_ne_zero_size h.positive.ne').symm h.positive
  have he : r = 0 := by omega
  subst r
  exact ⟨fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp,
    fun M _ => Matrix.ext fun i _ => Fin.elim0 i⟩

omit h in
/-- Restricting to a row summand cannot increase the width. -/
private theorem width_le {ρ σ : YoungDiagram} (hs : ∀ j, ρ.colLen j ≤ σ.colLen j) :
    ρ.rowLen 0 ≤ σ.rowLen 0 := by
  by_contra! he
  have hh := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr he)
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (hh.trans_le (hs _))))

/-- Let `T` be supported in the `r × w` rectangle, and let it be the row union of `C` and `X`,
both with positive coefficient. Let `c` be the number of output rows of `C`. Then `C` fits in the
`c × w` rectangle, `X` fits in the `(r - c) × w` rectangle, and `r = c + (r - c)`. All the padding
is given to `X`. -/
theorem remove (hr : RowUnion T [C,X]) (hc : 0 < C.multiplicity)
    (hx : 0 < X.multiplicity) :
    SupportedBox C C.2.2.length w ∧ SupportedBox X (r - C.2.2.length) w ∧
    r = C.2.2.length + (r - C.2.2.length) := by
  have he : ∀ j, T.2.2.colLen j = C.2.2.colLen j + X.2.2.colLen j := by
    simpa using hr.2.2
  have hs : C.2.2.length + X.2.2.length ≤ r := (he 0).symm.trans_le h.height
  refine ⟨⟨hc,le_rfl,le_trans (width_le ?_) h.width⟩,⟨hx,by omega,
    le_trans (width_le ?_) h.width⟩, by omega⟩
  · intro j
    rw [he]
    omega
  intro j
  rw [he]
  omega

end SupportedBox

/-- The upper bound for the determinant spaces: for a supported triple in a rectangle with
positive sides, the dimension of the span of the determinants is at most the Schur coefficient.
The opposite inequality follows from Belkale's diagonal evaluations. Results in this module take
the bound as a hypothesis. It is proved by `flagSpanUpper_holds` in `GenKTTSectionBound`. -/
def FlagSpanUpper : Prop :=
  ∀ (T : Triple) (r w : ℕ), SupportedBox T r w → 0 < r → 0 < w →
    ∀ t : FlagOrder (T.pattern r w), (finrank ℂ (flagSpan t) : ℚ) ≤ T.multiplicity

/-- Given `FlagSpanUpper`, the determinant space of a supported triple in a rectangle with
positive sides has dimension the Schur coefficient. -/
theorem SupportedBox.dimension (h : SupportedBox T r w) (upper : FlagSpanUpper)
    (hr : 0 < r) (hw : 0 < w) : FlagDimension T h.order :=
  ⟨flagDiagonal_of_positive (Equiv.refl _) (Equiv.refl _) hr hw h.fits.1 h.fits.2.1
    h.fits.2.2 (lrCoeff_ne_zero_size h.positive.ne').symm h.positive, upper T r w h hr hw _⟩

/-- For each triple `F` of row bases which is transverse to some column bases, there are a flag
split `D` of `T` into `Y` and `X` and a `b`-dimensional subspace `W` which has jumps, on every
side, at the rows assigned to `Y`. Both `D` and `W` may depend on `F`. -/
def IncidencePlanes (T X Y : Triple) (a b w : ℕ) : Prop :=
  ∀ F : FlagBases (Fin (b+a)), (∃ G : FlagBases (Fin w),
    Transverse (T.pattern (b+a) w) F.val G.val) →
    ∃ (D : FlagSplit (T.pattern (b+a) w) (Y.pattern b w) (X.pattern a w))
      (W : Submodule ℂ (Fin (b+a) → ℂ)), finrank ℂ W = b ∧
        ∀ s i, FlagJump W (F.val s) (boxRowOrder (Equiv.refl _) s) (D.rows s (.inl i))

/-- Under `IncidencePlanes`, every flag split `D` of `T` into `Y` and `X` has the incidence
property. The split given by `IncidencePlanes` for a row flag may differ from `D`. Both have the
same child patterns, so a direct sum of bases of `Y` and `X` is transverse for one split exactly
when it is for the other. -/
theorem IncidencePlanes.preservesTests (h : IncidencePlanes T X Y a b w)
    (D : FlagSplit (T.pattern (b+a) w) (Y.pattern b w) (X.pattern a w))
    (u : FlagOrder (Y.pattern b w)) (v : FlagOrder (X.pattern a w)) : D.preservesTests := by
  intro F ht
  obtain ⟨E,W,hd,hj⟩ := h F ht
  obtain ⟨L,R,he⟩ := E.exists_join_of_box_jumps u v F W (by simpa using hd) hj
  refine ⟨L,R,fun G => ?_⟩
  rw [D.transverse_join_iff u v, ← E.transverse_join_iff u v]
  exact he G

/-- **Restriction maps for a common summand.** Let `T` be the row union of `Y` and `X`, and let
`Y` and `X` both contain the rows of a supported triple `C` with nonempty output, with supported
remainders `Y₀` and `X₀`. If all three triples fit in rectangles of the common width `w > 0`, then
`IncidencePlanes` and `FlagSpanUpper` give the maps in `RestrictionData T X Y C`. A remainder may
have rank zero. -/
theorem IncidencePlanes.restrictionData (h : IncidencePlanes T X Y a b w)
    (upper : FlagSpanUpper) (hw : 0 < w)
    (ht : SupportedBox T (b+a) w) (hx : SupportedBox X a w) (hy : SupportedBox Y b w)
    (hty : RowUnion T [Y,X]) (hc : 0 < C.multiplicity) (hp : 0 < C.2.2.size)
    {X₀ Y₀ : Triple} (hX : RowUnion X [C,X₀]) (hY : RowUnion Y [C,Y₀])
    (hx₀ : 0 < X₀.multiplicity) (hy₀ : 0 < Y₀.multiplicity) :
    Nonempty (RestrictionData T X Y C) := by
  obtain ⟨hC,hx',he⟩ := hx.remove hX hc hx₀
  obtain ⟨_,hy',he'⟩ := hy.remove hY hc hy₀
  have hp' := Horn.length_pos hp
  let D := hty.flagSplit rfl hy.heights hx.heights w
  let DY := hY.flagSplit he' hC.heights hy'.heights w
  let DX := hX.flagSplit he hC.heights hx'.heights w
  exact restrictionData_of_flags D DY DX ht.order hy.order hx.order hC.order hy'.order hx'.order
    (ht.dimension upper (by omega) hw) (hy.dimension upper (by omega) hw)
    (hx.dimension upper (by omega) hw) (hC.dimension upper hp' hw)
    (h.preservesTests D hy.order hx.order) (hy'.realized hw) (hx'.realized hw)

end UnionCorr.KTT
