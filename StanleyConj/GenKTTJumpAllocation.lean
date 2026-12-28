import StanleyConj.GenKTTFlagIncidence
import StanleyConj.GenKTTFlagDominance

/-!
# From incidence inequalities to the prescribed allocation

This is the allocation of the terminal pieces in `notes/geometric_ktt/horn_separation.md`, §5. On
each piece a plane selects rows, recorded by a `FlagCut`. The selected rows of all the pieces
satisfy column inequalities against the prescribed factor `Y`, in opposite directions on the
inputs and the output. By `FlagCut.rowUnion_of_dominance` these inequalities are equalities, and
the selected rows are those of `Y`.

A piece whose plane has dimension zero goes entirely to `X`, and one whose plane has full
dimension goes entirely to `Y`. Every other piece is split in a proper proportion between `X` and
`Y`. Then both factors contain a common triple `C`, and the restriction maps of
`GenKTTFlagIncidence` for `C` are part of the `Allocation`.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn Perturb

namespace FlagCut

/-- The triples which a piece contributes to the first factor `X`: the whole piece if its plane
has dimension zero, nothing if the plane has full dimension, and the complementary rows
otherwise. -/
def left (p : FlagCut) : List Triple :=
  if p.k = 0 then [p.U] else if p.k = p.U.2.2.length then [] else [p.A]

/-- The triples which a piece contributes to the second factor `Y`: nothing if its plane has
dimension zero, the whole piece if the plane has full dimension, and the selected rows
otherwise. -/
def right (p : FlagCut) : List Triple :=
  if p.k = 0 then [] else if p.k = p.U.2.2.length then [p.U] else [p.B]

/-- Let `c` be a count of rows for which the selected rows of the piece form the fraction `p.k`
over the number of output rows. Then `right` has the count of the selected rows, and `left` has
the remaining count. If the plane has dimension zero or full dimension, one of the two counts is
zero. -/
private theorem heights (p : FlagCut) (c : Triple → ℕ)
    (h : c p.U = c p.A + c p.B ∧ p.U.2.2.length * c p.B = p.k * c p.U) :
    (p.left.map c).sum + c p.B = c p.U ∧ (p.right.map c).sum = c p.B := by
  have hn := Horn.length_pos p.positive
  by_cases hz : p.k = 0
  · have hb : c p.B = 0 := (mul_eq_zero.mp (h.2.trans (by rw [hz, zero_mul]))).resolve_left hn.ne'
    simp [left,right,hz,hb]
  by_cases he : p.k = p.U.2.2.length
  · have hb : c p.B = c p.U := Nat.eq_of_mul_eq_mul_left hn (h.2.trans (by rw [he]))
    simp [left,right,hn.ne',he,hb]
  simp [left,right,hz,he,h.1]

/-- The statement of `heights` summed over all pieces. The list `right` has the count of the
selected rows, and the counts of `left` and of the selected rows add up to the count of the
pieces. -/
private theorem sums (l : List FlagCut) (c : Triple → ℕ)
    (h : ∀ p ∈ l, c p.U = c p.A + c p.B ∧ p.U.2.2.length * c p.B = p.k * c p.U) :
    ((l.flatMap left).map c).sum + (l.map fun p => c p.B).sum = (l.map fun p => c p.U).sum ∧
    ((l.flatMap right).map c).sum = (l.map fun p => c p.B).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h₁,h₂⟩ := p.heights c h.1
    obtain ⟨h₃,h₄⟩ := ih h.2
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, h₂, h₄, and_true]
    omega

/-- Suppose (7) is an equality on every piece, `T` is the row union of the pieces and also of `X`
and `Y`, and `Y` is the row union of the selected rows of the pieces. Then `X` and `Y` are the row
unions of the lists `left` and `right`. -/
theorem row_unions {l : List FlagCut} {T X Y : Triple}
    (h : ∀ p ∈ l, gap p.U p.S = 0) (ht : RowUnion T (l.map FlagCut.U))
    (hxy : RowUnion T [X,Y]) (hy : RowUnion Y (l.map FlagCut.B)) :
    RowUnion X (l.flatMap left) ∧ RowUnion Y (l.flatMap right) := by
  have rows (c : Triple → ℕ)
      (hs : ∀ p ∈ l, c p.U = c p.A + c p.B ∧ p.U.2.2.length * c p.B = p.k * c p.U)
      (h₁ : c T = ((l.map FlagCut.U).map c).sum)
      (h₂ : c T = ([X,Y].map c).sum) (h₃ : c Y = ((l.map FlagCut.B).map c).sum) :
      c X = ((l.flatMap left).map c).sum ∧ c Y = ((l.flatMap right).map c).sum := by
    obtain ⟨ha,hb⟩ := sums l c hs
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero] at h₁ h₂ h₃
    omega
  have hm (j : ℕ) := rows (fun Z => Z.1.colLen j) (fun p hp => (p.split (h p hp)).mu j)
    (ht.1 j) (hxy.1 j) (hy.1 j)
  have hn (j : ℕ) := rows (fun Z => Z.2.1.colLen j) (fun p hp => (p.split (h p hp)).nu j)
    (ht.2.1 j) (hxy.2.1 j) (hy.2.1 j)
  have hl (j : ℕ) := rows (fun Z => Z.2.2.colLen j) (fun p hp => (p.split (h p hp)).lam j)
    (ht.2.2 j) (hxy.2.2 j) (hy.2.2 j)
  exact ⟨⟨fun j => (hm j).1, fun j => (hn j).1, fun j => (hl j).1⟩,
    fun j => (hm j).2,fun j => (hn j).2,fun j => (hl j).2⟩

/-- If (7) is an equality on every piece and every piece has positive Schur coefficient, then so
do all triples in the lists `left` and `right`. The factorization of `c_T` is not used. -/
theorem supported {l : List FlagCut} (h : ∀ p ∈ l, gap p.U p.S = 0)
    (hs : ∀ p ∈ l, 0 < p.U.multiplicity) :
    (∀ A ∈ l.flatMap left, 0 < Triple.multiplicity A) ∧
    (∀ B ∈ l.flatMap right, 0 < Triple.multiplicity B) := by
  have both (p : FlagCut) (hp : p ∈ l) :
      (∀ A ∈ p.left, 0 < Triple.multiplicity A) ∧
      (∀ B ∈ p.right, 0 < Triple.multiplicity B) := by
    have hu := hs p hp
    by_cases hz : p.k = 0
    · simp [left, right, hz, hu]
    by_cases he : p.k = p.U.2.2.length
    · simp [left, right, he, hu]
    obtain ⟨_,_,_,_,_,_,_,_,_,ha,hb⟩ := (p.split (h p hp)).exists_supported_rowRepetition
      (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne p.rank_le he) hu
    simp only [left,right,hz,he,ite_false,List.mem_singleton,forall_eq]
    exact ⟨ha,hb⟩
  constructor
  · intro A hA
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hA
    exact (both p hp).1 _ he
  intro B hB
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hB
  exact (both p hp).2 _ he

/-- Suppose (7) is an equality on every piece. Consider the pieces whose plane has neither
dimension zero nor full dimension. For each of them, suppose the restriction maps exist for every
supported triple `C` of which the complementary rows and the selected rows are positive
repetitions (`hmap`). Then the lists `left` and `right` form an `Allocation` of the pieces to `X`
and `Y`. -/
theorem allocation {l : List FlagCut} {T X Y : Triple}
    (h : ∀ p ∈ l, gap p.U p.S = 0)
    (hmap : ∀ p ∈ l, 0 < p.k → p.k < p.U.2.2.length →
      ∀ (C : Triple) (i j : ℕ), 0 < i → 0 < j → RowRepetition p.U C (i+j) →
      RowRepetition p.A C i → RowRepetition p.B C j → 0 < C.multiplicity →
      Nonempty (RestrictionData T X Y C)) :
    Allocation T X Y (l.map FlagCut.U) (l.flatMap left) (l.flatMap right) := by
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    rw [List.forall_mem_cons] at h hmap
    have hr := ih h.2 hmap.2
    by_cases hz : p.k = 0
    · simpa [left,right,hz] using Allocation.left (U := p.U) hr
    by_cases he : p.k = p.U.2.2.length
    · simpa [left,right,he,(Horn.length_pos p.positive).ne'] using Allocation.right (U := p.U) hr
    have ha := Nat.pos_of_ne_zero hz
    have hd := lt_of_le_of_ne p.rank_le he
    simpa only [List.map_cons,List.flatMap_cons,left,right,hz,he,ite_false,
      List.singleton_append] using Allocation.proper (p.split h.1) ha hd (hmap.1 ha hd) hr

/-- Let `T` be the row union of `Y` and `X`, all three supported and fitting in rectangles of a
common width `w > 0`. Suppose (7) is an equality on every piece, all pieces are supported, and `X`
and `Y` are the row unions of the lists `left` and `right`. Given `IncidencePlanes` for this
splitting of `T` and the bound `FlagSpanUpper`, the two lists form an `Allocation`. The
restriction maps for each properly split piece are constructed from these two hypotheses. -/
theorem allocate_of_planes {l : List FlagCut} {T X Y : Triple} {a b w : ℕ}
    (h : ∀ p ∈ l, gap p.U p.S = 0) (hs : ∀ p ∈ l, 0 < p.U.multiplicity)
    (hx : RowUnion X (l.flatMap left)) (hy : RowUnion Y (l.flatMap right))
    (hty : RowUnion T [Y,X]) (upper : FlagSpanUpper) (hw : 0 < w)
    (ht : SupportedBox T (b+a) w) (hx' : SupportedBox X a w) (hy' : SupportedBox Y b w)
    (hplanes : IncidencePlanes T X Y a b w) :
    Allocation T X Y (l.map FlagCut.U) (l.flatMap left) (l.flatMap right) := by
  obtain ⟨ha,hb⟩ := supported h hs
  apply allocation h
  intro p hp hk hd C i j hi hj hU hA hB hc
  have la : p.A ∈ l.flatMap left := List.mem_flatMap.mpr
    ⟨p,hp,by simp only [left, ite_eq_right hk.ne', ite_eq_right hd.ne, List.mem_singleton]⟩
  have lb : p.B ∈ l.flatMap right := List.mem_flatMap.mpr
    ⟨p,hp,by simp only [right, ite_eq_right hk.ne', ite_eq_right hd.ne, List.mem_singleton]⟩
  obtain ⟨X₀,hX,hcx⟩ := hx.exists_supported_remainder ha la hA hi hc
  obtain ⟨Y₀,hY,hcy⟩ := hy.exists_supported_remainder hb lb hB hj hc
  have hpos := p.positive
  rw [hU.output_size] at hpos
  have hp' : 0 < C.2.2.size := Nat.pos_of_ne_zero fun he => by simp [he] at hpos
  exact hplanes.restrictionData upper hw ht hx' hy' hty hc hp' hcx hcy hX hY

/-- **Allocation from column inequalities.** Let `T` be the row union of `X` and `Y`, all three
supported and fitting in rectangles of a common width `w > 0`, and also the row union of the
supported pieces. Suppose that in every column the selected input rows of all pieces are together
at least as many as those of `Y`, and the selected output rows at most as many. Given
`IncidencePlanes` and `FlagSpanUpper`, there are lists with row unions `X` and `Y` which form an
`Allocation` of the pieces. -/
theorem allocate_of_dominance {l : List FlagCut} {T X Y : Triple} {a b w : ℕ}
    (hs : ∀ p ∈ l, 0 < p.U.multiplicity)
    (hT : RowUnion T (l.map FlagCut.U)) (hxy : RowUnion T [X,Y])
    (hμ : ∀ j, Y.1.colLen j ≤ (l.map fun p => p.B.1.colLen j).sum)
    (hν : ∀ j, Y.2.1.colLen j ≤ (l.map fun p => p.B.2.1.colLen j).sum)
    (hl : ∀ j, (l.map fun p => p.B.2.2.colLen j).sum ≤ Y.2.2.colLen j)
    (upper : FlagSpanUpper) (hw : 0 < w)
    (ht : SupportedBox T (b+a) w) (hx : SupportedBox X a w) (hy : SupportedBox Y b w)
    (hplanes : IncidencePlanes T X Y a b w) :
    ∃ x y, Allocation T X Y (l.map FlagCut.U) x y ∧ RowUnion X x ∧ RowUnion Y y := by
  obtain ⟨hY,h⟩ := rowUnion_of_dominance l Y
    (lrCoeff_ne_zero_size hy.positive.ne').symm hμ hν hl
  obtain ⟨hX',hY'⟩ := row_unions h hT hxy hY
  have hty : RowUnion T [Y,X] := by
    simpa [RowUnion, add_comm] using hxy
  exact ⟨_,_,allocate_of_planes h hs hX' hY' hty upper hw ht hx hy hplanes, hX',hY'⟩

end FlagCut

end UnionCorr.KTT
