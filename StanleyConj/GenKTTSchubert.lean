import StanleyConj.GenKTTFlagLists

/-!
# Closed Schubert incidence for the three row flags

The published input for `notes/geometric_ktt/horn_separation.md`, §4, “The global incidence
plane”, is the intersection theorem for arbitrary flags in Fulton's survey. It gives a plane whose
intersections with the initial spaces of the three flags have at least prescribed dimensions. We
state it for frames of row vectors and deduce the column inequalities `ColumnIncidence` for the
rows which the plane selects. `GenKTTFlagAllocation` uses these inequalities.
-/

noncomputable section
namespace UnionCorr.KTT
open Module Finset StanleySmooth.Horn.Flags

/-- The set `P` of zero-based positions of the Schubert condition of shape `α` on the Grassmannian
of `b`-planes in dimension `b + a`. If `i` in `P` has `r` smaller elements of `P`, then
`α.rowLen r = a + r - i`. This is Fulton's equation (21) with both indices shifted by one. -/
structure SchubertPositions (a b : ℕ) (P : Finset ℕ) (α : YoungDiagram) : Prop where
  /-- The positions are less than `b + a`. -/
  bounded : P ⊆ range (b+a)
  /-- There are `b` positions. -/
  card : P.card = b
  /-- The partition has at most `b` rows and `a` columns. -/
  fits : Fits b a α
  /-- The equation relating the position `i` to a row of `α`, without subtraction. The number of
  the row is the number of smaller positions. -/
  position : ∀ i ∈ P, α.rowLen ((range i ∩ P).card) + i = a + (range i ∩ P).card

/-- **Cited theorem.** If a top Schubert intersection number is positive, every
triple of complete flags has an incidence plane. The plane satisfies the three
closed Schubert conditions for these flags.

**Source.** W. Fulton, *Eigenvalues, invariant factors, highest weights,
and Schubert calculus*, Bull. Amer. Math. Soc. 37 (2000), 209–249,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3), Section 4,
(20)–(23) and the paragraph immediately after (23), pp. 16–17, and
Proposition 3, p. 22. Checked those statements in the versioned PDF
on 27 December 2026. The paragraph after (23) states the intersection
implication for arbitrary flags and cites intersection theory.

In Gr(b,b+a), take the classes of α, β and the rotated complement of γ.
By Proposition 3 and (23) their product is the LR coefficient times
the point class. We read that integer in ℚ. For (20) we give the rank
bound at each prefix k, equivalently at each prescribed position since
the rank is nondecreasing. Labels are zero-based. The first two flags
use increasing order. Reversing the positions of γ gives the positions
of its rotated complement by (21). The last condition at prefix `b+a-k`
therefore asks for an intersection whose dimension is at least the number
of elements of `R` which are at least k. Ordered bases specify the three
flags, with the third basis read in reverse order. -/
theorem fulton_9908012v3_eq_23_schubert_incidence
    {a b : ℕ} {P Q R : Finset ℕ} {α β γ : YoungDiagram}
    (ha : 0 < a) (hb : 0 < b)
    (hp : SchubertPositions a b P α) (hq : SchubertPositions a b Q β)
    (hr : SchubertPositions a b R γ) (hc : 0 < lrCoeff α β γ)
    (F : Frames (Fin (b+a))) (hF : Bases F) :
    ∃ W : Submodule ℂ (Fin (b+a) → ℂ), finrank ℂ W = b ∧
      ∀ k ≤ b+a,
        (range k ∩ P).card ≤ finrank ℂ (W ⊓ flagPrefix (F .left)
          (boxRowOrder (Equiv.refl _) .left) k : Submodule ℂ (Fin (b+a) → ℂ)) ∧
        (range k ∩ Q).card ≤ finrank ℂ (W ⊓ flagPrefix (F .right)
          (boxRowOrder (Equiv.refl _) .right) k : Submodule ℂ (Fin (b+a) → ℂ)) ∧
        b ≤ (range k ∩ R).card + finrank ℂ (W ⊓ flagPrefix (F .out)
          (boxRowOrder (Equiv.refl _) .out) (b+a-k) : Submodule ℂ (Fin (b+a) → ℂ)) := by
  sorry

/-- For every triple `F` of row bases there is a `b`-dimensional subspace `W` such that the triple
selected from `T` by the jumps of `W` compares with `Y` in every column. Its inputs have at least
as many rows reaching the column as those of `Y`, and its output has at most as many. -/
def ColumnIncidence (T Y : Triple) (a b : ℕ) : Prop :=
  ∀ F : Frames (Fin (b+a)), Bases F →
    ∃ W : Submodule ℂ (Fin (b+a) → ℂ), finrank ℂ W = b ∧
      (∀ j, Y.1.colLen j ≤ (selectedTriple T F W).1.colLen j) ∧
      (∀ j, Y.2.1.colLen j ≤ (selectedTriple T F W).2.1.colLen j) ∧
      ∀ j, (selectedTriple T F W).2.2.colLen j ≤ Y.2.2.colLen j

/-- Let `T` be supported and fit in a rectangle with `b + a` rows. Suppose the labels less than
`b + a` outside `I`, `J` and `K` are the Schubert positions of `α`, `β` and `γ`, and `c^γ_{αβ}` is
positive. Then `ColumnIncidence` holds for the triple of complementary rows. The plane is given by
`fulton_9908012v3_eq_23_schubert_incidence`. On the output, the number of selected rows in a
column is `b` minus the number of jumps in the reversed prefix. -/
theorem columnIncidence_of_positions
    {a b w : ℕ} {I J K : Finset ℕ} {α β γ : YoungDiagram} {T : Triple}
    (ht : SupportedBox T (b+a) w) (ha : 0 < a) (hb : 0 < b)
    (hp : SchubertPositions a b (range (b+a) \ I) α)
    (hq : SchubertPositions a b (range (b+a) \ J) β)
    (hr : SchubertPositions a b (range (b+a) \ K) γ) (hc : 0 < lrCoeff α β γ) :
    ColumnIncidence T (fac2 T.1 T.2.1 T.2.2 I J K) a b := by
  intro F hF
  obtain ⟨W,hd,h⟩ := fulton_9908012v3_eq_23_schubert_incidence ha hb hp hq hr hc F hF
  have height {ρ : YoungDiagram} (hρ : ρ.length ≤ b+a) (j : ℕ) : ρ.colLen j ≤ b+a :=
    (ρ.colLen_anti 0 j (Nat.zero_le j)).trans hρ
  have count {ρ : YoungDiagram} (hρ : ρ.length ≤ b+a) (D : Finset ℕ) (j : ℕ) :
      (subRowsCompl ρ D).colLen j = (range (ρ.colLen j) ∩ (range (b+a) \ D)).card := by
    rw [subRowsCompl, colLen_subRows, ← inter_sdiff_assoc, ← inter_sdiff_assoc,
      inter_eq_left.mpr (range_subset_range.mpr (ρ.colLen_anti 0 j (Nat.zero_le j))),
      inter_eq_left.mpr (range_subset_range.mpr (height hρ j))]
  obtain ⟨hm,hn,hl⟩ := ht.heights
  refine ⟨W,hd,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · change (subRowsCompl T.1 I).colLen j ≤ (subRows T.1 (jumpRows F W (flagSide .left))).colLen j
    rw [count hm, colLen_jumpRows_input _ _ _ (by decide), card_flagJumpsBefore]
    exact (h _ (height hm j)).1
  · change (subRowsCompl T.2.1 J).colLen j ≤
      (subRows T.2.1 (jumpRows F W (flagSide .right))).colLen j
    rw [count hn, colLen_jumpRows_input _ _ _ (by decide), card_flagJumpsBefore]
    exact (h _ (height hn j)).2.1
  change (subRows T.2.2 (jumpRows F W (flagSide .out))).colLen j ≤
    (subRowsCompl T.2.2 K).colLen j
  rw [count hl]
  have he := colLen_jumpRows_output F W hF T.2.2 j
  rw [card_flagJumpsBefore, hd] at he
  have hh := (h _ (height hl j)).2.2
  omega

end UnionCorr.KTT
