import StanleyConj.GenKTTCentres
import StanleyConj.GenKTTJoinLinear

/-!
# The prescribed point of the collision family

Put `s = 1` in the path (2) of `notes/geometric_ktt/horn_separation.md`. The first child is then
supported at `(0, 1)` and the second at `(0, 0)`. `RowUnion.centres` constructs the corresponding
point `z` in the chart of the parent `T`. `JoinPoint.finrank_le` bounds the tangent dimension of
the union correspondence at `z` from above by the sum of the tangent dimensions of the two
children at their monomial points. The proof splits tangent vectors at disjoint supports. The
opposite bound is proved in `GenKTTDisjointLift.lean`.
-/

noncomputable section
namespace UnionCorr.KTT

open WGA MvPolynomial Module StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {z : T.V → ℂ}

/-- The chart point obtained by moving the three monomial schemes of `A` from the origin of the
plane to `(0, 1)`. `Move.triple P` subtracts `P` from the support, so the vector here is `-![0,
1]`. -/
def Triple.displaced (A : Triple) : A.V → ℂ := Move.triple (- ![0,1]) 0

/-- In each of the three diagrams let the rows of `T` be the rows of `A` and `B` together. Then
the chart of `T` contains a point `z` which is the disjoint union of `A` moved to `(0, 1)` and
`B` at the origin. This is the point of (2) at `s = 1`. All coordinates of `z` of nonzero
horizontal weight are zero. The monomial points of `A` and `B` are not required to lie on their
union correspondences. -/
theorem RowUnion.centres (h : RowUnion T [A,B]) :
    ∃ z : T.V → ℂ, XFixedTriple z ∧ JoinPoint T A B A.displaced 0 z := by
  rcases h with ⟨hm,hn,hl⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm hn hl
  obtain ⟨m,hxm,hgm⟩ := exists_centres hm
  obtain ⟨n,hxn,hgn⟩ := exists_centres hn
  obtain ⟨l,hxl,hgl⟩ := exists_centres hl
  refine ⟨Etale.triple m n l, ?_, size_of_column_sum hm, size_of_column_sum hn,
    size_of_column_sum hl, hgm, hgn, hgl⟩
  intro i
  rcases i with i | i | i
  · exact hxm i
  · exact hxn i
  · exact hxl i

/-- Translating the displaced triple down by one unit gives the monomial point of `A`, which is
the origin of its chart. -/
theorem Triple.displaced_back (A : Triple) :
    Move.triple ![0,1] A.displaced = 0 :=
  Move.triple_neg_zero (P := ![0,1]) rfl

/-- If the Schur coefficient of `A` is positive, the monomial point of `A` lies on the reduced
union correspondence. This is `onUnion_of_lrCoeff` in chart coordinates. -/
theorem Triple.onUnionAt_zero (h : 0 < A.multiplicity) : A.onUnionAt 0 := by
  have hu := onUnion_of_lrCoeff (lrCoeff_ne_zero_size h.ne').symm h.ne'
  intro f hf
  rw [aeval_eq_eval, eval_zero]
  exact hu f hf

/-- Suppose that the monomial point of `A` lies on the union correspondence. Then the displaced
point lies on it too, and vertical translation gives an injective linear map from the tangent
space at the monomial point to the tangent space at the displaced point. -/
theorem Triple.translate_out (h : A.onUnionAt 0) :
    A.onUnionAt A.displaced ∧
    ∃ L : A.tangent →ₗ[ℂ] A.tangentAt A.displaced, Function.Injective L := by
  have hp : (- ![0,1] : Fin 2 → ℂ) 0 = 0 := by simp
  have ht : ∀ v ∈ A.tangent, Move.linearT A.1 A.2.1 A.2.2 (- ![0,1]) v ∈
      A.tangentAt A.displaced := fun _ hv => (Move.translate_jet hp h hv).2
  refine ⟨(Move.translate_jet hp h (Submodule.zero_mem A.tangent)).1,
    (Move.linearT A.1 A.2.1 A.2.2 (- ![0,1])).restrict ht, ?_⟩
  exact fun _ _ e => Subtype.ext (Move.linearT_injective hp (congrArg Subtype.val e))

/-- Let `z` be the disjoint union of `A` at `(0, 1)` and `B` at the origin, where the output size
of each child is the sum of its input sizes. If `z` lies on the union correspondence of `T`, the
tangent space at `z` has dimension at most the sum of the tangent dimensions of `A` and `B` at
their monomial points. The disjointness hypotheses of `etale_split_finrank_le` hold because the
two ordinates differ. -/
theorem JoinPoint.finrank_le (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.2.2.size = A.1.size + A.2.1.size)
    (hb : B.2.2.size = B.1.size + B.2.1.size) (hz : T.onUnionAt z) :
    finrank ℂ (T.tangentAt z) ≤ A.tangentDim + B.tangentDim := by
  have hs : T.2.2.size = T.1.size + T.2.1.size := by rw [J.hl, J.hm, J.hn, ha, hb]; omega
  have hd := etale_split_finrank_le (x := A.displaced) (y := 0) (z := z)
    hs J.hm J.hn J.hl hz J.mu J.nu J.lam
    (centres_coprime A.2.2 B.1) (centres_coprime A.2.2 B.2.1)
    (centres_coprime A.1 B.2.2).symm (centres_coprime A.2.1 B.2.2).symm
  exact hd.trans (Nat.add_le_add_right (finrank_move_le (P := ![0,1]) rfl A.displaced_back) _)

end UnionCorr.KTT
