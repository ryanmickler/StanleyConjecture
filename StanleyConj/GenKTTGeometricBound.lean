import StanleyConj.GenKTTCollisionPath

/-!
# The lower bound using geometric support

Write `e(U)` for the tangent dimension of the union correspondence of `U` at its monomial point
(`Triple.tangentDim`). This module proves the inequality (3), `e(T) ≥ e(A) + e(B)`, in §2 of
`notes/geometric_ktt/horn_separation.md` from geometric hypotheses. They are that the monomial
points of the children lie on their union correspondences and that the output size of each child
is the sum of its input sizes. The proof does not use the comparison with Schur coefficients.
Specialization along the path (2) also shows that the monomial point of the row union lies on its
union correspondence.

`RowUnion.geometric_bound` iterates the inequality over a finite list.
`RowDecomposition.tangentDim_eq` deduces the equality of tangent dimensions in (5) of §3.
-/

noncomputable section
namespace UnionCorr.KTT

open WGA MvPolynomial YoungDiagram StanleySmooth StanleySmooth.Horn

/-- The output size of `T` is the sum of its two input sizes, and the monomial point of `T` lies
on the union correspondence. -/
def Triple.onUnionOfSize (T : Triple) : Prop :=
  T.2.2.size = T.1.size + T.2.1.size ∧ T.OnU

/-- The origin of the chart lies on the reduced union correspondence if and only if `Triple.OnU`
holds. The origin is the monomial point. -/
theorem Triple.onUnionAt_zero_iff (T : Triple) : T.onUnionAt 0 ↔ T.OnU := by
  constructor
  · intro hu f hf
    simpa only [aeval_eq_eval, eval_zero] using hu f hf
  intro h f hf
  rw [aeval_eq_eval, eval_zero]
  exact h f hf

/-- Let `T` be the row union of two children that satisfy `Triple.onUnionOfSize`. Then `T`
satisfies it as well, and the inequality (3) holds, `e(A) + e(B) ≤ e(T)`. Any of the diagrams may
be empty. -/
theorem RowUnion.pair_geometric {T A B : Triple} (hr : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize) :
    T.onUnionOfSize ∧ A.tangentDim + B.tangentDim ≤ T.tangentDim := by
  obtain ⟨z,hz,J⟩ := hr.centres
  obtain ⟨hu,hd,-⟩ := J.at_centres ha.1 hb.1
    (A.onUnionAt_zero_iff.mpr ha.2) (B.onUnionAt_zero_iff.mpr hb.2)
  have h := collision_mem hz hu 0
  rw [collision_zero hz] at h
  refine ⟨⟨?_, T.onUnionAt_zero_iff.mp h⟩, hd.symm.le.trans (finrank_fixed_le_origin hz)⟩
  rw [J.hl, J.hm, J.hn, ha.1, hb.1]
  omega

/-- **The inequality (3) for a finite list.** If `T` is the row union of the triples in `l`, and
each of them satisfies `Triple.onUnionOfSize`, then the sum of their tangent dimensions is at
most the tangent dimension of `T`. -/
theorem RowUnion.geometric_bound {T : Triple} {l : List Triple} (h : RowUnion T l)
    (hp : ∀ A ∈ l, Triple.onUnionOfSize A) :
    (l.map Triple.tangentDim).sum ≤ T.tangentDim := by
  apply h.bound_by_pairs hp
  intro A B ha hb
  obtain ⟨μ, hμ⟩ := merge_rows A.1 B.1
  obtain ⟨ν, hν⟩ := merge_rows A.2.1 B.2.1
  obtain ⟨lam, hl⟩ := merge_rows A.2.2 B.2.2
  have hT : RowUnion (μ,ν,lam) [A,B] := by
    simp only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact ⟨hμ,hν,hl⟩
  exact ⟨_, hT, hT.pair_geometric ha hb⟩

/-- Let `l` be a decomposition of `T` into terminal pieces whose tangent dimensions have sum at
least that of `T`. Then the sum equals the tangent dimension of `T`, which is the equality in
(5). It holds for every such decomposition, whatever its construction. -/
theorem RowDecomposition.tangentDim_eq {T : Triple} {l : List Triple}
    (h : RowDecomposition T T.tangentDim l) :
    T.tangentDim = (l.map Triple.tangentDim).sum := by
  refine le_antisymm h.dim (RowUnion.geometric_bound ⟨h.mu,h.nu,h.lam⟩ ?_)
  exact fun U hU => ⟨(h.terminal U hU).2.1,(h.terminal U hU).2.2.1⟩

end UnionCorr.KTT
