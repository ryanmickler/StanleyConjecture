import StanleyConj.GenKTTJoinBasis

/-!
# Geometric KTT in the tangent spaces of the Hilbert schemes

This file proves the ambient form of Geometric KTT, `geometricKTT_holds`. For every essential Horn
splitting of a triple `T` on the union correspondence, the tangent space of the product of Hilbert
schemes at the monomial point of `T` has linear coordinates that divide into coordinates for the
two children, and in these coordinates the ideal of the tangent cone of `T` is the ideal of the
product of the children's cones. This is (1) of `notes/geometric_ktt/gktt_weights.md`. It is
stronger than the linear isomorphism of cones in Statement 1.2, because it includes the linear
equations of the cones in the tangent space. The Macdonald coefficient needs these equations.

The proof is in §6 of the same note. It first finds a basis of the linear forms on the cone of `T`
that respects the two children (`GenKTTPureForms`). It then adds coordinates that vanish on the
cones and pairs them by horizontal weight (`GenKTTAmbientMatch`).
-/

namespace UnionCorr.KTT
open MvPolynomial Geo StanleySmooth StanleySmooth.Horn
variable {T A B : Triple}

/-- The weight `linearWeight r s` has dilation degree one. -/
theorem linearWeight_degree (r s : ℤ) : linearWeight r s .deg = 1 := by
  simp [linearWeight,wt2]

/-- **Simultaneous coordinates for a row union.** Let the rows of `T` be the rows of `A` and
`B` together, in each of the three diagrams. Suppose that in `A` and in `B` the size of the
output is the sum of the sizes of the inputs, that the monomial points of `A` and `B` lie on
their union correspondences, and that the tangent dimension of `T` is the sum of those of `A`
and `B`. Then `T`, `A` and `B` have simultaneous coordinates (`SplitCoordinates`). There is no
hypothesis on Littlewood–Richardson coefficients or Horn inequalities. -/
theorem RowUnion.splitCoordinates (h : RowUnion T [A,B]) (ha : A.onUnionOfSize)
    (hb : B.onUnionOfSize) (ht : T.tangentDim = A.tangentDim + B.tangentDim) :
    Nonempty (SplitCoordinates T A B) := by
  classical
  obtain ⟨P⟩ := TangentCoordinates.nonempty T.1 T.2.1 T.2.2
  obtain ⟨Q⟩ := TangentCoordinates.nonempty A.1 A.2.1 A.2.2
  obtain ⟨R⟩ := TangentCoordinates.nonempty B.1 B.2.1 B.2.2
  obtain ⟨e,ι,κ,fi,fk,a,b,he,hx,hy,hl,hs⟩ := h.pureForms ha hb ht P Q R
  unfold PureForm at hx hy
  choose r₁ s₁ t₁ p hp using hx
  choose r₂ s₂ t₂ q hq using hy
  have hp' (i : ι) := (hp i).2.1
  have hq' (j : κ) := (hq j).2.1
  have hx' (i : ι) := (hp i).2.2
  have hy' (j : κ) := (hq j).2.2
  obtain ⟨⟨h₁,l₁⟩,⟨h₂,l₂⟩⟩ := child_bases (P := P) Q R ha.2 hb.2 he a b p q
    (fun i => ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous Q.degree (hp' i)
      (linearWeight_degree _ _))
    (fun j => ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous R.degree (hq' j)
      (linearWeight_degree _ _)) hx' hy' hl hs
  obtain ⟨α,fα,U,u,hu,hU⟩ := adapt_ambient Q
    (fun i => linearWeight (r₁ i) (t₁ i)) (fun _ => linearWeight_degree _ _)
    _ h₁ l₁ (fun i => ⟨p i,hp' i,rfl⟩)
  obtain ⟨β,fβ,V,v,hv,hV⟩ := adapt_ambient R
    (fun j => linearWeight (r₂ j) (t₂ j)) (fun _ => linearWeight_degree _ _)
    _ h₂ l₂ (fun j => ⟨q j,hq' j,rfl⟩)
  let w := Sum.elim (fun i => linearWeight (r₁ i) (s₁ i))
    (fun j => linearWeight (r₂ j) (s₂ j))
  have hw (i : ι ⊕ κ) : w i .deg = 1 := by
    cases i <;> exact linearWeight_degree _ _
  obtain ⟨γ,fγ,W,z,hz,hW⟩ := adapt_ambient P w hw _ hs hl
    (by rintro (i|j); exact (hp i).1; exact (hq j).1)
  obtain ⟨d,hd,hm⟩ := h.ambientMatch W U V z u v
    (by intro i; rw [hz,hu]; simp [w,linearWeight,wt2])
    (by intro j; rw [hz,hv]; simp [w,linearWeight,wt2])
  apply splitCoordinates_of_reindex W U V z u v d hd
  rw [hW,hU,hV]
  exact aligned_kernel e a b p q h₁.ge h₂.ge hx' hy' d (hm _ a b 0)

/-- The separation statement `AmbientSeparation`. Let the rows of `T` be the rows of `A` and
`B` together, let the Littlewood–Richardson coefficients of `T`, `A` and `B` be positive, and
let the tangent dimension of `T` be the sum of those of `A` and `B`. Then the three triples
have simultaneous coordinates. The proof uses positivity for `A` and `B` only, to show that
their monomial points lie on their union correspondences. -/
theorem ambientSeparation_holds : AmbientSeparation := by
  intro T A B h _ ha hb ht
  exact h.splitCoordinates (Triple.onUnionOfSize_of_positive ha)
    (Triple.onUnionOfSize_of_positive hb) ht

/-- **Geometric KTT in simultaneous ambient coordinates.** This is the form of Geometric KTT
used for the Macdonald coefficient.

**Hypotheses.** They are those of `kttStatement_holds`, together with the condition that the
monomial point lies on the union correspondence. Let `μ`, `ν`, `λ` be partitions with
`|λ| = |μ| + |ν|`, and let `I`, `J`, `K` be finite sets of row numbers, counted from 0. Write
`ρ_I` for the partition formed by the rows of `ρ` with numbers in `I`, and `p(I)` for the
partition with parts `i_a - a`, where `i_0 < i_1 < …` are the elements of `I`. Assume that

* `|λ_K| = |μ_I| + |ν_J|` (`IsSplitting`);
* `I`, `J` and `K` have the same number of elements, and the Littlewood–Richardson coefficient
  `c^{p(K)}_{p(I) p(J)}` is one (`IsEssentialHorn`);
* the monomial point of `T = (μ, ν; λ)` lies on the union correspondence.

**Conclusion.** Let `A = (μ_I, ν_J; λ_K)`, and let `B` be the triple formed by the remaining
rows. The ambient space of a triple is the tangent space, at its monomial point, of the product
of the three Hilbert schemes of points in the plane. It contains the tangent cone of the union
correspondence. The theorem gives linear coordinates on the ambient spaces of `T`, `A` and `B`,
all of them weight vectors for the torus of the plane, and a bijection of the coordinates of
`A` and `B` together with those of `T` such that

* the ideal of the tangent cone of `T` becomes the ideal of the product of the tangent cones of
  `A` and `B`. This is an equality of ideals, not only of radicals, and it includes the linear
  equations;
* matched coordinates have equal horizontal weights.

The vertical weights of matched coordinates may differ. The differences
`SplitCoordinates.gamma` are the weights of a one-parameter group on each factor, and this
group preserves the cone of that factor (`gamma_left_homogeneous` and `gamma_right_homogeneous`
in `GenKTTAction`). The Littlewood–Richardson coefficients of the triples may be larger than
one, and `A` or `B` may be empty.

The proof depends on the seven published results listed in the section "The cited results" of
`notes/geometric_ktt/geometric_ktt.md`, which are admitted in Lean. -/
theorem geometricKTT_holds : GeometricKTT := by
  intro μ ν lam I J K hs hspl hH hon
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact (rowUnion_factors _ _ _ _ _ _).splitCoordinates ha hb
    (tangentDim_split_of_essential hs hspl hH hon)

end UnionCorr.KTT
