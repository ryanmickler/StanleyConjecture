import StanleyConj.GenKTTSplitArtin
import StanleyConj.GenKTTJoinPoint

/-!
# Uniqueness of joined chart families

Let a family of the parent triple `T` be the disjoint union of families of two children `A` and
`B`, as after (2) in §2 of `notes/geometric_ktt/horn_separation.md`. Over an algebra `R` whose
residue map to ℂ has nilpotent kernel, the parent family and the ordered decomposition of its
residue point determine the two child families (`JoinPoint.children_unique`). Over any
commutative ring the two child families determine the parent family
(`joinedTriple_parent_unique`). `GenKTTDisjointGraph.lean` uses these for the uniqueness of
joining and splitting. The statements compare given families and do not assert that a join or a
splitting exists.
-/

namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn

variable {R : Type} [CommRing R]

/-- In one chart, two decompositions of the same family over `R` into disjoint families with the
same ordered residues are equal. This is the uniqueness in `split_artin_of_graph`. -/
private theorem chart_children_unique [Algebra ℂ R] {ρ σ τ : YoungDiagram}
    {x : ChartVar ρ → ℂ} {y : ChartVar σ → ℂ} {z : ChartVar τ → ℂ}
    {X X' : ChartVar ρ → R} {Y Y' : ChartVar σ → R} {Z : ChartVar τ → R}
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res))
    (hs : τ.size = ρ.size + σ.size) (hg : Etale.triple x y z ∈ unionSet ρ σ τ)
    (h : Honeycomb.Joined X Y Z) (h' : Honeycomb.Joined X' Y' Z)
    (hZ : res ∘ Z = z) (hX : res ∘ X = x) (hY : res ∘ Y = y)
    (hX' : res ∘ X' = x) (hY' : res ∘ Y' = y) :
    X = X' ∧ Y = Y' := by
  have he : (X, Y) = (X', Y') :=
    (split_artin_of_graph hs res hnil h.output hZ hg).unique ⟨hX, hY, h⟩ ⟨hX', hY', h'⟩
  exact Prod.mk.inj he

/-- In one chart, two families over `R` that are the disjoint union of the same two families are
equal. Both have the intersection of the two ideals as their ideal, and the monomial basis
determines the chart coordinates of that ideal. -/
private theorem chart_parent_unique {ρ σ τ : YoungDiagram}
    {X : ChartVar ρ → R} {Y : ChartVar σ → R} {Z Z' : ChartVar τ → R}
    (h : Honeycomb.Joined X Y Z) (h' : Honeycomb.Joined X Y Z') : Z = Z' :=
  (chart_of_monomialBasis τ _ (chart_monomialBasis τ Z h.output).1).unique
    ⟨h.output, rfl⟩ ⟨h'.output, h'.ideal.trans h.ideal.symm⟩

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}
    {X X' : A.V → R} {Y Y' : B.V → R} {Z Z' : T.V → R}

/-- Let `z` be the disjoint union of `x` and `y`, let the residue map have nilpotent kernel, and
let `Z` be a family over `R` with residue `z`. If `(X, Y)` and `(X', Y')` are pairs of families
with residues `(x, y)` and `Z` is the disjoint union of either pair in all three diagrams, then
`X = X'` and `Y = Y'`. The residues fix the order of the two children. -/
theorem JoinPoint.children_unique [Algebra ℂ R] (J : JoinPoint T A B x y z)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res))
    (hZ : res ∘ Z = z) (hX : res ∘ X = x) (hY : res ∘ Y = y)
    (hX' : res ∘ X' = x) (hY' : res ∘ Y' = y)
    (h : Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z)
    (h' : Honeycomb.JoinedTriple A.honey B.honey T.honey X' Y' Z) :
    X = X' ∧ Y = Y' := by
  obtain ⟨hx₁, hy₁⟩ := chart_children_unique res hnil J.hm J.mu h.h₁ h'.h₁
    (congrArg comp1 hZ) (congrArg comp1 hX) (congrArg comp1 hY)
    (congrArg comp1 hX') (congrArg comp1 hY')
  obtain ⟨hx₂, hy₂⟩ := chart_children_unique res hnil J.hn J.nu h.h₂ h'.h₂
    (congrArg comp2 hZ) (congrArg comp2 hX) (congrArg comp2 hY)
    (congrArg comp2 hX') (congrArg comp2 hY')
  obtain ⟨hx₃, hy₃⟩ := chart_children_unique res hnil J.hl J.lam h.h₃ h'.h₃
    (congrArg comp3 hZ) (congrArg comp3 hX) (congrArg comp3 hY)
    (congrArg comp3 hX') (congrArg comp3 hY')
  exact ⟨Etale.triple_ext hx₁ hx₂ hx₃, Etale.triple_ext hy₁ hy₂ hy₃⟩

/-- Two parent families over a commutative ring that are the disjoint union of the same two child
families in all three diagrams are equal. -/
theorem joinedTriple_parent_unique
    (h : Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z)
    (h' : Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z') :
    Z = Z' :=
  Etale.triple_ext (chart_parent_unique h.h₁ h'.h₁)
    (chart_parent_unique h.h₂ h'.h₂) (chart_parent_unique h.h₃ h'.h₃)

end UnionCorr.KTT
