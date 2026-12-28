import StanleyConj.GenKTTDecomposition

/-!
# Regrouping the smaller triples in Geometric KTT

We formalize the last argument of Section 5 of
`notes/geometric_ktt/horn_separation.md`. Let T be the row union of X and Y,
and let T also be a row union of smaller triples. Suppose that the rows of
each smaller triple are allocated to X and Y, and that the restriction maps
in (8) exist. If the multiplicity of T is the product of those of X and Y, a
smaller triple can be divided between X and Y only when the triple whose
copies are divided has multiplicity one and hence is smooth. The tangent
dimensions of the smaller triples then regroup, and inequality (3) for row
unions gives e(T) = e(X) + e(Y) in `RowDecomposition.tangentDim_split`.

The allocation, the restriction maps and inequality (3) are hypotheses here.
The first two are constructed in `GenKTTFlagAllocation` and
`GenKTTJumpAllocation`, and the inequality is proved in `GenKTTDisjointLift`.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth
open scoped TensorProduct

/-- The Schur Littlewood–Richardson coefficient of a triple. -/
abbrev Triple.multiplicity (T : Triple) := lrCoeff T.1 T.2.1 T.2.2

/-- T is the row union of the triples in the list: on each of the three
diagrams the rows of T are the multiset union of the rows of the members. The
condition is stated by adding column heights, so rows of length zero are
ignored. The row union of the empty list is the empty triple. -/
def RowUnion (T : Triple) (l : List Triple) : Prop :=
  (∀ j, T.1.colLen j = (l.map fun U => U.1.colLen j).sum) ∧
  (∀ j, T.2.1.colLen j = (l.map fun U => U.2.1.colLen j).sum) ∧
  (∀ j, T.2.2.colLen j = (l.map fun U => U.2.2.colLen j).sum)

/-- Inequality (3) for a finite list of summands of positive multiplicity: the
tangent dimension of their row union is at least the sum of theirs. This is
the statement alone. Its proof is `tangentLowerBound_holds` in
`GenKTTDisjointLift`. -/
def TangentLowerBound : Prop :=
  ∀ (T : Triple) (l : List Triple), RowUnion T l → (∀ U ∈ l, 0 < Triple.multiplicity U) →
    (l.map Triple.tangentDim).sum ≤ T.tangentDim

/-- The restriction maps of (8), when the factors X and Y of T have a common
row summand C. The data consist of vector spaces of sections for T, X, Y and
C, whose dimensions are the four multiplicities, an injective map from the
sections of T to the tensor product of those of Y and X, and surjective maps
from the sections of X and of Y to those of C. The composite into two copies
of the sections of C is unchanged when the two copies are interchanged. -/
structure RestrictionData (T X Y C : Triple) where
  /-- Determinant sections on the parent. -/
  parent : Type
  /-- Sections on the first factor. -/
  left : Type
  /-- Sections on the second factor. -/
  right : Type
  /-- Sections on the common row summand. -/
  common : Type
  [gT : AddCommGroup parent]
  [gX : AddCommGroup left]
  [gY : AddCommGroup right]
  [gC : AddCommGroup common]
  [mT : Module ℂ parent]
  [mX : Module ℂ left]
  [mY : Module ℂ right]
  [mC : Module ℂ common]
  [fX : FiniteDimensional ℂ left]
  [fY : FiniteDimensional ℂ right]
  [fC : FiniteDimensional ℂ common]
  /-- Restriction of the sections of T to the locus of split flags. The factor
  for Y comes first in the tensor product. -/
  r : parent →ₗ[ℂ] right ⊗[ℂ] left
  /-- Restriction of the sections of X to the common summand C, with the flags
  on the remaining rows of X held fixed. -/
  pX : left →ₗ[ℂ] common
  /-- Restriction of the sections of Y to the common summand C, with the flags
  on the remaining rows of Y held fixed. -/
  pY : right →ₗ[ℂ] common
  /-- A section of T is determined by its restriction. -/
  inj : Function.Injective r
  /-- Every section on C is the restriction of a section of X. -/
  ontoX : Function.Surjective pX
  /-- Every section on C is the restriction of a section of Y. -/
  ontoY : Function.Surjective pY
  /-- The restriction of a section of T to two copies of C is a symmetric
  tensor. -/
  flip : ∀ x, TensorProduct.comm ℂ common common (TensorProduct.map pY pX (r x)) =
    TensorProduct.map pY pX (r x)
  /-- The multiplicity of T is the dimension of its space of sections. -/
  dimT : T.multiplicity = (Module.finrank ℂ parent : ℚ)
  /-- The multiplicity of X is the dimension of its space of sections. -/
  dimX : X.multiplicity = (Module.finrank ℂ left : ℚ)
  /-- The multiplicity of Y is the dimension of its space of sections. -/
  dimY : Y.multiplicity = (Module.finrank ℂ right : ℚ)
  /-- The multiplicity of C is the dimension of its space of sections. -/
  dimC : C.multiplicity = (Module.finrank ℂ common : ℚ)

attribute [instance] RestrictionData.gT RestrictionData.gX RestrictionData.gY RestrictionData.gC
  RestrictionData.mT RestrictionData.mX RestrictionData.mY RestrictionData.mC
  RestrictionData.fX RestrictionData.fY RestrictionData.fC

variable {T X Y C U A B : Triple} {a d : ℕ} {l x y : List Triple}

/-- Suppose that the multiplicity of T is the product of those of X and Y, and
that the restriction maps exist for a common summand C of positive
multiplicity. Then C has multiplicity one, by the bound (6) proved in
`GenKTTAlternating`. -/
theorem RestrictionData.one (D : RestrictionData T X Y C)
    (hm : T.multiplicity = X.multiplicity * Y.multiplicity) (hc : 0 < C.multiplicity) :
    C.multiplicity = 1 :=
  lrCoeff_common_summand_eq_one D.r D.pY D.pX D.inj D.ontoY D.ontoX D.flip
    D.dimT D.dimX D.dimY D.dimC hm hc

/-- `Allocation T X Y l x y` distributes the triples of the list `l` between X
and Y. Each triple goes entirely to X, entirely to Y, or is divided with the
same proper fraction a/d on every row length of the three diagrams. The lists
`x` and `y` collect the parts given to X and to Y. For a divided triple the
data include the restriction maps for every C of positive multiplicity whose
repetitions give the triple and its two parts. The definition assumes neither
positive multiplicity of the parts nor additivity of tangent dimensions. -/
inductive Allocation (T X Y : Triple) : List Triple → List Triple → List Triple → Prop where
  /-- No summands remain. -/
  | nil : Allocation T X Y [] [] []
  /-- Give the whole next summand to X. -/
  | left {U : Triple} {l x y : List Triple} : Allocation T X Y l x y → Allocation T X Y (U :: l) (U :: x) y
  /-- Give the whole next summand to Y. -/
  | right {U : Triple} {l x y : List Triple} : Allocation T X Y l x y → Allocation T X Y (U :: l) x (U :: y)
  /-- Give the fraction a/d of the next summand U to Y, as the triple B, and the
  rest to X, as the triple A. The restriction maps are those of T, X and Y. -/
  | proper {U A B : Triple} {a d : ℕ} {l x y : List Triple} (h : ProportionalRowSplit U A B a d) (ha : 0 < a) (hd : a < d)
      (maps : ∀ (C : Triple) (p q : ℕ), 0 < p → 0 < q → RowRepetition U C (p+q) →
        RowRepetition A C p → RowRepetition B C q → 0 < C.multiplicity →
        Nonempty (RestrictionData T X Y C)) (rest : Allocation T X Y l x y) :
      Allocation T X Y (U :: l) (A :: x) (B :: y)

/-- Suppose that the multiplicity of T is the product of those of X and Y and
that every triple in `l` has positive multiplicity. Then every triple in `x`
and `y` has positive multiplicity, and the tangent dimensions of the triples
in `x` and `y` together have the same sum as those in `l`. For a divided
triple the proof uses (6), saturation, the stretching of multiplicity one and
the smoothness of the union at triples of multiplicity one. -/
theorem Allocation.regroup (h : Allocation T X Y l x y)
    (hm : T.multiplicity = X.multiplicity * Y.multiplicity)
    (hl : ∀ V ∈ l, 0 < Triple.multiplicity V) :
    (∀ V ∈ x, 0 < Triple.multiplicity V) ∧ (∀ V ∈ y, 0 < Triple.multiplicity V) ∧
    (l.map Triple.tangentDim).sum = (x.map Triple.tangentDim).sum + (y.map Triple.tangentDim).sum := by
  induction h with
  | nil => simp
  | left _ ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨hx, hy, he⟩ := ih hl.2
    exact ⟨List.forall_mem_cons.mpr ⟨hl.1, hx⟩, hy, by simp [he, add_assoc]⟩
  | right _ ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨hx, hy, he⟩ := ih hl.2
    exact ⟨hx, List.forall_mem_cons.mpr ⟨hl.1, hy⟩, by simp [he, add_left_comm]⟩
  | proper h ha hd maps _ ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨hx, hy, he⟩ := ih hl.2
    obtain ⟨C, p, q, hp, hq, hU, hA, hB, hc, h₁, h₂⟩ :=
      h.exists_supported_rowRepetition ha hd hl.1
    obtain ⟨D⟩ := maps C p q hp hq hU hA hB hc
    have e := tangentDim_add_of_rowRepetition hU hA hB hp hq (D.one hm hc)
    refine ⟨List.forall_mem_cons.mpr ⟨h₁, hx⟩, List.forall_mem_cons.mpr ⟨h₂, hy⟩, ?_⟩
    simp only [List.map_cons, List.sum_cons, e, he]
    omega

/-- **Tangent dimension equality for the prescribed split.** Let T be the row
union of X and Y, of positive multiplicities whose product is that of T. Given
a decomposition of T into terminal pieces, an allocation of these pieces to X
and Y, and inequality (3), we have e(T) = e(X) + e(Y). The decomposition gives
the upper bound in (5) for e(T). Applying (3) to the two lists bounds this by
e(X) + e(Y), and applying (3) to the pair X, Y gives the opposite bound. -/
theorem RowDecomposition.tangentDim_split (h : RowDecomposition T T.tangentDim l)
    (lower : TangentLowerBound) (hm : T.multiplicity = X.multiplicity * Y.multiplicity)
    (hX : 0 < X.multiplicity) (hY : 0 < Y.multiplicity) (hT : RowUnion T [X,Y])
    (halloc : Allocation T X Y l x y) (hx : RowUnion X x) (hy : RowUnion Y y) :
    T.tangentDim = X.tangentDim + Y.tangentDim := by
  have hp : ∀ U ∈ l, 0 < Triple.multiplicity U := by
    intro U hU
    have ht := h.terminal U hU
    exact Horn.positive_of_onUnion ht.2.1 ht.2.2.1
  obtain ⟨ha, hb, he⟩ := halloc.regroup hm hp
  refine le_antisymm (h.dim.trans (he.le.trans (Nat.add_le_add (lower X x hx ha)
    (lower Y y hy hb)))) ?_
  simpa using lower T [X,Y] hT (by simp [hX, hY])

end UnionCorr.KTT
