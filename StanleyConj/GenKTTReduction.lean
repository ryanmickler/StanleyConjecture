import StanleyConj.GenKTTFactorization
import StanleyConj.GenKTTProportion
import StanleyConj.GenKTTGeometricBound

/-!
# Reduction of Geometric KTT to geometric inputs

We state two geometric inputs to the proof of Geometric KTT as propositions.
`FlagAllocation` distributes the terminal pieces of a triple between the two
triples of a prescribed row splitting, with the restriction maps of Sections
4–5 of `notes/geometric_ktt/horn_separation.md`. `AmbientSeparation` passes
from equality of tangent dimensions in (3) to simultaneous coordinates on the
tangent cones. They are hypotheses here. The first is proved as
`flagAllocation_holds` in `GenKTTTangentSplit` and the second as
`ambientSeparation_holds` in `GenKTTAmbientTheorem`.

The main result of this module, `tangentDim_split_of_factorization`, deduces
from the first input that the tangent dimension is additive on a prescribed
row splitting. The Horn index coefficient may be any positive number, and the
factorization of the Littlewood–Richardson coefficient is a hypothesis. When
the index coefficient is one, the factorization is the theorem of King, Tollu
and Toumazet. When the parent has multiplicity one, additivity follows from
smoothness and needs no allocation.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth

/-- Three row sets of equal size whose Horn index coefficient is positive,
possibly greater than one. Tightness of the Horn inequality and factorization of
the Littlewood–Richardson coefficient are not part of this condition. -/
abbrev IsPositiveHorn := IsHornTriple

/-- An essential Horn inequality has positive index coefficient. -/
theorem IsEssentialHorn.positive {I J K : Finset ℕ} (h : IsEssentialHorn I J K) :
    IsPositiveHorn I J K :=
  ⟨h.1, h.2.1, h.2.2.symm ▸ (show (0 : ℚ) < 1 from zero_lt_one)⟩

/-- **Flag allocation** (statement). Take a supported size-matched triple, a
tight Horn splitting with positive index coefficient whose two triples have
positive multiplicity, and any list of triples with proportional selections
whose row union is the original triple. Then the list has an `Allocation` to
the two triples of the splitting, with the restriction maps (8), such that the
allocated parts have the prescribed triples as their row unions. The statement
does not involve tangent spaces. It is proved as `flagAllocation_holds` in
`GenKTTTangentSplit`. -/
def FlagAllocation : Prop :=
  ∀ (μ ν lam : YoungDiagram) (I J K : Finset ℕ),
    lam.size = μ.size + ν.size → IsSplitting μ ν lam I J K → IsPositiveHorn I J K →
    OnUnion μ ν lam → 0 < (fac1 μ ν lam I J K).multiplicity →
    0 < (fac2 μ ν lam I J K).multiplicity → ∀ l : List Triple, RowUnion (μ,ν,lam) l →
    (∀ U ∈ l, Triple.proportionalSelections U) →
    ∃ x y, Allocation (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K) l x y ∧
      RowUnion (fac1 μ ν lam I J K) x ∧ RowUnion (fac2 μ ν lam I J K) y

/-- **Ambient separation** (statement). Let T be the row union of X and Y, all
three of positive multiplicity. If the tangent dimension of T is the sum of
those of X and Y, then T, X and Y have simultaneous coordinates
(`SplitCoordinates`). The multiplicities may be any positive numbers, and no
Horn inequality is assumed. It is proved as `ambientSeparation_holds` in
`GenKTTAmbientTheorem`. -/
def AmbientSeparation : Prop :=
  ∀ (T X Y : Triple), RowUnion T [X,Y] → 0 < T.multiplicity → 0 < X.multiplicity →
    0 < Y.multiplicity → T.tangentDim = X.tangentDim + Y.tangentDim →
    Nonempty (SplitCoordinates T X Y)

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- A triple is the row union of the triple of its selected rows and the triple
of its remaining rows, for any three row sets. -/
theorem rowUnion_factors (μ ν lam : YoungDiagram) (I J K : Finset ℕ) :
    RowUnion (μ,ν,lam) [fac1 μ ν lam I J K, fac2 μ ν lam I J K] := by
  simp only [RowUnion, fac1, fac2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, colLen_subRows_add, and_self, implies_true]

/-- At an essential Horn splitting of a triple of multiplicity one, the tangent
dimension of the triple is the sum of those of its two factors. All three
unions are smooth at their monomial points, of dimension twice the output
size. -/
theorem tangentDim_split_of_one (hc : lrCoeff μ ν lam = 1)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    Triple.tangentDim (μ,ν,lam) = (fac1 μ ν lam I J K).tangentDim +
      (fac2 μ ν lam I J K).tangentDim := by
  obtain ⟨hA, hB⟩ := lrCoeff_factors_eq_one hc hspl hH
  rw [Triple.tangentDim_of_one (T := (μ,ν,lam)) hc,
    Triple.tangentDim_of_one (T := fac1 μ ν lam I J K) hA,
    Triple.tangentDim_of_one (T := fac2 μ ν lam I J K) hB]
  simp only [fac1, fac2, ← Nat.mul_add, size_subRows_add]

/-- **Terminal decomposition with equality**, equation (5). A supported
size-matched triple with nonempty output is the row union of terminal triples
whose tangent dimensions add to that of the triple. Each of them has
proportional selections at every tight Horn inequality of positive index
coefficient at its output rank. -/
theorem decompose_proportional_eq {T : Triple} (hp : 0 < T.2.2.size)
    (hs : T.2.2.size = T.1.size + T.2.1.size) (hon : T.OnU) :
    ∃ l, RowDecomposition T T.tangentDim l ∧
      (∀ U ∈ l, Triple.proportionalSelections U) ∧
      T.tangentDim = (l.map Triple.tangentDim).sum := by
  obtain ⟨l, hl, hprop⟩ := decompose_proportional hp hs hon
  exact ⟨l, hl, hprop, hl.tangentDim_eq⟩

/-- **Regrouping for a positive Horn index.** Assume `FlagAllocation`. Take a
supported size-matched triple with nonempty output and a tight Horn splitting
with positive index coefficient. If the multiplicity of the triple is the
product of those of its two factors, its tangent dimension is the sum of
theirs. -/
theorem tangentDim_split_of_factorization (flags : FlagAllocation)
    (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsPositiveHorn I J K) (hon : OnUnion μ ν lam)
    (hm : lrCoeff μ ν lam = (fac1 μ ν lam I J K).multiplicity *
      (fac2 μ ν lam I J K).multiplicity) :
    Triple.tangentDim (μ,ν,lam) = (fac1 μ ν lam I J K).tangentDim +
      (fac2 μ ν lam I J K).tangentDim := by
  obtain ⟨l, hl, hprop⟩ := decompose_proportional (T := (μ,ν,lam)) hp hs hon
  have ht := Horn.positive_of_onUnion hs hon
  rw [hm] at ht
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp ht.ne'
  have hA := Horn.positive_of_onUnion hspl (onUnion_of_lrCoeff hspl ha)
  have hB := Horn.positive_of_onUnion (complement_size hs hspl)
    (onUnion_of_lrCoeff (complement_size hs hspl) hb)
  obtain ⟨x, y, halloc, hx, hy⟩ :=
    flags μ ν lam I J K hs hspl hH hon hA hB l ⟨hl.mu, hl.nu, hl.lam⟩ hprop
  exact hl.tangentDim_split tangentLowerBound_holds hm hA hB
    (rowUnion_factors _ _ _ _ _ _) halloc hx hy

end UnionCorr.KTT
