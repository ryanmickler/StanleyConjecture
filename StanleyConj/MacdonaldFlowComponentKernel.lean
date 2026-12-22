import StanleyConj.MacdonaldFlowGapCharacters
import StanleyConj.MacdonaldFlowAmbient

/-!
# A component character for each lattice point

Equations (1)–(2) of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). A column label gives the exponents of its component
in the successive gap ratios. The kernel uses opposite labels on the two
ends of a column. The flow weight and the lattice points are unchanged.
-/

noncomputable section

open Finset SymFun UnionCorr

namespace MacdonaldFlow.Component

variable {ι : Type} {n : ℕ} {μ ν lam : YoungDiagram}

/-- A component numbered b from the left is translated by the first b
gaps. Both indices start at zero. -/
def gapPrefix {d : ℕ} (b : Fin (d+1)) (i : Fin d) : ℤ := if i.val < b.val then 1 else 0

/-- The shift of a component is the sum of the gap widths to its left. -/
theorem shift_gapPrefix {d : ℕ} (b : Fin (d+1)) (g : Fin d → ℕ) :
    shift g (gapPrefix b) = ∑ i : Fin d with i.val < b.val, (g i : ℤ) := by
  simp [shift, gapPrefix, ite_mul, sum_filter]

/-- The kernel for a margin pair. The exponents are nonnegative for
integral flows, as in `MacdonaldFlow.marginMonomial`. -/
def kernel (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) (m : Margins n) : Laurent ι :=
  (∏ i, AddMonoidAlgebra.single (a i) (Z i) ^ (m.1 i).toNat) *
    ∏ j, AddMonoidAlgebra.single (-a j) (X j) ^ (m.2 j).toNat

/-- The signed sum over forward lattice points, with x counted once
regardless of how many return tables it admits. -/
def numerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) : Laurent ι :=
  latticeSum fun x : TripleForward μ ν lam → ℤ =>
    algebraMap QQt (Laurent ι) (signedWeight P μ x) *
      kernel (Xnode ν lam) (Znode ν lam) a (margins x)

/-- Group the signed sum by the existing margin fibres before specialization. -/
theorem numerator_by_margins (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) :
    numerator P μ ν lam a =
      ∑ m ∈ (flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)).image margins,
        algebraMap QQt (Laurent ι) (fibreWeight
          (signedWeight (R := μ.size - μ.length) (s := μ.colLen 1) P μ) m) *
          kernel (Xnode ν lam) (Znode ν lam) a m := by
  unfold numerator latticeSum
  rw [← sum_fiberwise_of_maps_to (g := margins) (t := (flows _ _ _).image margins)
    (fun x hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun m _ => ?_
  rw [fibreWeight, map_sum, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable [Fintype ι]

/-- Evaluation twists the sink by its component and the source by the inverse. -/
theorem atGap_kernel (g : ι → ℕ) (X Z : Fin n → QQt) (a : Fin n → ι → ℤ) (m : Margins n) :
    atGap g (kernel X Z a m) =
      marginMonomial (fun j => X j / macQ ^ shift g (a j))
        (fun i => Z i * macQ ^ shift g (a i)) m := by
  simp only [kernel, marginMonomial, map_mul, map_prod, map_pow, atGap_single, map_neg,
    zpow_neg, div_eq_mul_inv]

/-- Column data of a diagram obtained by gap insertion. A horizontal
translation preserves both endpoint heights in each growing column. -/
structure Inserted (ν lam ν' lam' : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) (g : ι → ℕ) : Prop where
  count : growingColumns ν lam = growingColumns ν' lam'
  position : ∀ i, (column ν' lam' (Fin.cast count i) : ℤ) =
    (column ν lam i : ℤ) + shift g (a i)
  lower : ∀ i, ν'.colLen (column ν' lam' (Fin.cast count i)) = ν.colLen (column ν lam i)
  upper : ∀ i, lam'.colLen (column ν' lam' (Fin.cast count i)) = lam.colLen (column ν lam i)

/-- Reindexing the growing columns preserves the size of the skew diagram. -/
theorem Inserted.size {ν' lam' : YoungDiagram}
    {a : Fin (growingColumns ν lam) → ι → ℤ} {g : ι → ℕ}
    (h : Inserted ν lam ν' lam' a g) (hs : SchurSupported μ ν lam) (hle : ν' ≤ lam') :
    μ.size + ν'.size = lam'.size := by
  have he : lam.size - ν.size = lam'.size - ν'.size := by
    rw [← Cone.Character.sum_height hs.diagrams_le.2, ← Cone.Character.sum_height hle]
    exact Fintype.sum_equiv (finCongr h.count) _ _ fun i => by
      change height ν lam i = height ν' lam' (Fin.cast h.count i)
      rw [height, height, h.lower, h.upper]
  have hcard : ν'.size ≤ lam'.size := card_le_card (show ν'.cells ⊆ lam'.cells from hle)
  have := hs.size
  omega

/-- An excess overlap in the new pair would be witnessed by two growing
columns in the old pair. Even if they are no longer adjacent, monotonicity
of column heights gives an adjacent witness in the old pair. -/
theorem Inserted.not_excessOverlap {ν' lam' : YoungDiagram} {s : ℕ}
    {a : Fin (growingColumns ν lam) → ι → ℤ} {g : ι → ℕ}
    (h : Inserted ν lam ν' lam' a g) (ho : ¬ ExcessOverlap ν lam s) :
    ¬ ExcessOverlap ν' lam' s := by
  rintro ⟨b,hb⟩
  have hv := ν'.colLen_anti b (b+1) (by omega)
  have hl := lam'.colLen_anti b (b+1) (by omega)
  obtain ⟨i,hi⟩ := exists_column (show ν'.colLen b < lam'.colLen b by omega)
  obtain ⟨j,hj⟩ := exists_column (show ν'.colLen (b+1) < lam'.colLen (b+1) by omega)
  obtain ⟨i,rfl⟩ := (finCongr h.count).surjective i
  obtain ⟨j,rfl⟩ := (finCongr h.count).surjective j
  change column ν' lam' (Fin.cast h.count i) = b at hi
  change column ν' lam' (Fin.cast h.count j) = b+1 at hj
  have hij : i < j := by
    have hij' : Fin.cast h.count i < Fin.cast h.count j :=
      (column ν' lam').lt_iff_lt.mp (by rw [hi,hj]; omega)
    exact hij'
  have hle := lam.colLen_anti _ _ (show column ν lam i + 1 ≤ column ν lam j from
    (column ν lam).strictMono hij)
  apply ho
  refine ⟨column ν lam i, lt_of_lt_of_le ?_ hle⟩
  rw [← h.lower, ← h.upper, hi, hj]
  exact hb

/-- A physical signed sum at arbitrary node values. -/
def nodeSum (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) (X Z : Fin n → QQt) : QQt :=
  latticeSum fun x : Flow n (μ.size - μ.length) (μ.colLen 1) =>
    signedWeight P μ x * marginMonomial X Z (margins x)

/-- Changing the proof of the number of growing columns does not change the sum. -/
theorem nodeSum_cast {n' : ℕ} (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram)
    {X Z : Fin n → QQt} {X' Z' : Fin n' → QQt} (h : n = n')
    (hx : ∀ j, X j = X' (Fin.cast h j)) (hz : ∀ i, Z i = Z' (Fin.cast h i)) :
    nodeSum P μ X Z = nodeSum P μ X' Z' := by
  subst n'
  rw [show X = X' from funext hx, show Z = Z' from funext hz]

/-- The specialization of the entire Laurent sum at an inserted diagram
is its physical numerator, with no endpoint or geometric assumption. -/
theorem Inserted.atGap_numerator {ν' lam' : YoungDiagram}
    {a : Fin (growingColumns ν lam) → ι → ℤ} {g : ι → ℕ}
    (h : Inserted ν lam ν' lam' a g) (P : YoungDiagram → SymFun QQt) (μ : YoungDiagram) :
    atGap g (numerator P μ ν lam a) = clearedNumerator P μ ν' lam' := by
  have hs : atGap g (numerator P μ ν lam a) =
      nodeSum P μ (fun j => Xnode ν lam j / macQ ^ shift g (a j))
        (fun i => Znode ν lam i * macQ ^ shift g (a i)) := by
    simp [numerator, nodeSum, latticeSum, map_sum, atGap_kernel]
  rw [hs]
  change _ = nodeSum P μ (Xnode ν' lam') (Znode ν' lam')
  apply nodeSum_cast P μ h.count
  · intro j
    rw [Xnode, Xnode, h.upper, div_div, ← zpow_natCast macQ, ← zpow_natCast macQ,
      h.position, zpow_add₀ macQ_ne_zero]
  · intro i
    rw [Znode, Znode, h.lower, div_mul_eq_mul_div, pow_succ macQ, pow_succ macQ,
      ← zpow_natCast macQ, ← zpow_natCast macQ, h.position, zpow_add₀ macQ_ne_zero]
    ring

/-- Setting all gap ratios to one gives the original physical sum. -/
theorem atGap_zero_numerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) :
    atGap 0 (numerator P μ ν lam a) = clearedNumerator P μ ν lam :=
  Inserted.atGap_numerator ⟨rfl, by simp [shift], by simp, by simp⟩ P μ

end MacdonaldFlow.Component
