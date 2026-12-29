import StanleyConj.UnionHorizontalDescent
import StanleyConj.UnionHorizontalCone

/-!
# Top cycles on a pair of Hilbert charts

Section 3 of `notes/skew_flag_lr/flag_pushforward.md` (643222a).
A cycle is given by its rational multiplicities at prime ideals of the
specified dimension. The shared-support correction vanishes on these
charts. The construction of refined products, their comparison on the
disjoint open and the localization formulas remain explicit inputs.
-/

noncomputable section
namespace UnionCorr.Horizontal
open Isospectral
open EnumerativeCombinatorics hiding lrCoeff
open Finset SymFun SchurFacts

/-- Affine primes of specified dimension. -/
abbrev DimPrime (R : Type) [CommRing R] (d : ℕ) :=
  {q : Ideal R // q.IsPrime ∧ ringKrullDim (R ⧸ q) = (d : WithBot ℕ∞)}

/-- Generic points for cycles of the expected dimension on the endpoint chart. -/
abbrev Component (α γ : YoungDiagram) :=
  DimPrime (PairChartRing α γ) (α.size + γ.size)

/-- Rational cycles of dimension |α| + |γ| before rational equivalence. -/
abbrev Cycle (α γ : YoungDiagram) := Component α γ →₀ ℚ

variable {α γ : YoungDiagram}

/-- A prime admits a geometric representative in an ordered triple chart
with added support on the axis and a collision with the old support. -/
def Shared (q : Ideal (PairChartRing α γ)) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (z : PairChartRing α γ →ₐ[ℂ] F)
    (n : ℕ) (μ ν ρ : Fin n → YoungDiagram) (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] F),
    RingHom.ker z.toRingHom = q ∧ (∑ i, (μ i).size) = α.size ∧
    (∑ i, (ρ i).size) = γ.size ∧
    (∀ i, 0 < (ν i).size → (cycleStratumChartPoints μ ν ρ p).1 i 1 = 0) ∧
    ((cycleStratumFamilyIdeals μ ν ρ p).1, (cycleStratumFamilyIdeals μ ν ρ p).2.2) =
      ((chartFamilyEquiv α (z.comp Algebra.TensorProduct.includeLeft)).val,
       (chartFamilyEquiv γ (z.comp Algebra.TensorProduct.includeRight)).val) ∧
    (∀ i, (ρ i).size = (μ i).size + (ν i).size) ∧ (∀ i, 0 < (ρ i).size) ∧
    ∃ i, 0 < (μ i).size ∧ 0 < (ν i).size

/-- A collision cannot contribute a component of the expected dimension,
even with arbitrary rational multiplicity. -/
theorem not_shared (q : Component α γ) : ¬ Shared (α := α) (γ := γ) q.val := by
  rintro ⟨F,_,_,z,n,μ,ν,ρ,p,hq,ha,hg,hy,hi,hs,hp,hc⟩
  have h := endpoint_closure_lt z μ ν ρ p hy hi hs hp hc
  simp only [hs, Finset.sum_add_distrib] at hg
  have he : 2 * (∑ i, (μ i).size) + ∑ i, (ν i).size = α.size + γ.size := by omega
  rw [hq, he] at h
  exact h.ne q.prop.2

/-- The restriction away from the projected shared-support locus is
injective on cycles of the expected dimension. -/
theorem cycle_ext {P Q : Cycle α γ}
    (h : ∀ q : Component α γ, ¬ Shared (α := α) (γ := γ) q.val → P q = Q q) : P = Q := by
  exact Finsupp.ext fun q => h q (not_shared q)

/-- Data needed from refined intersection and fixed-point localization at
one endpoint chart. The cycles are representatives chosen to agree off
shared support. No such choice is assumed by the dimension theorem. -/
structure Pushforward (α γ : YoungDiagram) (k : ℕ) where
  /-- Restriction at the fixed point of the endpoint chart. -/
  loc : Cycle α γ →ₗ[ℚ] ℚ
  /-- Projected horizontal flag products. -/
  flags : List ℤ → Cycle α γ
  /-- Projected products with the union correspondence. -/
  unionProduct : List ℤ → Cycle α γ
  /-- Comparison after disjoint splitting and choosing representatives. -/
  away : ∀ d : List ℤ, d.sum = k → ∀ q : Component α γ,
    ¬ Shared (α := α) (γ := γ) q.val → flags d q = unionProduct d q
  /-- Localization of the horizontal product. -/
  flags_loc : ∀ d : List ℤ, d.sum = k → loc (flags d) = compose d α γ
  /-- Localization after forgetting the added subscheme. -/
  union_loc : ∀ d : List ℤ, d.sum = k → loc (unionProduct d) =
    ∑ ρ : k.Partition, cone α (youngDiagramOf ρ) γ * compose d ⊥ (youngDiagramOf ρ) /
      euler (youngDiagramOf ρ)

/-- Derive the endpoint identity from the chart comparisons, using
the strict dimension bound after forgetting the middle ideal. -/
theorem endpoint_of_pushforward
    (H : ∀ (α γ : YoungDiagram) (k : ℕ), γ.size = α.size + k → Nonempty (Pushforward α γ k)) :
    Endpoint cone := by
  intro α γ k hk d hd
  obtain ⟨P⟩ := H α γ k hk
  rw [← P.flags_loc d hd, ← P.union_loc d hd, cycle_ext (P.away d hd)]

/-- The column word in equation (2), with arbitrary zero padding. -/
def columnSteps (ν : YoungDiagram) {l : ℕ} (σ : Equiv.Perm (Fin l)) : List ℤ :=
  List.ofFn fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j

/-- The signed chain formula with the precise indexing of §1, for every
determinant size at least the length of the second diagram. -/
theorem column_sum (μ ν lam : YoungDiagram) {l : ℕ} (hl : ν.length ≤ l) :
    (∑ σ : Equiv.Perm (Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * chains (columnSteps ν σ) μ lam) = lrCoeff μ ν lam := by
  have he : (schur ν : SymFun ℚ) = ∑ σ : Equiv.Perm (Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • word (columnSteps ν σ) := by
    rw [← det_jtMat ν hl, Matrix.det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [word, columnSteps, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    rfl
  rw [lrCoeff_eq_hallForm, he, mul_sum]
  simp only [mul_smul_comm, hallForm_sum_smul_left, chains_eq]

/-- Equation (2) for the actual normalized union cone from the refined
product inputs. This route uses neither the Jack theorem nor a tableau
count to evaluate the cone. -/
theorem coefficient_eq_column_sum_of_pushforward
    (H : ∀ (a c : YoungDiagram) (k : ℕ), c.size = a.size + k → Nonempty (Pushforward a c k))
    (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size) {l : ℕ} (hl : ν.length ≤ l) :
    coefficient μ ν lam = ∑ σ : Equiv.Perm (Fin l),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * chains (columnSteps ν σ) μ lam := by
  rw [column_sum μ ν lam hl, coefficient_eq_lrCoeff_of_endpoint (endpoint_of_pushforward H) μ ν lam hs]

end UnionCorr.Horizontal
