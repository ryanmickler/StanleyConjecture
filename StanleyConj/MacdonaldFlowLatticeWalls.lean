import StanleyConj.MacdonaldFlowLatticeTriangle
import StanleyConj.MacdonaldPhysicalWalls

/-!
# Both wall restrictions for the projected lattice sum

Theorem 5 and (14) of `b0e09dd:notes/bdd_route_walls.md`, §4,
apply to the operator numerator. The clearing calculation lets us
apply them directly to the edge and block weights. At physical
nodes the whole window product is invertible, even when the
endpoint prefactor vanishes.
-/

noncomputable section

open Finset SymFun UnionCorr UnionCorr.Windowing

namespace MacdonaldFlow.Wall

variable {n R s p : ℕ} {side : Side} {P : YoungDiagram → SymFun QQt}
    {μ ν lam : YoungDiagram}

/-- For a regular source alphabet, each wall factors the lattice sum
with arbitrary word coefficients. The quotient is the walk sum on
the deleted board. The sink alphabet need not be regular. -/
theorem latticeSum_factorization {X Z : Fin n → QQt} (hx : Kernel.Regular X)
    {i j : Fin n} (hp : p < s) (hw : u ^ p * (Z i * X j) = target side)
    (R : ℕ) (c : YoungDiagram → QQt) :
    (latticeSum fun f : Flow n R s =>
      (∑ κ ∈ words R s, c κ * wordWeight κ f) * kernel X Z (margins f)) =
      windowProduct side s p X Z i j * residual side R s p c X Z i j := by
  rw [← numerator_factorization hp hw,numerator,latticeSum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun κ hκ => ?_
  have he := Kernel.lattice_word hx Z (mem_words.mp hκ).1 (mem_words.mp hκ).2
  unfold terminal
  rw [← he,latticeSum,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {i j : Fin (growingColumns ν lam)}

/-- On either physical wall the cleared numerator splits before
multiplication by the endpoint factor, for arbitrary diagrams. -/
theorem clearedNumerator_factorization (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam =
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j :=
  latticeSum_factorization (Kernel.regular_Xnode ν lam) hp hw _ _

/-- The physical window product can be divided out without a
nonvanishing hypothesis on the pairing or the endpoint factor. -/
theorem clearedNumerator_div_windowProduct (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam /
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j =
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j := by
  rw [clearedNumerator_factorization P hp hw,mul_div_cancel_left₀ _ (physical_window_ne hw _)]

/-- At matching nested endpoints the physical wall formula for the
integral pairing requires only a nonempty first input. -/
theorem macPair_factorization_of_nested (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) *
        (windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
          residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
            (Xnode ν lam) (Znode ν lam) i j) := by
  rw [macPair_eq_prefactor_mul_latticeSum hP hm hs hn,clearedNumerator_factorization P hp hw]

/-- On Schur support the same restriction computes the monomial
times the cone K-polynomial in any prescribed graded presentation. -/
theorem coneK_factorization (A : Cone.Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    coneMonomial μ * A.coneK =
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j :=
  Eq.trans (Eq.symm (show clearedNumerator P μ ν lam = _ from
    (A.triangle_holds hP hm h).flow_cone)) (clearedNumerator_factorization P hp hw)

end MacdonaldFlow.Wall
