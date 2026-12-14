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

/-- Fix R intermediate positions and s clearing levels. At a pivot (i,j)
of level p < s, suppose u^p Zᵢ Xⱼ equals 1 on the upper wall or β
on the lower wall. For any word coefficients the projected lattice
sum is the product of `windowProduct` and `residual`. The first factor
uses the pivot row and column and counts their intersection once.
The second is the sum over the walks left after extracting that product.

Regularity of X ensures that `Kernel.lattice_word` applies to every
word in the sum. Z is arbitrary. After interchanging the sums over
flows and words, apply `numerator_factorization` to the operator sum. -/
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

/-- At either physical wall of level p < μ′₂, factor 𝒩ₛ(T) into the
common window product and the residual walk sum with the original
first-column coefficients. The physical source alphabet is regular
for any diagrams. This equality requires neither the Macdonald
axioms on P nor any size or support condition on the triple. -/
theorem clearedNumerator_factorization (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam =
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j *
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j :=
  latticeSum_factorization (Kernel.regular_Xnode ν lam) hp hw _ _

/-- At a physical pivot of level p < μ′₂, dividing the cleared numerator
by the forced window product gives exactly the residual walk sum.
Only that product is cancelled, using `physical_window_ne`. The
division remains valid when the endpoint factor Eₛ or the integral
Macdonald pairing vanishes. -/
theorem clearedNumerator_div_windowProduct (P : YoungDiagram → SymFun QQt)
    (hp : p < μ.colLen 1)
    (hw : u ^ p * (Znode ν lam i * Xnode ν lam j) = target side) :
    clearedNumerator P μ ν lam /
      windowProduct side (μ.colLen 1) p (Xnode ν lam) (Znode ν lam) i j =
        residual side (μ.size - μ.length) (μ.colLen 1) p (inputCoeff P μ)
          (Xnode ν lam) (Znode ν lam) i j := by
  rw [clearedNumerator_factorization P hp hw,mul_div_cancel_left₀ _ (physical_window_ne hw _)]

/-- For a Macdonald family with μ nonempty, ν ⊆ λ and |λ| = |μ| + |ν|,
the integral pairing on either physical wall is Eₛ times the window
product times the residual walk sum. Restore the endpoint factor
only after factoring 𝒩ₛ(T). The proof applies to zero LR coefficient
and uses no division by Eₛ. -/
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

/-- At a physical wall on Schur support, with μ nonempty, the window
product times the residual walk sum equals m_μ times the K-polynomial
of the same cone in any prescribed presentation A. Substitute the
`flow_cone` field of `Cone.Presentation.triangle_holds` into the
numerator factorization. When both inputs are nonempty,
`MacdonaldFlow.Cone.nonempty_presentation` supplies such an A. -/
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
