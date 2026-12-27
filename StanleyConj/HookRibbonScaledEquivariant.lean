import StanleyConj.HookRibbonScaledLowest

/-!
# The common Laurent unit and the equivariant coefficient

In (10)–(11) of `notes/hook_family/scaled_dilation.md` at `da87d9f`,
one can compute a ratio exponent by changing just that span or gap
on the staircase. We use this prescription to define the unit directly
from the exterior normals. It requires no choice of interval partition.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Finset

variable {a b : ℕ}

/-- Exterior exponent in the first physical coordinate. -/
def Diagram.first (T : Diagram a b) : ℤ :=
  outside T.normals T.C T.B (.q : Dir (a+b+1))

/-- Change of exterior exponent, with the opposite sign, on increasing
one horizontal length by one from the staircase. -/
def ratioExponent (a b : ℕ) (v : HookVar (a+b+1)) : ℤ :=
  (base a b).first - (realize a b (Pi.single v 1) 0).first

/-- The common powers in the matrix section. The ratios are measured
relative to the physical graph. -/
def Diagram.common (T : Diagram a b) : Dir (a+b+1) → ℤ
  | .q | .s => 0
  | .u => ↑(T.lam.size + (a+1)*b)
  | .ratio v => ratioExponent a b v

namespace Partition

variable (P : Partition a b) (T : Diagram a b)

/-- A minimizing interval contributes at the origin for both diagrams,
so the one-step exterior calculation recovers its slope exactly. -/
theorem least_slope {k : Fin P.n} (hk : P.Least k) (v : HookVar (a+b+1)) :
    P.slope k v = ratioExponent a b v := by
  have hz (S : Diagram a b) :
      S.first + (P.unit k .q + ∑ i, (S.x i : ℤ) * P.slope k i) = 0 := by
    change P.power S k .q = 0
    exact congrFun ((P.mem_origin S k).mp (P.least_origin S hk)) 0
  have h₀ := hz (base a b)
  have h₁ := hz (realize a b (Pi.single v 1) 0)
  have hx : (base a b).x = 0 := rfl
  have hy : (realize a b (Pi.single v 1) 0).x = Pi.single v 1 := rfl
  simp only [hx, Pi.zero_apply, Nat.cast_zero, zero_mul, sum_const_zero, add_zero] at h₀
  simp [hy, Pi.single_apply] at h₁
  unfold ratioExponent
  omega

/-- Each simultaneous minimum equals the same diagram-defined exponent
vector, independently of the partition into Boolean intervals. -/
theorem minimum_eq_common {k : Fin P.n} (hk : P.Least k) :
    P.minimum T k = T.common := by
  funext j
  cases j with
  | q | s => rfl
  | u => exact P.minimum_dilation T hk
  | ratio v => exact P.least_slope hk v

end Partition

/-- Equation (11) implies stronger positivity of order `2N` with independent
span and gap ratios. The normalized polynomial at `q=s=0` is exactly
the Littlewood–Richardson coefficient in the remaining variables. -/
theorem Diagram.equivariant_strong (T : Diagram a b) :
    Strong (equivariant (a+b+1)) T.lam.size ((a+b).choose b)
      (T.sectionCoefficient (equivariant _) / laurent T.common) := by
  obtain ⟨P⟩ := Partition.exists_partition a b
  obtain ⟨k,hk⟩ := P.least_exists
  rw [← P.minimum_eq_common T hk]
  exact P.strong T (equivariant _) hk

end SymFun.HookRibbon.Scaled
