import StanleyConj.GenKTTColumnTests

/-!
# Separation tests that move the columns of all three diagrams

This module extends the separation tests of `GenKTTColumnTests` to motions that also move the output
columns. A motion gives a separation test if the total velocities of the two inputs sum to that of
the output (`tripleColumnTest`). The signs are those of (4) in §3 of
`notes/geometric_ktt/horn_separation.md`. The output enters with a minus sign, because the
symplectic form on the three charts is the sum of the two input forms minus the output form.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow
open Window.AidealAux

variable {μ ν lam : YoungDiagram}

/-- The linear form of a motion of the columns of all three diagrams, with partial sums `f`, `g` and
`h`: the form `inputForm` of the two inputs minus the form `columnForm` of the output. -/
def tripleForm (μ ν lam : YoungDiagram) (f g h : ℕ → ℂ) :
    Module.Dual ℂ (TVar μ ν lam → ℂ) where
  toFun z := inputForm μ ν lam f g z - columnForm lam h (comp3 z)
  map_add' z w := by
    change inputForm μ ν lam f g (z+w) - columnForm lam h (comp3 z + comp3 w) = _
    rw [map_add, map_add, add_sub_add_comm]
  map_smul' a z := by
    change inputForm μ ν lam f g (a • z) - columnForm lam h (a • comp3 z) = _
    rw [map_smul, map_smul, ← smul_sub]
    rfl

/-- If the common vertical translation `Move.triple P` takes `z` to the monomial triple, the value
of `tripleForm` at `z` is the displacement `P 1` times the total velocity of the inputs minus that
of the output. -/
theorem tripleForm_move (f g h : ℕ → ℂ) {z : TVar μ ν lam → ℂ}
    {P : Fin 2 → ℂ} (hP : P 0 = 0) (hz : Move.triple P z = 0) :
    tripleForm μ ν lam f g h z =
      P 1 * (columnTotal μ f + columnTotal ν g - columnTotal lam h) := by
  have h₁ : Move.move P (comp1 z) = 0 := funext fun i => congrFun hz (.inl i)
  have h₂ : Move.move P (comp2 z) = 0 := funext fun i => congrFun hz (.inr (.inl i))
  have h₃ : Move.move P (comp3 z) = 0 := funext fun i => congrFun hz (.inr (.inr i))
  rw [mul_sub, mul_add]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·)
      (columnTrace_move hP h₁ (fun j => f (j+1) - f j))
      (columnTrace_move hP h₂ (fun j => g (j+1) - g j)))
    (columnTrace_move hP h₃ (fun j => h (j+1) - h j))

/-- The separation test whose direction moves the columns of the three diagrams with partial sums
`f`, `g` and `h`. The total velocities of the two inputs must sum to that of the output. At a
terminal triple this direction is tangent to the union, by the definition of `Triple.terminal`. -/
def tripleColumnTest (μ ν lam : YoungDiagram) (f g h : ℕ → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0)
    (ht : columnTotal μ f + columnTotal ν g = columnTotal lam h) :
    SeparationTest μ ν lam where
  direction := Sum.elim (columnShift μ f) (Sum.elim (columnShift ν g) (columnShift lam h))
  form := tripleForm μ ν lam f g h
  ambient := mem_vT.mpr ⟨columnShift_mem μ f hf, columnShift_mem ν g hg,
    columnShift_mem lam h hh⟩
  pairing z hz := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_vT.mp hz
    change symp μ (columnShift μ f) (comp1 z) + symp ν (columnShift ν g) (comp2 z) -
      symp lam (columnShift lam h) (comp3 z) = _
    rw [symp_columnShift μ f hf h₁, symp_columnShift ν g hg h₂, symp_columnShift lam h hh h₃]
    rfl
  invariant z := congrArg₂ (· - ·) (inputForm_scale _ f g z) (columnForm_scale _ h (comp3 z))
  punctual _ _ _ hP hz := by rw [tripleForm_move f g h hP hz, ht, sub_self, mul_zero]

end UnionCorr.KTT
