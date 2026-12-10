import StanleyConj.Jack

/-!
# Polynomials in `α` with coefficients in `ℕ`

`SymFun.NatPoly x` says that `x ∈ ℚ(α)` is the value at `α` of a polynomial with coefficients in
`ℕ`, the conclusion of Stanley's Conjecture 8.3. The set of such `x` contains the natural numbers,
`α`, and the lower and upper hooks, and is closed under sums and products.

**Sources.** R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math.
77 (1989), Conjecture 8.3. The other statements are elementary.
-/

noncomputable section

namespace SymFun

/-- `x ∈ ℚ(α)` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
def NatPoly (x : RatFunc ℚ) : Prop := ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = x

namespace NatPoly

/-- Every natural number `n` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
theorem natCast (n : ℕ) : NatPoly (n : RatFunc ℚ) := ⟨Polynomial.C n, by simp⟩

/-- `0` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
theorem zero : NatPoly 0 := ⟨0, by simp⟩

/-- `1` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
theorem one : NatPoly 1 := ⟨1, by simp⟩

/-- `α` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
theorem alpha : NatPoly jackAlpha := ⟨Polynomial.X, by simp⟩

/-- If `x` and `y` are values at `α` of polynomials with coefficients in `ℕ`, so is `x + y`. -/
theorem add {x y : RatFunc ℚ} (hx : NatPoly x) (hy : NatPoly y) : NatPoly (x + y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f + g, by simp⟩

/-- If `x` and `y` are values at `α` of polynomials with coefficients in `ℕ`, so is `x y`. -/
theorem mul {x y : RatFunc ℚ} (hx : NatPoly x) (hy : NatPoly y) : NatPoly (x * y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f * g, by simp⟩

/-- A finite product of values at `α` of polynomials with coefficients in `ℕ` is again such a
value. -/
theorem prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) (h : ∀ i ∈ s, NatPoly (f i)) :
    NatPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert _ _ ha ih =>
    rw [Finset.prod_insert ha]
    exact mul (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- For `a, b ∈ ℕ`, `a α + b` is the value at `α` of a polynomial with coefficients in `ℕ`. -/
theorem linear (a b : ℕ) : NatPoly ((a : RatFunc ℚ) * jackAlpha + b) :=
  add (mul (natCast a) alpha) (natCast b)

/-- The Jack lower hook `l(c) + 1 + a(c) α` of `λ` at the cell `c` is the value at `α` of a
polynomial with coefficients in `ℕ`. -/
theorem jackLower (lam : YoungDiagram) (c : ℕ × ℕ) : NatPoly (SymFun.jackLower jackAlpha lam c) := by
  have h := add (add (natCast (lam.leg c)) one) (mul (natCast (lam.arm c)) alpha)
  simpa [SymFun.jackLower] using h

/-- The Jack upper hook `l(c) + (a(c) + 1) α` of `λ` at the cell `c` is the value at `α` of a
polynomial with coefficients in `ℕ`. -/
theorem jackUpper (lam : YoungDiagram) (c : ℕ × ℕ) : NatPoly (SymFun.jackUpper jackAlpha lam c) := by
  have h := add (natCast (lam.leg c)) (mul (add (natCast (lam.arm c)) one) alpha)
  simpa [SymFun.jackUpper] using h

/-- `c_λ(α)`, the product of the Jack lower hooks of `λ`, is the value at `α` of a polynomial with
coefficients in `ℕ`. -/
theorem jackC (lam : YoungDiagram) : NatPoly (SymFun.jackC jackAlpha lam) :=
  prod _ _ fun c _ => jackLower lam c

end NatPoly

end SymFun

end
