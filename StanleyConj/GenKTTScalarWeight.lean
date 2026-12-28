import StanleyConj.GenKTT

/-!
# Integral weights of simultaneous eigenvectors

Let `A c`, for `c : ℂˣ`, be operators that act on a spanning set of vectors by integral powers of
`c`. A vector that is an eigenvector of every `A c` has a single integral weight. The proof
compares one nonzero coordinate in a basis of weight vectors. `GenKTTJointWeights` uses this to
find the weights of simultaneous eigenvectors of a diagonal subgroup.
-/

namespace UnionCorr.KTT

/-- Suppose a finite-dimensional complex space is spanned by vectors on
which the family `A c` acts by integral powers of `c`. If every `A c` acts
on `x` by a scalar, a single integer exponent works for all `c`. The zero
vector admits exponent zero. -/
theorem scalar_weight {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : ℂˣ → V ≃ₗ[ℂ] V)
    (hA : Submodule.span ℂ {x : V | ∃ k : ℤ, ∀ c : ℂˣ, A c x = (↑(c ^ k) : ℂ) • x} = ⊤)
    (x : V) (hx : ∀ c : ℂˣ, ∃ z : ℂ, A c x = z • x) :
    ∃ k : ℤ, ∀ c : ℂˣ, A c x = (↑(c ^ k) : ℂ) • x := by
  classical
  by_cases hx0 : x = 0
  · exact ⟨0, fun c => by simp [hx0]⟩
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ
    {y : V | ∃ k : ℤ, ∀ c : ℂˣ, A c y = (↑(c ^ k) : ℂ) • y}
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hA])
  let := FiniteDimensional.fintypeBasisIndex b
  have hb (j : s) : ∃ k : ℤ, ∀ c : ℂˣ, A c (b j) = (↑(c ^ k) : ℂ) • b j := by
    rw [show b j = j.val from Module.Basis.mk_apply _ _ _]
    exact hs j.property
  choose k hk using hb
  have hn : b.repr x ≠ 0 := (map_ne_zero_iff _ b.repr.injective).mpr hx0
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  refine ⟨k i, fun c => ?_⟩
  obtain ⟨z, hz⟩ := hx c
  have h := congrArg (A c) (b.sum_repr x)
  rw [map_sum, hz] at h
  simp_rw [map_smul, hk, smul_smul] at h
  have hcoord := congrArg (fun y => (b.repr y : s → ℂ) i) h
  simp only [b.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoord
  rw [mul_comm] at hcoord
  rw [hz, mul_right_cancel₀ hi hcoord.symm]

end UnionCorr.KTT
