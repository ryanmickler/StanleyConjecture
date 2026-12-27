import StanleyConj.HookRibbonSection

/-!
# Testing regularity of the second pivot on the closed fibre

In a Noetherian ring an element `v` is regular modulo an ideal `I` if every
class killed by some power of `v` maps to zero modulo `v`. Indeed the
ascending chain of colon ideals gives a uniform bound on the exponent
killing the torsion. Divisibility by `v` lowers this bound by one.

For the hook germ of `HookRibbonSection`, this reduces regularity of `V`
on `U = 0` to testing torsion on the scheme fibre `U = V = 0`. In this
argument the fibre ideal is used without passing to its radical.
-/

namespace SymFun.HookRibbon

open Geo MvPolynomial

/-- The power torsion in the quotient of a Noetherian ring is killed by one
fixed power, independently of the element. -/
theorem uniform_torsion_exponent {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (v : R) :
    ∃ n : ℕ, ∀ (f : R) (m : ℕ), v ^ m * f ∈ I → v ^ n * f ∈ I := by
  let C : ℕ → Ideal R := fun n => Submodule.colon I {v ^ n}
  have mem (f : R) (n : ℕ) : f ∈ C n ↔ v ^ n * f ∈ I := by
    rw [show C n = Submodule.colon I {v ^ n} from rfl, Submodule.mem_colon_singleton,
      smul_eq_mul, mul_comm]
  have hC : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n f hf
    rw [mem, pow_succ', mul_assoc]
    exact I.mul_mem_left _ ((mem f n).mp hf)
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨C, hC⟩
  refine ⟨n, fun f m h => (mem f n).mp ?_⟩
  have e : C n = C (max n m) := hn _ (le_max_left _ _)
  rw [e]
  exact hC (le_max_right n m) ((mem f m).mpr h)

/-- If every class killed by a power of `v` is divisible by `v` modulo `I`,
then multiplication by `v` on the quotient is injective. -/
theorem regular_of_torsion_in_fibre {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (v : R)
    (h : ∀ (f : R) (m : ℕ), v ^ m * f ∈ I → f ∈ I ⊔ Ideal.span {v}) :
    ∀ f, v * f ∈ I → f ∈ I := by
  obtain ⟨n, hn⟩ := uniform_torsion_exponent I v
  induction n with
  | zero =>
    intro f hf
    simpa using hn f 1 (by simpa using hf)
  | succ n ih =>
    apply ih
    intro f m hf
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (h f m hf)
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [← he, mul_add] at hf ⊢
    have hv := I.sub_mem hf (I.mul_mem_left (v ^ m) hy)
    rw [add_sub_cancel_left, ← mul_assoc, ← pow_succ] at hv
    rw [← mul_assoc, ← pow_succ]
    exact I.add_mem (I.mul_mem_left _ hy) (hn g (m+1) hv)

/-- For the first pivot section it suffices to show that classes annihilated
by powers of the second pivot vanish on the scheme fibre. -/
theorem vRegular_of_torsion_in_fibre {a b : ℕ}
    (h : ∀ (f : MvPolynomial (Coord (a+b+1)) ℂ) (m : ℕ),
      X Coord.Bp ^ m * f ∈ sectionU a b → f ∈ sectionU a b ⊔ Ideal.span {X Coord.Bp}) :
    VRegular a b :=
  regular_of_torsion_in_fibre (sectionU a b) (X Coord.Bp) h

end SymFun.HookRibbon
