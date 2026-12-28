import StanleyConj.GenKTTSeparatingField
import StanleyConj.GenKTTJetLaw
import StanleyConj.GenKTTJetDescend

/-!
# Isomorphisms of finite neighborhoods along the collision path

Section 2 of `notes/geometric_ktt/horn_separation.md`. Let `H` be a separating field for the
collision path of `z`. For any parameters `a` and `b` and any order, the exponential of `H` for time
`b - a` is an algebra isomorphism from the jets at `b` to the jets at `a`. Its inverse is the
exponential for time `a - b`, by the addition law of `GenKTTJetLaw`. The parameters can be zero, so
this compares the monomial point with the disjoint point.

These are jets of the ambient chart. `GenKTTJetTransport` adds the union ideal. The isomorphisms
take the place of the local analytic flow in the written argument.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn MvPolynomial

variable {T : Triple} {z : T.V → ℂ} {H : T.V → MvPolynomial T.V ℂ}

namespace SeparatingField

variable (h : SeparatingField T z H) (hz : XFixedTriple z)
include h hz

/-- At every parameter `a` and every order `m`, all sufficiently high iterated derivatives of `f`
vanish in the jet algebra at the point of parameter `a`. Hence the exponential of the field is
defined there. This is `SeparatingField.jet_nilpotent` at a point of the collision path, which is
horizontally fixed. -/
theorem eventual (a : ℂ) (m : ℕ) (f : MvPolynomial T.V ℂ) :
    ∃ N : ℕ, ∀ n ≥ N, (Flow.along H)^[n] f ∈ WGA.ptIdeal (T.collision z a) ^ m := by
  obtain ⟨N,hN⟩ := h.jet_nilpotent f m
  exact ⟨N, fun n hn => hN n hn _ fun i hi => by simp [Triple.collision, hz i hi]⟩

local notation "J" a:arg m:arg => (MvPolynomial T.V ℂ ⧸ WGA.ptIdeal (T.collision z a) ^ m)

/-- The exponential for time `b - a` at parameter `a` descends to an algebra homomorphism from the
jets of order `m` at parameter `b` to the jets of order `m` at parameter `a`. -/
theorem between (a b : ℂ) (m : ℕ) :
    ∃ L : J b m →ₐ[ℂ] J a m, ∀ f, L (Ideal.Quotient.mk _ f) =
      jetExp (T.collision z a) m H (h.eventual hz a m) (b-a) f := by
  have d := jetExp_descend H z h.orbit a (b-a) (h.eventual hz a m)
  rwa [add_sub_cancel] at d

/-- Let `L` be the homomorphism from the jets at `b` to the jets at `a` given by the exponential for
time `b - a`, and let `R` be the homomorphism from the jets at `a` to the jets at `b` given by the
exponential for time `a - b`. Then `L` after `R` is the identity of the jets at `a`. -/
theorem round_trip (a b : ℂ) (m : ℕ) (L : J b m →ₐ[ℂ] J a m) (R : J a m →ₐ[ℂ] J b m)
    (hL : ∀ f, L (Ideal.Quotient.mk _ f) =
      jetExp (T.collision z a) m H (h.eventual hz a m) (b-a) f)
    (hR : ∀ f, R (Ideal.Quotient.mk _ f) =
      jetExp (T.collision z b) m H (h.eventual hz b m) (a-b) f) :
    L.comp R = AlgHom.id ℂ (J a m) := by
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AlgHom.comp_apply, hR, jetExp_add _ _ _ _ _ _ _ _ L hL,
    sub_add_sub_cancel, sub_self, jetExp_zero]
  rfl

/-- **Isomorphism of finite neighborhoods.** For any parameters `a` and `b` and any order `m` there
is an algebra isomorphism from the ambient jets at parameter `b` to the ambient jets at parameter
`a`. It is given by the exponential of the field for time `b - a`, and its inverse is given by the
exponential for time `a - b`. -/
theorem jetEquiv (a b : ℂ) (m : ℕ) :
    ∃ L : J b m ≃ₐ[ℂ] J a m, (∀ f, L (Ideal.Quotient.mk _ f) =
      jetExp (T.collision z a) m H (h.eventual hz a m) (b-a) f) ∧
      ∀ f, L.symm (Ideal.Quotient.mk _ f) =
        jetExp (T.collision z b) m H (h.eventual hz b m) (a-b) f := by
  obtain ⟨L,hL⟩ := h.between hz a b m
  obtain ⟨R,hR⟩ := h.between hz b a m
  exact ⟨AlgEquiv.ofAlgHom L R (h.round_trip hz a b m L R hL hR)
    (h.round_trip hz b a m R L hR hL), hL, hR⟩

end SeparatingField
end UnionCorr.KTT
