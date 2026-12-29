import StanleyConj.MacdonaldExists

/-!
# Inverting the horizontal parameter

The library's modified Macdonald functions `haimanModifiedK` have the horizontal parameter q⁻¹. This
file defines the automorphism of ℚ(q,t) that inverts q and fixes t, which recovers the original
convention. It also shows that a monic Macdonald family exists at the parameters (q, t⁻¹), which
appear in Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, §2.1, (3), p. 5, https://arxiv.org/pdf/math/0010246v2#page=5.
-/

namespace Dolega
noncomputable section
open MvPolynomial SymFun

/-- Clearing a power of q in a polynomial at (q⁻¹,t) produces a polynomial
whose reverse evaluation recovers the original one up to a unit. -/
theorem reverse_horizontal (f : MvPolynomial (Fin 2) ℚ) :
    ∃ (n : ℕ) (g : MvPolynomial (Fin 2) ℚ),
      QQt.ev ![macQ, macT] g = macQ ^ n * QQt.ev ![macQ⁻¹, macT] f ∧
      QQt.ev ![macQ⁻¹, macT] g = macQ⁻¹ ^ n * QQt.ev ![macQ, macT] f := by
  have hx (u : QQt) : QQt.ev ![u, macT] (X 0) = u := by simp [QQt.ev]
  have hy (u : QQt) : QQt.ev ![u, macT] (X 1) = macT := by simp [QQt.ev]
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp [QQt.ev]⟩
  | add f g hf hg =>
    obtain ⟨n, F, hF, hF'⟩ := hf
    obtain ⟨m, G, hG, hG'⟩ := hg
    refine ⟨n + m, F * X 0 ^ m + G * X 0 ^ n, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hx, hF, hG, pow_add, map_add]
      ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hx, hF', hG', pow_add, map_add]
      ring
  | mul_X f i hf =>
    obtain ⟨n, F, hF, hF'⟩ := hf
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · refine ⟨n + 1, F, ?_, ?_⟩
      · rw [hF, map_mul, hx, pow_succ, mul_assoc (macQ ^ n), mul_left_comm macQ,
          mul_inv_cancel₀ macQ_ne_zero, mul_one]
      · rw [hF', map_mul, hx, pow_succ, mul_assoc (macQ⁻¹ ^ n), mul_left_comm macQ⁻¹,
          inv_mul_cancel₀ macQ_ne_zero, mul_one]
    · exact ⟨n, F * X 1, by simp only [map_mul, hy, hF, hF', mul_assoc, and_self]⟩

/-- The two parameters q⁻¹ and t are algebraically independent over ℚ. -/
theorem horizontal_injective : Function.Injective (QQt.ev ![macQ⁻¹, macT]) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, g, hg, hrev⟩ := reverse_horizontal f
  have hi : Function.Injective (QQt.ev ![macQ, macT]) := by
    rw [← QQt.algebraMap_eq_ev]
    exact IsFractionRing.injective _ _
  have : g = 0 := hi (by rw [hg, hf, mul_zero, map_zero])
  rw [this, map_zero] at hrev
  exact hi ((mul_eq_zero.mp hrev.symm).resolve_left
    (pow_ne_zero n (inv_ne_zero macQ_ne_zero)) |>.trans (map_zero _).symm)

/-- The field endomorphism sending q to q⁻¹ and fixing t. -/
def invertQ : QQt →+* QQt := IsFractionRing.lift horizontal_injective

/-- Horizontal inversion acts on the horizontal character by inversion. -/
@[simp] theorem invertQ_q : invertQ macQ = macQ⁻¹ := by
  change IsFractionRing.lift horizontal_injective
    (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 0)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [QQt.ev]

/-- Horizontal inversion fixes the vertical character. -/
@[simp] theorem invertQ_t : invertQ macT = macT := by
  change IsFractionRing.lift horizontal_injective
    (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 1)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [QQt.ev]

/-- Applying the parameter substitution twice fixes every rational function. -/
theorem invertQ_comp : invertQ.comp invertQ = RingHom.id QQt := by
  let a := algebraMap (MvPolynomial (Fin 2) ℚ) QQt
  have he : (invertQ.comp invertQ).comp a = a := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun
        (RingHom.ext_rat (((invertQ.comp invertQ).comp a).comp C) (a.comp C)) r
    · intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · change invertQ (invertQ macQ) = macQ
        simp
      · change invertQ (invertQ macT) = macT
        simp
  exact IsFractionRing.ringHom_ext (A := MvPolynomial (Fin 2) ℚ)
    fun p => DFunLike.congr_fun he p

/-- The monic family needed to define the modified functions exists over
the library's parameter field. Thus the quantification over that family
in Conjecture 1.2 is nonvacuous. -/
theorem exists_mixed_macdonald : ∃ P, IsMacdonaldP macQ macT⁻¹ P := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  have he := (hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero).map
    invertQ
  simp only [map_inv₀, invertQ_q, invertQ_t, inv_inv] at he
  exact ⟨_, he⟩

end
end Dolega
