import StanleyConj.DolegaParameters
import StanleyConj.DolegaPositivity
import StanleyConj.UnionFKCharacterComparison

/-!
# The fibre at the origin and modified Macdonald functions

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, §3.9, (53)–(56) and Theorem 2, pp. 22–23,
https://arxiv.org/pdf/math/0010246v2#page=22, identifies the Frobenius characteristic of the fibre
of the isospectral Hilbert scheme over a monomial ideal with a modified Macdonald function. This
file takes the library's form of that theorem, `UnionCorr.MonomialFibreMacdonaldCharacter`, as a
hypothesis. It converts between the library's convention, which inverts q, and the original one,
multiplies over the blocks of a set partition, and extracts Schur coefficients. This is the
character computation in §3, (4), of `notes/macdonald_cumulants/schur_positivity.md`.
-/

namespace Dolega
noncomputable section
open Classical SymFun UnionCorr UnionCorr.Isospectral MvPolynomial

section ScalarExtension
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

/-- Newton's recursive complete functions commute with coefficient extension. -/
theorem map_hFun (n : ℕ) : MvPolynomial.map φ (hFun n) = hFun n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hFun, hFun, map_one]
    | succ n =>
      rw [hFun, hFun, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C,
        map_inv₀, map_natCast, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by
        rw [map_mul, p, map_X, ih _ (by omega)]
        rfl

/-- Coefficient extension commutes with the Jacobi–Trudi determinant. -/
theorem map_schur (μ : YoungDiagram) :
    MvPolynomial.map φ (schur μ) = schur μ := by
  unfold schur
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  let k := (μ.rowLen i : ℤ) - i + j
  change MvPolynomial.map φ (hInt k) = hInt k
  simp only [hInt, apply_ite (MvPolynomial.map φ), map_zero, map_hFun]

/-- A field embedding preserves Schur coefficients. This allows the characters to be compared over
ℂ. -/
theorem map_schur_coefficient (g : SymFun K) (μ : YoungDiagram) :
    φ (hallForm g (schur μ)) = hallForm (MvPolynomial.map φ g) (schur μ) := by
  unfold hallForm
  rw [← diagForm_map]
  simp only [map_natCast, map_schur]

/-- The library's rational Schur orthonormality gives the same coefficient
extraction over any field of characteristic zero. -/
theorem schur_orthonormal [CharZero K] (lam μ : YoungDiagram) :
    hallForm (schur lam : SymFun K) (schur μ) = if lam = μ then 1 else 0 := by
  have h := map_schur_coefficient (algebraMap ℚ K) (schur lam) μ
  rw [SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal, map_schur] at h
  simpa only [apply_ite (algebraMap ℚ K), map_one, map_zero] using h.symm

end ScalarExtension

/-- Inverting q commutes with Haiman's plethystic substitution, which involves only t. -/
theorem invertQ_haimanPi (g : SymFun QQt) :
    MvPolynomial.map invertQ (haimanPi g) = haimanPi (MvPolynomial.map invertQ g) := by
  let s := fun k : ℕ+ => (1 - macT⁻¹ ^ (k : ℕ))⁻¹
  change MvPolynomial.map invertQ (MacCongruence.scaleHom s g) =
    MacCongruence.scaleHom s (MvPolynomial.map invertQ g)
  ext ρ
  simp only [coeff_map, MacCongruence.coeff_scaleHom, map_mul, map_finsuppProd, map_pow,
    s, map_inv₀, map_sub, map_one, invertQ_t]

/-- Horizontal inversion takes the unshifted modified function to the
library's input convention for the union correspondence. -/
theorem invertQ_modified (P : YoungDiagram → SymFun QQt) (lam : YoungDiagram) :
    MvPolynomial.map invertQ (modified P lam) =
      haimanModifiedK (fun μ => MvPolynomial.map invertQ (P μ)) lam := by
  have hc := (macC_map invertQ macQ macT⁻¹ lam).symm
  rw [invertQ_q, map_inv₀, invertQ_t] at hc
  simp only [modified, haimanModifiedK, macJ, smul_eq_C_mul, map_mul, map_C, map_pow,
    invertQ_t, hc, invertQ_haimanPi]

variable (φ : QQt →+* ℂ)

/-- Plane coordinate characters for the unshifted variables, in horizontal,
vertical order. These are Haiman's y and x, respectively. -/
def plane : PlaneTorus :=
  ![Units.mk0 (φ macQ) ((map_ne_zero _).mpr macQ_ne_zero),
    Units.mk0 (φ macT) ((map_ne_zero _).mpr macT_ne_zero)]

/-- At the embedding precomposed with horizontal inversion, the torus of
the library's input fibre is precisely the unshifted plane torus. -/
theorem dualPlane_invertQ : (dualPlaneParameter (φ.comp invertQ))⁻¹ = plane φ := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> apply Units.ext <;>
    simp [dualPlaneParameter, plane]

/-- The hypothesis that Haiman's theorem on the fibres at monomial ideals holds, in the library's
convention, for the embedding composed with the inversion of q. This is §3.9, (56) and Theorem 2. -/
def HaimanFibre : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ⁻¹ macT⁻¹ P →
    MonomialFibreMacdonaldCharacter (φ.comp invertQ) P

variable {P : YoungDiagram → SymFun QQt}

/-- Under this hypothesis the characteristic of the fibre at the monomial ideal of a diagram is its
modified Macdonald function at (q,t). -/
theorem fibre_eq_modified (hH : HaimanFibre φ) (hP : IsMacdonaldP macQ macT⁻¹ P)
    (lam : YoungDiagram) :
    fibreFrobenius lam (plane φ) (Fin lam.size) = MvPolynomial.map φ (modified P lam) := by
  have h := hP.map invertQ
  rw [invertQ_q, map_inv₀, invertQ_t] at h
  have he := hH _ h lam
  rw [dualPlane_invertQ, ← invertQ_modified, map_map] at he
  have hc : (φ.comp invertQ).comp invertQ = φ := by
    rw [RingHom.comp_assoc, invertQ_comp, RingHom.comp_id]
  rwa [hc] at he

variable {ι : Type} [Fintype ι] (shapes : ι → YoungDiagram)

/-- The product over the blocks of π of the Frobenius characteristics of their fibres. -/
def fibreProduct (π : Setoid ι) : SymFun ℂ :=
  ∏ B : Quotient π, let lam := rowSum shapes (block π B)
                    fibreFrobenius lam (plane φ) (Fin lam.size)

/-- The polynomials f are the Schur coefficients at μ of the product of the characteristics of the
fibres, evaluated through φ. -/
def OrderedEndpointCharacter (μ : YoungDiagram) (f : Setoid ι → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ π, aeval ![φ macQ, φ macT] (f π) = hallForm (fibreProduct φ shapes π) (schur μ)

/-- The product of the characteristics of the fibres is the image under φ of the product of modified
Macdonald functions. -/
theorem fibreProduct_eq_endpoint (hH : HaimanFibre φ) (hP : IsMacdonaldP macQ macT⁻¹ P)
    (π : Setoid ι) :
    fibreProduct φ shapes π = MvPolynomial.map φ (endpoint P shapes π) := by
  unfold fibreProduct endpoint
  rw [map_prod]
  exact Finset.prod_congr rfl fun B _ => fibre_eq_modified φ hH hP _

/-- Under Haiman's theorem the condition on the Schur coefficients of the Macdonald products is
equivalent to the one on the characteristics of the fibres. -/
theorem endpointCharacter_iff_ordered (hH : HaimanFibre φ) (hP : IsMacdonaldP macQ macT⁻¹ P)
    (μ : YoungDiagram) (f : Setoid ι → MvPolynomial (Fin 2) ℤ) :
    EndpointCharacter P shapes μ f ↔ OrderedEndpointCharacter φ shapes μ f := by
  apply forall_congr'
  intro π
  have hev : φ (aeval ![macQ, macT] (f π)) = aeval ![φ macQ, φ macT] (f π) := by
    rw [map_aeval, aeval_eq_eval₂Hom]
    have hc : φ.comp (algebraMap ℤ QQt) = algebraMap ℤ ℂ := Subsingleton.elim _ _
    have hv : (fun i => φ (![macQ, macT] i)) = ![φ macQ, φ macT] := by
      funext i
      fin_cases i <;> rfl
    rw [hc, hv]
  rw [← φ.injective.eq_iff, hev, map_schur_coefficient, fibreProduct_eq_endpoint φ shapes hH hP]

end
end Dolega
