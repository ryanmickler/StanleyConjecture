import StanleyConj.HookRibbonLineTangentSquare
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Passing from the total family to a triangular tangent

Suppose the restriction of each circular relation to one line lifts
to a relation of the family modulo the square of its parameter. At a
matching over zero, every tangent vector to the family then satisfies
the triangular tangent equations on that line. Since the derivative
of a parameter square vanishes at zero, the parameter component of
the tangent vector can be arbitrary.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo Finset MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool}

variable {U : Finset (LSite (a+b+1))}

open scoped Classical

/-- A first-order tangent test in the coordinates of the total family. -/
def FamilyTangent (I : Ideal (MvPolynomial (Option (NCoord p)) ℂ))
    (w v : Option (NCoord p) → ℂ) : Prop :=
  ∀ f ∈ I, aeval w (mkDerivation ℂ (fun i => C (v i)) f) = 0

/-- A parameter square times any coefficient has zero derivative at
parameter zero. Consequently a relation of the family may be replaced
by any polynomial congruent modulo this square. -/
theorem FamilyTangent.of_mod_square {I : Ideal (MvPolynomial (Option (NCoord p)) ℂ)}
    {w v : Option (NCoord p) → ℂ} (hv : FamilyTangent I w v) (hw : w none = 0)
    {f g : MvPolynomial (Option (NCoord p)) ℂ} (h : f + X none ^ 2 * g ∈ I) :
    aeval w (mkDerivation ℂ (fun i => C (v i)) f) = 0 := by
  have he := hv _ h
  simpa only [pow_two, map_add, Derivation.leibniz, smul_eq_mul, map_mul,
    aeval_X, hw, zero_mul, add_zero, mul_zero] using he

/-- **Triangular equations from the total family.** The map `π`
retains variables on the chosen line and kills all other variables.
For each equation in the reduced circular ideal its image must lift
modulo the parameter square to an equation of the family. The
nonzero weight of the matching may have either sign. -/
theorem FamilyTangent.triangular
    {I : Ideal (MvPolynomial (Option (NCoord (a+b+1))) ℂ)}
    {w v : Option (NCoord (a+b+1)) → ℂ}
    (hv : FamilyTangent I w v) (hw : w none = 0) (h : FullLine a b pos U)
    {ε : ℂ} (hε : ε ≠ 0)
    (he : ∀ s t, lineVariation pos (fun i => w (some i)) s t =
      if (s,t) ∈ label U then ε else 0)
    (π : MvPolynomial (NCoord (a+b+1)) ℂ →ₐ[ℂ] MvPolynomial (Option (NCoord (a+b+1))) ℂ)
    (hπ : ∀ i, π (X i) = if sitePos (coordSite i) = pos then X (some i) else 0)
    (hl : ∀ f ∈ Zideal a b, ∃ g, π f + X none ^ 2 * g ∈ I) :
    Matching.TangentEquations (label U) (lineVariation pos (fun i => v (some i))) := by
  let δ := mkDerivation ℂ (fun i => (C (v i) : MvPolynomial (Option (NCoord (a+b+1))) ℂ))
  let φ := (aeval w).comp π
  let D : MvPolynomial (NCoord (a+b+1)) ℂ →+ ℂ :=
    { toFun := fun f => aeval w (δ (π f))
      map_zero' := by simp
      map_add' := by intros; simp }
  have hd : ∀ f g, D (f*g) = φ f * D g + φ g * D f := by
    intro f g
    change aeval w (δ (π (f*g))) = aeval w (π f) * aeval w (δ (π g)) +
      aeval w (π g) * aeval w (δ (π f))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  let A : LineTangent a b pos U (fun i => v (some i)) :=
    { weight := ε
      nonzero := hε
      point := φ.toRingHom
      tangent := D
      leibniz := hd
      entry := by
        intro c i j
        change aeval w (π (X (lineEntry pos c i j))) = _
        rw [← he, lineVariation_apply, hπ]
        simp only [apply_ite (aeval w), aeval_X, map_zero, lineEntry_on_iff]
      change := by
        intro c i j
        change aeval w (δ (π (X (lineEntry pos c i j)))) = _
        rw [lineVariation_apply, hπ]
        simp only [lineEntry_on_iff]
        split <;> simp [δ]
      relations := by
        intro f hf
        obtain ⟨g,hg⟩ := hl f hf
        exact hv.of_mod_square hw hg }
  exact A.equations h

end SymFun.HookRibbon.Circular.Tours
