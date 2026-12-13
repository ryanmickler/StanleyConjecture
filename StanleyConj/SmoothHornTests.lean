import StanleyConj.SmoothHornRectangles

/-!
# Horn constraints from tests on ordered point configurations

This combines the two polynomial calculations of §1 in
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). The geometric hypothesis is
a statement about vanishing of ordinary polynomials evaluated on ordered
tuples of points. It refers to neither determinants nor the spectral parameter.
-/

noncomputable section

open MvPolynomial

namespace UnionCorr.StanleySmooth.Horn

variable {k : ℕ} {R S K : Type*} [CommRing R] [CommRing S] [Field K]

/-- A tuple of plane points over a specialization of the coefficient ring.
The same point may occur in more than one slot. -/
structure Tuple (k : ℕ) (R K : Type*) [CommRing R] [Field K] where
  /-- Specialization of the chart coordinates. -/
  base : R →+* K
  /-- Abscissas of the selected points. -/
  x : Fin k → K
  /-- Ordinates of the selected points. -/
  y : Fin k → K

/-- Evaluate the chart coefficients and the two lists of slot variables. -/
def Tuple.value (p : Tuple k R K) : Slots k R →+* K :=
  eval₂Hom (eval₂Hom p.base p.y) p.x

/-- Value of a bivariate input relation at a selected point, with the
abscissa in the inner polynomial ring and the ordinate in the outer one. -/
def atPoint (φ : R →+* K) (x y : K) (f : Polynomial (Polynomial R)) : K :=
  f.eval₂ (Polynomial.eval₂RingHom φ x) y

/-- The order of evaluating the spectral parameter and the ordinate
does not affect a scalar point test. -/
theorem atPoint_eq (φ : R →+* K) (x y : K) (f : Polynomial (Polynomial R)) :
    Polynomial.eval x (f.eval₂ (Polynomial.mapRingHom φ) (Polynomial.C y)) =
      atPoint φ x y f := by
  change Polynomial.evalRingHom x _ = _
  rw [Polynomial.hom_eval₂]
  have he : (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom φ) =
      Polynomial.eval₂RingHom φ x := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [Polynomial.coe_mapRingHom]
    · simp [Polynomial.coe_mapRingHom]
  rw [he]
  simp [atPoint]

/-- A test family is valid for two lists of input equations if distinct
ordinates imply distinct abscissas and each slot satisfies one entire list. -/
def ValidTests (tests : Set (Tuple k R K))
    (f g : Fin k → Polynomial (Polynomial R)) : Prop :=
  ∀ p ∈ tests, (Function.Injective p.y → Function.Injective p.x) ∧
    ∀ j, (∀ i, atPoint p.base (p.x j) (p.y j) (f i) = 0) ∨
         (∀ i, atPoint p.base (p.x j) (p.y j) (g i) = 0)

/-- Vanishing on every tuple of the test family implies vanishing in the
selected output rectangles after the indicated chart specialization. -/
def Detects (tests : Set (Tuple k R K)) (φ : R →+* S) (b r : Fin k → ℕ) : Prop :=
  ∀ u : Slots k R, (∀ p ∈ tests, p.value u = 0) →
    mapSlots k φ u ∈ rectangles S b r

/-- Specializing slot coefficients and then projecting the output rectangles
preserves divisibility of the resolvent, provided the tuple tests detect
the projected coordinates. -/
theorem rectangular_divisibility (tests : Set (Tuple k R K)) (φ : R →+* S)
    (b r : Fin k → ℕ) (ht : Detects tests φ b r)
    (f g : Fin k → Polynomial (Polynomial R)) (hv : ValidTests tests f g)
    (B : MvPolynomial (Fin k) (Polynomial R))
    (hΔ : vandermondeProd k (Polynomial R) ∣ B)
    (hB : vandermondeProd k (Polynomial R) * B = alternant f * alternant g) :
    denominator (fun j => project S b r (X j)) ∣
      inRectangles S b r (MvPolynomial.map (Polynomial.mapRingHom φ) B) := by
  let β := (project S b r).comp (mapSlots k φ)
  let x : Fin k → Slots k R := X
  let y : Fin k → Slots k R := fun j => C (X j)
  have hβ : ∀ u, (∀ p ∈ Tuple.value '' tests, p u = 0) → β u = 0 := by
    intro u hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ht u fun p hp => hu _ ⟨p, hp, rfl⟩)
  have hx (p : Tuple k R K) : p.value ∘ x = p.x := by
    funext j
    simp [Tuple.value, x]
  have hy (p : Tuple k R K) : p.value ∘ y = p.y := by
    funext j
    simp [Tuple.value, y]
  have hb (p : Tuple k R K) : p.value.comp (scalars k R) = p.base := by
    ext a
    simp [Tuple.value, scalars]
  have hd := denominator_dvd_of_tests (A := Slots k S ⧸ rectangles S b r) β (Tuple.value '' tests) hβ
    (Polynomial.mapRingHom (scalars k R)) x y (by
      rintro _ ⟨p, hp, rfl⟩
      rw [hx, hy]
      exact (hv p hp).1) f g B hΔ hB (by
      rintro _ ⟨p, hp, rfl⟩ j
      simp only [Polynomial.mapRingHom_comp, hb]
      simp only [x, y, Tuple.value,
        eval₂Hom_X', eval₂Hom_C, atPoint_eq]
      exact (hv p hp).2 j)
  have hX : β ∘ x = fun j => project S b r (X j) := by
    funext j
    simp [β, x, mapSlots]
  have hY : β ∘ y = fun j => project S b r (C (X j)) := by
    funext j
    simp [β, y, mapSlots]
  have hs : β.comp (scalars k R) = ((project S b r).comp (scalars k S)).comp φ := by
    dsimp only [β]
    rw [RingHom.comp_assoc, mapSlots_scalars, RingHom.comp_assoc]
  rw [hX, hY, Polynomial.mapRingHom_comp, hs, ← Polynomial.mapRingHom_comp] at hd
  rw [inRectangles, specialize, eval₂Hom_map_hom]
  exact hd

/-- An input relation specializes to the translate by `v` of the boundary
monomial of row `i`, whose width is `m`. This includes padded rows. -/
def IsTranslatedRow (φ : R →+* S) (v : S) (i m : ℕ)
    (f : Polynomial (Polynomial R)) : Prop :=
  Polynomial.map (Polynomial.mapRingHom φ) f =
    Polynomial.monomial i ((Polynomial.X - Polynomial.C v) ^ m)

/-- A nonzero index coefficient gives a Horn inequality at a specialization
detected by ordered points. The two inputs have the indicated translated
row relations and the output rectangles end at the selected last boxes.
At equality the relative translation weights must agree. Taking both
speeds zero gives the inequality at a monomial triple. -/
theorem constraints_of_tests [IsDomain R] [CharZero R] [Nontrivial S]
    (tests : Set (Tuple k R K)) (φ : R →+* S) (ι : ℚ →+* S)
    (α β γ : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k) (hγ : γ.length ≤ k)
    (hlr : lrCoeff α β γ ≠ 0) (b m n : Fin k → ℕ)
    (ht : Detects tests φ b (rows k γ)) (f g : Fin k → Polynomial (Polynomial R))
    (hv : ValidTests tests f g) (a c : ℕ) (ε : S)
    (hε : Function.Injective (fun t : ℕ => t • ε))
    (hf : ∀ i, IsTranslatedRow φ (c • ε) (rows k α i) (m i) (f i))
    (hg : ∀ i, IsTranslatedRow φ (-(a • ε)) (rows k β i) (n i) (g i)) :
    (∑ i, (b i + 1)) ≤ (∑ i, m i) + (∑ i, n i) ∧
      ((∑ i, (b i + 1)) = (∑ i, m i) + (∑ i, n i) →
        c * (∑ i, m i) = a * (∑ i, n i)) := by
  obtain ⟨B, hΔ, hB⟩ := exists_numerator f g
  have hd := rectangular_divisibility tests φ b (rows k γ) ht f g hv B hΔ hB
  rw [translated_numerator φ ι α β hα hβ f g m n (c • ε) (-(a • ε)) hf hg B hB] at hd
  apply rectangle_constraint ι b α β γ hγ hlr a c _ _ ε hε
  dsimp only
  exact hd

end UnionCorr.StanleySmooth.Horn
