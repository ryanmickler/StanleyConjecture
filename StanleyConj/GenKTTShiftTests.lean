import StanleyConj.SmoothHornChart

/-!
# Horn row tests with shifted output abscissas

We specialize the resolvent argument of §1, Lemmas 1–2 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026) to the output column
motions in §3 (4) of `notes/geometric_ktt/horn_separation.md`.
The detection hypothesis concerns the shifted
evaluation of the slots. The ordinates retain their original images, so the
Schur numerator is unchanged. Only the denominator uses the shifted abscissas.
-/

namespace UnionCorr.KTT

open MvPolynomial StanleySmooth.Horn

/-- Under a specialization detected by valid tuple tests, the denominator at
the chosen abscissas divides the numerator evaluated at the chosen ordinates.
The two lists of images may be arbitrary in the target algebra, provided the
same evaluation annihilates every slot polynomial vanishing on the tests. -/
private theorem divisibility_of_slot_evaluation {k : ℕ} {R K S A : Type*}
    [CommRing R] [Field K] [CommRing S] [CommRing A]
    (tests : Set (Tuple k R K)) (φ : R →+* S) (σ : S →+* A) (x y : Fin k → A)
    (ht : ∀ u : Slots k R, (∀ p ∈ tests, p.value u = 0) →
      eval₂Hom (eval₂Hom (σ.comp φ) y) x u = 0)
    (F G : Fin k → Polynomial (Polynomial R)) (hv : ValidTests tests F G)
    (B : MvPolynomial (Fin k) (Polynomial R))
    (hΔ : vandermondeProd k (Polynomial R) ∣ B)
    (hB : vandermondeProd k (Polynomial R) * B = alternant F * alternant G) :
    denominator x ∣ specialize (Polynomial.mapRingHom σ) y
      (MvPolynomial.map (Polynomial.mapRingHom φ) B) := by
  let ρ := eval₂Hom (eval₂Hom (σ.comp φ) y) x
  let Xs : Fin k → Slots k R := X
  let Ys : Fin k → Slots k R := fun j => C (X j)
  have hρ : ∀ u, (∀ p ∈ Tuple.value '' tests, p u = 0) → ρ u = 0 :=
    fun u hu => ht u fun p hp => hu _ ⟨p, hp, rfl⟩
  have hx (p : Tuple k R K) : p.value ∘ Xs = p.x := by
    funext j
    simp [Tuple.value, Xs]
  have hy (p : Tuple k R K) : p.value ∘ Ys = p.y := by
    funext j
    simp [Tuple.value, Ys]
  have hb (p : Tuple k R K) : p.value.comp (scalars k R) = p.base := by
    ext a
    simp [Tuple.value, scalars]
  have hd := denominator_dvd_of_tests ρ (Tuple.value '' tests) hρ
    (Polynomial.mapRingHom (scalars k R)) Xs Ys (by
      rintro _ ⟨p, hp, rfl⟩
      rw [hx, hy]
      exact (hv p hp).1) F G B hΔ hB (by
      rintro _ ⟨p, hp, rfl⟩ j
      simp only [Polynomial.mapRingHom_comp, hb]
      simp only [Xs, Ys, Tuple.value, eval₂Hom_X', eval₂Hom_C, atPoint_eq]
      exact (hv p hp).2 j)
  have hX : ρ ∘ Xs = x := by funext j; simp [ρ, Xs]
  have hY : ρ ∘ Ys = y := by funext j; simp [ρ, Ys]
  have hs : ρ.comp (scalars k R) = σ.comp φ := by
    ext a
    simp [ρ, scalars]
  rw [hX, hY, Polynomial.mapRingHom_comp, hs, ← Polynomial.mapRingHom_comp] at hd
  rw [specialize, eval₂Hom_map_hom]
  exact hd

/-- Shift the abscissa in output rectangle `j` by `c j` and keep its ordinate fixed.
Suppose the specialization detects vanishing on the valid tuple tests and the input
relations specialize to single ordinate powers with coefficients `f i` and `g i`.
The shifted denominator then divides the product of the two lists of coefficients
times the projected Schur numerator. No monicity or tightness is required. -/
theorem shifted_row_divisibility {k : ℕ} {R K S : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [Field K] [CommRing S]
    (tests : Set (Tuple k R K)) (φ : R →+* S) (ι : ℚ →+* S)
    (α β γ : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k)
    (b : Fin k → ℕ) (c : Fin k → S)
    (ht : let π := project S b (rows k γ)
          let σ := π.comp (scalars k S)
          ∀ u : Slots k R, (∀ p ∈ tests, p.value u = 0) →
            MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (σ.comp φ) (fun j => π (C (X j))))
              (fun j => π (X j) + σ (c j)) u = 0)
    (F G : Fin k → Polynomial (Polynomial R)) (hv : ValidTests tests F G)
    (f g : Fin k → Polynomial S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (F i) =
      Polynomial.monomial (rows k α i) (f i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (G i) =
      Polynomial.monomial (rows k β i) (g i)) :
    let π := project S b (rows k γ)
    let σ := π.comp (scalars k S)
    denominator (fun j => π (X j) + σ (c j)) ∣
      Polynomial.C (π (MvPolynomial.C (MvPolynomial.map ι (schurNumerator k α β)))) *
        Polynomial.map σ ((∏ i, f i) * ∏ i, g i) := by
  dsimp only at ht ⊢
  let π := project S b (rows k γ)
  let σ := π.comp (scalars k S)
  let x : Fin k → Slots k S ⧸ rectangles S b (rows k γ) := fun j => π (X j) + σ (c j)
  let y : Fin k → Slots k S ⧸ rectangles S b (rows k γ) := fun j => π (C (X j))
  obtain ⟨B, hΔ, hB⟩ := exists_numerator F G
  have heval := divisibility_of_slot_evaluation (A := Slots k S ⧸ rectangles S b (rows k γ))
    tests φ σ x y
  have hdvd := heval ht F G hv B hΔ hB
  have hnum := map_numerator_of_rows (Polynomial.mapRingHom φ) (Polynomial.C.comp ι)
    α β hα hβ F G f g hf hg B hB
  rw [← MvPolynomial.map_map] at hnum
  rw [← specialize_factor b (rows k γ) (MvPolynomial.map ι (schurNumerator k α β))
    ((∏ i, f i) * ∏ i, g i), ← hnum]
  exact hdvd

end UnionCorr.KTT
