import StanleyConj.MacdonaldSchubertRotation

/-!
# Determinant shift on ordered coordinates

The ordered version of the first-column shift in `bottom_positions.md`
(17 December 2026, version `585b6fbf46c8`), (6). The symmetric
normalization is needed only to show that the multiplier is nonzero.
-/

noncomputable section
open Finset MvPolynomial KnopInterp KnopTopPart MacCongruence YoungDiagram
namespace SymFun.ColumnSplit

variable {n : ℕ}

/-- Multiplication by a symmetric polynomial commutes with Knop's
adjacent operator even when the other factor is nonsymmetric. -/
theorem heckeBar_mul_sym {s : Alphabet (n+1)} (hs : s.IsSymmetric) (i : Fin n)
    (f : Alphabet (n+1)) :
    heckeBar macT i (s*f) = s * heckeBar macT i f := by
  have hd : ddiff i (s*f) = s * ddiff i f := by
    apply ddiff_eq
    rw [mul_left_comm, ddiff_spec, map_mul, sw_of_isSymmetric i hs, mul_sub]
  rw [heckeBar_apply, heckeBar_apply, hd, map_mul, sw_of_isSymmetric i hs,
    mul_sub, mul_smul_comm, mul_left_comm s (X i.succ)]

/-- Products of operators commuting with one multiplier still commute
with that multiplier. -/
theorem word_mul {s : Alphabet n} (T : ℕ → Module.End QQt (Alphabet n))
    (h : ∀ i f, T i (s*f) = s * T i f) (l : List ℕ) (f : Alphabet n) :
    (l.map T).prod (s*f) = s * (l.map T).prod f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, h]; rfl

/-- Every shuffle may be performed before or after multiplication by
a symmetric factor. -/
theorem positionWord_mul_sym {s : Alphabet n} (hs : s.IsSymmetric)
    (I : Finset (Fin n)) (m : ℕ) (f : Alphabet n) :
    positionWord I m (s*f) = s * positionWord I m f := by
  have h (i : ℕ) (u : Alphabet n) : positionHecke n i (s*u) = s * positionHecke n i u := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [positionHecke, LinearMap.smul_apply, heckeBarN, mul_smul_comm]
      split
      · rw [heckeBar_mul_sym hs]
      rfl
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [positionWord]
    split
    · rw [Module.End.mul_apply, word_mul _ h, ih]; rfl
    exact ih _

/-- The full product of the alphabet variables. -/
def detLetters (n : ℕ) : Alphabet n := ∏ i : Fin n, X i

/-- The determinant monomial is symmetric. -/
theorem detLetters_sym (n : ℕ) : (detLetters n).IsSymmetric := by
  intro σ
  simp only [detLetters, map_prod, rename_X]
  exact Equiv.prod_comp σ X

/-- Rotation divides exactly one factor of the determinant by `q`. -/
theorem delta_det (n : ℕ) : delta macQ n (detLetters (n+1)) =
    macQ⁻¹ • detLetters (n+1) := by
  rw [delta_of_isSymmetric macQ (detLetters_sym _), detLetters,
    Fin.prod_univ_castSucc, map_mul, map_prod, smul_eq_C_mul]
  simp only [shiftOp_X, mem_singleton, (Fin.castSucc_lt_last _).ne, ↓reduceIte]
  ring

/-- Multiplication by the determinant changes every inverse eigenvalue
by the factor `q⁻¹`. -/
theorem orderedInv_det (i : Fin n) (f : Alphabet n) :
    orderedInv n i (detLetters n * f) = macQ⁻¹ • (detLetters n * orderedInv n i f) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hb (k : ℕ) (g : Alphabet (n+1)) :
        heckeBarN n macT k (detLetters _ * g) = detLetters _ * heckeBarN n macT k g := by
      rw [heckeBarN]
      split
      · exact heckeBar_mul_sym (detLetters_sym _) _ _
      rfl
    have hh (k : ℕ) (g : Alphabet (n+1)) :
        heckeN n macT k (detLetters _ * g) = detLetters _ * heckeN n macT k g := by
      rw [heckeN]
      split
      · rw [hecke_eq_heckeBar_add, hecke_eq_heckeBar_add, heckeBar_mul_sym (detLetters_sym _),
          mul_add, mul_smul_comm]
      rfl
    simp only [orderedInv, xiInv, hProd, hbProd, Module.End.mul_apply,
      AlgHom.toLinearMap_apply, word_mul _ hh, map_mul, delta_det,
      smul_mul_assoc, map_smul, word_mul _ hb]

variable {P : YoungDiagram → SymFun QQt}

/-- The coordinate of a sorted label is nonzero on the corresponding
monic polynomial; padding the partition by zeros is allowed. -/
theorem orderedCoordinate_monic_ne_zero (hp : IsMacdonaldP macQ macT P)
    {ρ : YoungDiagram} (hr : ρ.length ≤ n) :
    orderedCoordinate (ydFun n ρ) (toPoly n (P ρ)) ≠ 0 := by
  intro hz
  have h := orderedCoordinate_spectrum (ydFun n ρ)
  have h0 := h.zero_of_symmetric (antitone_ydFun _ ρ)
    (zero_on_symmetric_of_monic hp (by
      intro θ ht
      by_cases he : θ = ρ
      · rwa [he]
      exact h.symmetric_zero hp hr ht he))
  have he := DFunLike.congr_fun h0 (homogeneousComponent (size (ydFun n ρ))
    (E macQ macT (ydFun n ρ)))
  simp only [orderedCoordinate_top, ↓reduceIte, LinearMap.zero_apply, one_ne_zero] at he

/-- The determinant converts a full ordered coordinate to a functional
of shortened spectrum. -/
theorem spectrum_det (lam : YoungDiagram) :
    HasSpectrum (ydFun lam.length (shortened lam))
      (orderedCoordinate (ydFun lam.length lam) ∘ₗ
        LinearMap.mulLeft QQt (detLetters lam.length)) := by
  let a := ydFun lam.length (shortened lam)
  have ha (i : Fin lam.length) : ydFun lam.length lam i = a i + 1 := by
    change lam.rowLen i = (MacdonaldFlow.remainder lam).rowLen i + 1
    rw [MacdonaldFlow.rowLen_remainder, Nat.sub_add_cancel]
    exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr i.isLt)
  have hb (i : Fin lam.length) : bar macQ macT (ydFun lam.length lam) i =
      macQ * bar macQ macT a i := by
    simp only [bar, kIdx, ha, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right, pow_succ']
    ring
  intro i f
  have h := orderedCoordinate_spectrum (ydFun lam.length lam) i (detLetters _ * f)
  rw [orderedInv_det, map_smul, smul_eq_mul, hb, mul_inv, mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero _root_.macQ_ne_zero) h

/-- A zero of the full coordinate with the determinant restored gives
an ordered zero in the shortened output alphabet. -/
theorem orderedFunctional_zero_of_det (hp : IsMacdonaldP macQ macT P)
    {lam : YoungDiagram} {f : Alphabet lam.length}
    (hz : orderedCoordinate (ydFun lam.length lam) (detLetters _ * f) = 0) :
    orderedFunctional hp lam f = 0 := by
  let L := orderedCoordinate (ydFun lam.length lam) ∘ₗ
    LinearMap.mulLeft QQt (detLetters lam.length)
  have hn : L (toPoly lam.length (P (shortened lam))) ≠ 0 := by
    change orderedCoordinate (ydFun lam.length lam)
      (detLetters lam.length * toPoly lam.length (P (shortened lam))) ≠ 0
    rw [detLetters, ← determinant_shift (μ := lam) hp rfl]
    exact orderedCoordinate_monic_ne_zero hp le_rfl
  have he := (spectrum_det lam).eq_smul
  have he' : L f = 0 := hz
  unfold L at he' hn
  rw [he, LinearMap.smul_apply, smul_eq_mul] at he' hn
  have hs : HasSpectrum (ydFun lam.length (shortened lam)) (orderedFunctional hp lam) :=
    (orderedFunctional_spec hp lam).1
  rw [hs.eq_smul, LinearMap.smul_apply, (mul_eq_zero.mp he').resolve_left
    (left_ne_zero_of_mul hn), smul_zero]

end SymFun.ColumnSplit
