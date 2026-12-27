import StanleyConj.HookRibbonInitialLineReflection

/-!
# Removing rank drops before the diagonal degeneration

Codex, `bdd_circular_facets.md` §4 before (4), at 52e4bc7 (unpublished).
A coordinate plane in a weight limit remains there after removing the
zeros of any polynomial whose minimum piece is nonzero somewhere on the
plane. This follows by multiplication and cancellation in a polynomial
ring.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {E : Type} {w : E → ℕ} {n m : ℕ} {f g : MvPolynomial E ℂ}

/-- Lower weight bounds add under multiplication. -/
theorem weight_product_bound (hf : ∀ d ∈ f.support, n ≤ Finsupp.weight w d)
    (hg : ∀ d ∈ g.support, m ≤ Finsupp.weight w d) :
    ∀ d ∈ (f*g).support, n+m ≤ Finsupp.weight w d := by
  classical
  intro d hd
  rw [mem_support_iff,coeff_mul] at hd
  obtain ⟨⟨u,v⟩,hu,hv⟩ := exists_ne_zero_of_sum_ne_zero hd
  have he : u + v = d := mem_antidiagonal.mp hu
  rw [← he,map_add]
  exact add_le_add (hf _ (mem_support_iff.mpr (left_ne_zero_of_mul hv)))
    (hg _ (mem_support_iff.mpr (right_ne_zero_of_mul hv)))

/-- At the sum of the lower bounds the product is the product
of the two minimum pieces. -/
theorem weightPiece_mul (hf : ∀ d ∈ f.support, n ≤ Finsupp.weight w d)
    (hg : ∀ d ∈ g.support, m ≤ Finsupp.weight w d) :
    weightPiece w (n+m) (f*g) = weightPiece w n f * weightPiece w m g := by
  classical
  ext d
  have hh (P : Prop) [Decidable P] (a : (E →₀ ℕ) × (E →₀ ℕ) → ℂ) :
      (if P then ∑ x ∈ antidiagonal d, a x else 0) =
        ∑ x ∈ antidiagonal d, if P then a x else 0 := by by_cases h : P <;> simp [h]
  rw [coeff_weightPiece,coeff_mul,coeff_mul,hh]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  have he : u + v = d := mem_antidiagonal.mp huv
  simp only [coeff_weightPiece,← he,map_add]
  by_cases hu : coeff u f = 0
  · simp [hu]
  by_cases hv : coeff v g = 0
  · simp [hv]
  have := hf u (mem_support_iff.mpr hu)
  have := hg v (mem_support_iff.mpr hv)
  split_ifs <;> first | omega | rfl | simp

variable {p : ℕ} {pos : Bool} {S : Finset (LSite p)} {Y : Set (NCoord p → ℂ)}

/-- **Removal of a closed condition.** An initial form with a nonzero
coefficient on the plane certifies that imposing nonvanishing before
degeneration does not remove the plane from the limit. -/
theorem sitePlane_avoid {w : NCoord p → ℕ} (h : sitePlane pos S ⊆ weightLimit w Y)
    {g : MvPolynomial (NCoord p) ℂ} {d : NCoord p →₀ ℕ}
    (hd : d.support ⊆ S.image (lineCoord pos)) (hc : coeff d g ≠ 0)
    (hg : ∀ e ∈ g.support, Finsupp.weight w d ≤ Finsupp.weight w e) :
    sitePlane pos S ⊆ weightLimit w {x ∈ Y | eval x g ≠ 0} := by
  classical
  intro x hx f hf n hn
  have hfg : f*g ∈ vanishingIdeal ℂ Y := by
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    rw [aeval_eq_eval,_root_.map_mul]
    by_cases h0 : eval y g = 0
    · rw [h0,mul_zero]
    · exact mul_eq_zero.mpr (Or.inl (mem_vanishingIdeal_iff.mp hf _ ⟨hy,h0⟩))
  let Q (c : NCoord p) := c ∈ S.image (lineCoord pos)
  let ρ : MvPolynomial (NCoord p) ℂ →ₐ[ℂ] MvPolynomial (NCoord p) ℂ := aeval (fun c => if Q c then (X c : MvPolynomial (NCoord p) ℂ) else 0)
  have hρ (z : NCoord p → ℂ) (P : MvPolynomial (NCoord p) ℂ) :
      aeval z (ρ P) = eval (fun c => if Q c then z c else 0) P := by
    unfold ρ
    rw [comp_aeval_apply]
    simp only [apply_ite (aeval z),aeval_X,map_zero,aeval_eq_eval]
  have he : ρ (weightPiece w n f) * ρ (weightPiece w (Finsupp.weight w d) g) = 0 := by
    rw [← _root_.map_mul,← weightPiece_mul hn hg]
    apply MvPolynomial.funext
    intro z
    rw [map_zero,← aeval_eq_eval,hρ]
    exact h (fun _ hc => ite_eq_right hc) _ hfg _ (weight_product_bound hn hg)
  have hne : ρ (weightPiece w (Finsupp.weight w d) g) ≠ 0 := by
    intro ho
    have hh := congrArg (coeff d) ho
    unfold ρ at hh
    rw [coeff_aeval_kill,ite_eq_left (show ∀ c ∈ d.support, Q c from fun _ h' => hd h'),
      coeff_weightPiece,ite_eq_left rfl,coeff_zero] at hh
    exact hc hh
  have hv := hρ x (weightPiece w n f)
  have hx' : (fun c => if Q c then x c else 0) = x := by
    funext c
    split
    next => rfl
    next hh => exact (hx c hh).symm
  rw [(mul_eq_zero.mp he).resolve_right hne,map_zero,hx'] at hv
  exact hv.symm

end SymFun.HookRibbon.Circular
