import StanleyConj.MacdonaldSchubertInterval

/-!
# From single shifts to the two blocks

An algebraic substitute for the vanishing implication of Theorem 1
of `marker_moments.md` (17 December 2026, correction 19 December).
Use the initial segments in (1), with the whole output orbit, and
work with the ordered definition, not the filling formula.
-/

noncomputable section
open Finset MvPolynomial KnopInterp
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {α : Fin n → ℕ} {f g : Alphabet n}

/-- Inverse rotation cancels the first shift of a symmetric polynomial. -/
theorem delta_shift_succ {p : Alphabet (n+1)} (hp : p.IsSymmetric) {k : ℕ} (hk : k ≤ n) :
    delta macQ n (shiftOp macQ (slots (n+1) (k+1)) p) =
      shiftOp macQ (slots (n+1) k) p := by
  have he : (delta macQ n).comp ((shiftOp macQ (slots (n+1) (k+1))).comp
        (rename (finRotate (n+1)))) = shiftOp macQ (slots (n+1) k) := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [AlgHom.comp_apply, shiftOp_X, delta, not_lt.mpr hk]
        rw [← mul_assoc, ← map_mul,
          mul_inv_cancel₀ _root_.macQ_ne_zero, map_one, one_mul]
      · have hr : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
        simp only [AlgHom.comp_apply, rename_X, hr, shiftOp_X, mem_slots, Fin.val_succ,
          Fin.val_castSucc, Nat.add_lt_add_iff_right]
        split <;> simp [delta]
  simpa only [AlgHom.comp_apply, hp _] using
    congrArg (fun φ : Alphabet (n+1) →ₐ[QQt] Alphabet (n+1) => φ p) he

/-- Common shifts of two symmetric polynomials can be removed when
testing the entire orbit. -/
theorem orbitZero_common (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    {k r : ℕ} (hk : k ≤ r) (hr : r ≤ n) :
    OrbitZero α (shiftOp macQ (slots n r) f * shiftOp macQ (slots n k) g) ↔
      OrbitZero α (shiftOp macQ (slots n (r-k)) f * g) := by
  induction k generalizing r with
  | zero => rw [slots_zero, empty_shift, Nat.sub_zero]
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases n with
      | zero => omega
      | succ n =>
        rw [← orbitZero_delta, map_mul, delta_shift_succ hf (by omega), delta_shift_succ hg (by omega),
          Nat.add_sub_add_right, ih (by omega) (by omega)]

/-- Equivariance of a table whose multiplier is fixed on the interval. -/
theorem covariant_shift {B : Finset (Fin n)} {x : Localized n}
    (hf : ∀ i ∈ B, ∀ j ∈ B, rename (Equiv.swap i j) f = f)
    (hx : ∀ i ∈ B, ∀ j ∈ B, embed (Equiv.swap i j).toEmbedding x = x) :
    Covariant (fun A => shifted f A * x) B := by
  intro i hi j hj A _
  rw [map_mul, hx i hi j hj, shifted, embed_apply, shift_rename, Equiv.coe_toEmbedding,
    hf i hi j hj]
  rfl

/-- Apply the suffix operator to the first input while the second
input has a prescribed initial shift of size `k`. -/
theorem suffix_zero (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (hz : ∀ r ≤ n, OrbitZero α (shiftOp macQ (slots n r) f * g))
    {j k : ℕ} (hj : j ≤ n) (hk : k ≤ j) :
    ZeroAt α (difference 1 (slots n j)ᶜ (shifted (shiftOp macQ (slots n j) f)) *
      shifted g (slots n k)) := by
  have he : (slots n j)ᶜ = segment n j (n-j) := by
    rw [segment, Nat.add_sub_of_le hj, slots_self, compl_eq_univ_sdiff]
  rw [he]
  refine ZeroAt.difference (by omega) (covariant_shift ?_ ?_) ?_
  · intro i hi u hu
    have hx := (mem_sdiff.mp hi).2
    have hy := (mem_sdiff.mp hu).2
    rw [← Equiv.coe_toEmbedding, shift_rename, map_swap_out hx hy, Equiv.coe_toEmbedding, hf _]
  · intro i hi u hu
    have hx : i ∉ slots n k := fun h => (mem_sdiff.mp hi).2 (slots_mono hk h)
    have hy : u ∉ slots n k := fun h => (mem_sdiff.mp hu).2 (slots_mono hk h)
    rw [shifted, embed_apply, shift_rename, map_swap_out hx hy, Equiv.coe_toEmbedding, hg _]
  · intro r hr
    have hd : Disjoint (slots n j) (segment n j r) := by
      rw [disjoint_left]; exact fun _ h h' => (mem_sdiff.mp h').2 h
    rw [← shift_union hd, segment, union_sdiff_of_subset (slots_mono (by omega)),
      shifted, shifted, ← map_mul, zeroAt_map, orbitZero_common hf hg (by omega) (by omega)]
    exact hz _ (by omega)

/-- After restoring the full determinant, both lowering denominators
cancel. -/
theorem position_det {P : YoungDiagram → SymFun QQt} (hp : IsMacdonaldP macQ macT P)
    (μ ν : YoungDiagram) (n j : ℕ) :
    algebraMap _ (Localized n) ((∏ i : Fin n, X i) * positionPolynomial hp μ ν n j) =
      difference 1 (slots n j) (shifted (toPoly n (macJ macQ macT P ν))) *
        difference 1 (slots n j)ᶜ (shifted
          (shiftOp macQ (slots n j) (toPoly n (macJ macQ macT P μ)))) := by
  have hd (B : Finset (Fin n)) : denominator B ≠ 0 := by
    rw [denominator,map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => letter_ne_zero i
  have he : algebraMap (Alphabet n) (Localized n) (∏ i : Fin n, X i) =
      denominator (slots n j) * denominator (slots n j)ᶜ := by
    rw [denominator,denominator,← map_mul,prod_mul_prod_compl]
  rw [map_mul, he, positionPolynomial_spec, positionBlocks]
  change _ * (lower (slots n j)ᶜ _ * lower (slots n j) _) = _
  rw [lower_eq_difference, lower_eq_difference]
  have h₁ := hd (slots n j)
  have h₂ := hd (slots n j)ᶜ
  field_simp
  exact mul_comm _ _

/-- Vanishing for all prefix shifts implies vanishing of the two
difference operators on the original output orbit. -/
theorem blocks_zero (hf : f.IsSymmetric) (hg : g.IsSymmetric)
    (hz : ∀ r ≤ n, OrbitZero α (shiftOp macQ (slots n r) f * g))
    {j : ℕ} (hj : j ≤ n) :
    ZeroAt α (difference 1 (slots n j) (shifted g) *
      difference 1 (slots n j)ᶜ (shifted (shiftOp macQ (slots n j) f))) := by
  have he (k : ℕ) : segment n 0 k = slots n k := by simp [segment, slots_zero]
  let x := difference 1 (slots n j)ᶜ (shifted (shiftOp macQ (slots n j) f))
  have hc : Covariant (fun A => shifted g A * x) (slots n j) := by
    apply covariant_shift (fun i _ u _ => hg _)
    intro i hi u hu
    let σ := Equiv.swap i u
    have hs := map_swap_in hi hu
    have ht := map_swap_out (notMem_compl.mpr hi) (notMem_compl.mpr hu)
    have hden : embed σ.toEmbedding (denominator (slots n j)ᶜ) = denominator (slots n j)ᶜ := by
      calc
        _ = denominator ((slots n j)ᶜ.map σ.toEmbedding) := by
          simp only [denominator, embed_apply, map_prod, prod_map, rename_X]
        _ = _ := by rw [show (slots n j)ᶜ.map σ.toEmbedding = _ from ht]
    have hd : denominator (slots n j)ᶜ ≠ 0 := by
      rw [denominator, map_prod]
      exact prod_ne_zero_iff.mpr fun v _ => letter_ne_zero v
    have hw := div_mul_cancel₀ x hd
    rw [← hw]
    unfold x
    rw [← lower_eq_difference]
    rw [map_mul, hden, embed_lower, shift_rename, show (slots n j)ᶜ.map σ.toEmbedding = _ from ht,
      show (slots n j).map σ.toEmbedding = _ from hs, Equiv.coe_toEmbedding, hf σ,
      lower_eq_difference]
  rw [← he j] at hc
  have h := ZeroAt.difference (by omega : 0+j ≤ n) hc (α := α) (by
    intro k hk
    rw [he, mul_comm]
    exact suffix_zero hf hg hz hj hk)
  rw [he] at h
  exact h

end SymFun.ColumnSplit.Schubert
