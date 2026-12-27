import StanleyConj.MacdonaldSchubertRows

/-!
# The last variable and a repeated column

The last-variable rule of `marker_row.md` (17 December 2026, (3)-(4))
in the ordered basis. If a horizontal predecessor is possible and the
output has two new boxes in one column, the last part is determined.
-/

noncomputable section
open Finset MvPolynomial KnopInterp MacCongruence YoungDiagram
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {μ lam : YoungDiagram}

/-- Multiplication by the last variable requires the input orbit
obtained by shortening the last part and rotating it to the front. -/
theorem last_source {α : Fin (n+1) → ℕ} {f : Alphabet (n+1)}
    (h : scaledCoordinate α (X (Fin.last n) * f) ≠ 0) :
    ¬ OrbitZero (KnopInterp.star α) f := by
  obtain ⟨p,rfl⟩ := delta_surjective n f
  let L := orderedCoordinate α ∘ₗ raiseOp n
  have he : L = L (topE (KnopInterp.star α)) • orderedCoordinate (KnopInterp.star α) := by
    apply ext_top_E
    intro β
    rw [LinearMap.smul_apply, orderedCoordinate_top]
    split_ifs with ht
    · rw [ht,smul_eq_mul,mul_one]; rfl
    rw [smul_zero]
    have hz : orderedCoordinate α (topE (unstar β)) = 0 := by
      rw [topE, orderedCoordinate_top, ite_eq_right (show unstar β ≠ α from
        fun e => ht (by rw [← e, star_unstar]))]
    rw [topE_unstar, map_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ _root_.macQ_ne_zero)
  intro hz
  have hp := orbitZero_iff.mp (orbitZero_delta.mp hz) (KnopInterp.star α) ⟨Equiv.refl _,rfl⟩
  have hw : L p = 0 := by rw [he,LinearMap.smul_apply,hp,smul_zero]
  apply h
  rw [scaledCoordinate, LinearMap.smul_apply]
  exact smul_eq_zero_of_right _ hw

/-- Convert the orbit of a composition to the corresponding partition. -/
theorem appears_sorted {α : Fin n → ℕ} {p : Alphabet n} (h : ¬ OrbitZero α p) :
    Appears (ydOfFun (sortC α) (antitone_sortC α)) p := by
  refine ⟨length_ydOfFun_le _,?_⟩
  rw [ydFun_ydOfFun]
  exact fun hz => h (fun γ hγ => hz γ ((inOrbit_sortC α).trans hγ))

/-- Shortening the last part preserves the count at each positive
threshold other than that last part. -/
theorem count_star {α : Fin (n+1) → ℕ} {c : ℕ} (h : α (Fin.last n) ≠ c+1) :
    geCount (KnopInterp.star α) (c+1) = geCount α (c+1) := by
  unfold geCount
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => if c+1 ≤ α i then 1 else 0)]
  have he : (c+1 ≤ KnopInterp.star α 0) ↔ c+1 ≤ α (Fin.last n) := by
    rw [KnopInterp.star_zero]; omega
  simp only [he,star_succ]
  exact add_comm _ _

/-- A violation of the interlacing inequality in row `i` determines
the last part when removing it restores interlacing. -/
theorem last_of_interlacing {α : Fin (n+1) → ℕ} (ha : InOrbit (ydFun (n+1) lam) α)
    (hl : lam.length ≤ n+1) {i : ℕ} (hi : μ.rowLen i < lam.rowLen (i+1))
    (hr : ∀ j, (ydOfFun (sortC (KnopInterp.star α)) (antitone_sortC _)).rowLen (j+1) ≤ μ.rowLen j) :
    α (Fin.last n) = μ.rowLen i + 1 := by
  by_contra hn
  have hk : i+1 < n+1 := by
    by_contra! h
    rw [YoungDiagram.rowLen_eq_zero_of_length_le (hl.trans h)] at hi
    omega
  let k : Fin (n+1) := ⟨i+1,hk⟩
  let c := μ.rowLen i + 1
  have h₁ : k.val + 1 ≤ geCount (ydFun (n+1) lam) c := by
    rw [← sum_ite_le_eq k]
    apply sum_le_sum
    intro u _
    split
    · rename_i hu
      exact le_of_eq (ite_eq_left (show c ≤ ydFun _ lam u from
        hi.trans_le (lam.rowLen_anti _ _ hu))).symm
    exact Nat.zero_le _
  have h₂ : geCount (sortC (KnopInterp.star α)) c ≤ k.val := by
    rw [← sum_ite_lt_eq k]
    apply sum_le_sum
    intro u _
    by_cases hu : u < k
    · rw [ite_eq_left hu]; split <;> omega
    have he : sortC (KnopInterp.star α) k ≤ μ.rowLen i := by
      rw [← ydFun_ydOfFun (antitone_sortC (KnopInterp.star α))]
      exact hr i
    have hv := (antitone_sortC (KnopInterp.star α) (not_lt.mp hu)).trans he
    rw [ite_eq_right (show ¬c ≤ sortC (KnopInterp.star α) u from not_le.mpr (Nat.lt_succ_of_le hv))]
    exact Nat.zero_le _
  have he := count_star hn
  obtain ⟨σ,hσ⟩ := ha
  obtain ⟨τ,hτ⟩ := inOrbit_sortC (KnopInterp.star α)
  conv_lhs at he => rw [hτ, geCount_comp_perm]
  conv_rhs at he => rw [hσ, geCount_comp_perm]
  exact (Nat.not_succ_le_self _) (h₁.trans (he.ge.trans h₂))

end SymFun.ColumnSplit.Schubert
