import StanleyConj.MacdonaldSchubertRows
import StanleyConj.MacdonaldSchubertTies

/-!
# Nonzero off-diagonal exchange

For the row tests in *Individual Schubert contributions for a hook
input* (unpublished), "Positions and support" (23 December 2026), we
need the nonzero off-diagonal entry in `marker_row.md`, Lemma 1 (2). We
test the dual action on the top part of the swapped interpolation
polynomial.
-/

noncomputable section
open MvPolynomial KnopInterp KnopTopPart MacCongruence
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {α : Fin (n+1) → ℕ} {i : Fin n} {p : Alphabet (n+1)}

/-- Distinct adjacent parts exclude the extra factor of `t` in the
numerator of the exchange coefficient. -/
theorem unequal_bar (h : α i.castSucc ≠ α i.succ) :
    bar macQ macT α i.castSucc ≠ macT * bar macQ macT α i.succ := by
  have hg := generic_macQ_macT
  let a := kIdx α i.castSucc
  let b := kIdx α i.succ
  have ht (k : ℕ) : macT * macT ^ (-((k+1 : ℕ) : ℤ)) = macT ^ (-(k : ℤ)) := by
    rw [← zpow_one_add₀ hg.t_ne_zero]; push_cast; ring_nf
  rcases lt_or_gt_of_ne h with hl|hl
  · intro he
    apply qpow_tzpow_ne hg hl (show b ≤ a+1 from (kIdx_le_of_lt hl).trans (Nat.le_succ _))
    apply mul_left_cancel₀ hg.t_ne_zero
    rw [mul_left_comm macT (macQ ^ α i.castSucc), ht]
    exact he.symm
  · have hb : a < b := kIdx_lt_kIdx (Or.inl ⟨Fin.castSucc_lt_succ,hl.le⟩)
    change _ ≠ macT * (macQ ^ α i.succ * macT ^ (-(b : ℤ)))
    rw [mul_left_comm, show b = b-1+1 by omega, ht]
    exact qpow_tzpow_ne hg hl (show a ≤ b-1 by omega)

/-- If a coordinate and its Hecke transform vanish, the coordinate
with exchanged adjacent parts vanishes too. -/
theorem exchange_zero (h : scaledCoordinate α p = 0)
    (hh : scaledCoordinate α (hecke macT i p) = 0) :
    scaledCoordinate (α ∘ Equiv.swap i.castSucc i.succ) p = 0 := by
  by_cases ht : α i.castSucc = α i.succ
  · rwa [comp_swap_eq_self ht]
  have hg := generic_macQ_macT
  let β := α ∘ Equiv.swap i.castSucc i.succ
  have hs : size α = size β := (size_comp_perm _ _).symm
  have hb : E macQ macT β ∈ orbitSpace macQ macT β :=
    E_mem_orbitSpace hg ⟨Equiv.refl _,rfl⟩
  have hn : α ≠ β := fun e => ht (by simpa [β] using congrFun e i.castSucc)
  have hv := eval_E_eq_zero hg hs.le hn
  obtain ⟨a,b,he⟩ := scaledCoordinate_exchange α i
  have hne : b ≠ 0 := by
    intro hz
    have hw := DFunLike.congr_fun he (topE β)
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, topE, ← homogeneousComponent_map_of_isHomogeneous _
        (fun _ _ => isHomogeneous_heckeBar macT i),
      scaledCoordinate_eval hs (heckeBar_mem_orbitSpace hg i hb), scaledCoordinate_eval hs hb,
      hv, hz, smul_zero, zero_smul, zero_add] at hw
    have hx := eval_heckeBar_bar macQ macT α i (E macQ macT β)
    rw [hw, hv, mul_zero, mul_zero, zero_add, ← bar_comp_swap _ _ ht] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (unequal_bar ht)) (eval_E_self_ne_zero hg β) hx.symm
  rw [hecke_eq_heckeBar_add, map_add, map_smul, h, smul_zero, add_zero,
    ← LinearMap.comp_apply, he, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h, smul_zero, zero_add, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- When both coordinates vanish, so does the Hecke transform. -/
theorem hecke_of_zero (h : scaledCoordinate α p = 0)
    (ht : scaledCoordinate (α ∘ Equiv.swap i.castSucc i.succ) p = 0) :
    scaledCoordinate α (hecke macT i p) = 0 := by
  obtain ⟨a,b,he⟩ := scaledCoordinate_exchange α i
  rw [hecke_eq_heckeBar_add, map_add, map_smul, h, smul_zero, add_zero,
    ← LinearMap.comp_apply, he, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h, ht, smul_zero, smul_zero, zero_add]

/-- At a tie the unnormalized Hecke operator acts by `t`. -/
theorem hecke_tie (h : α i.castSucc = α i.succ) (p : Alphabet (n+1)) :
    scaledCoordinate α (hecke macT i p) = macT * scaledCoordinate α p := by
  rw [hecke_eq_heckeBar_add, scaledCoordinate, LinearMap.smul_apply, map_add, map_smul,
    (orderedCoordinate_spectrum α).heckeBar_of_eq i h, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring

end SymFun.ColumnSplit.Schubert
