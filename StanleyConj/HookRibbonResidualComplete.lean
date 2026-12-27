import StanleyConj.HookRibbonResidualCircuit

/-!
# Visits to all inputs of the residual tour

An arbitrary reconnection of the two joined grids gives a complete
tour as soon as it makes a single cycle on the slots. We apply this
to the residual grid of `residual_tour.md` at `3424741`, §2.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Equiv.Perm Finset

/-- Within one joined word the position permutation describes each
step, independently of the connection used at the end. -/
theorem follow_grid {p : ℕ} (M : Machine (Site p) State) (F : Finset (Site p))
    (step : ∀ s t l, t < length p → M.step F (s,t,l) = (s,t+1,move F s t l))
    (s : Bool) (i t : ℕ) (ht : t ≤ length p) :
    (M.step F)^[t] (startAt (s,i)) = (s,t,pos F s t i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step _ _ _ ht]
    rfl

/-- A single cycle of whole words visits every comparison input once.
The argument allows any start and reconnection satisfying the slot rule.
Within one word, invert the position permutation at the comparison time
to recover the unique entering position. -/
theorem complete_of_grid_cycle {p : ℕ} (M : Machine (Site p) State)
    (F : Finset (Site p)) (z : Slot p) (σ : Perm (Slot p))
    (start : M.start = startAt (readSlot z)) (inp : M.input = input p)
    (step : ∀ s t l, t < length p → M.step F (s,t,l) = (s,t+1,move F s t l))
    (join : ∀ w, M.step F ((readSlot w).1, length p,
      pos F (readSlot w).1 (length p) (readSlot w).2) = startAt (readSlot (σ w)))
    (cy : σ.IsCycleOn (univ : Finset (Slot p))) : M.Complete F := by
  let d := length p + 1
  let N := (univ : Finset (Slot p)).card
  have hd : 0 < d := Nat.succ_pos _
  have mem (w : Slot p) : w ∈ (univ : Finset (Slot p)) := mem_univ _
  have follow := follow_grid M F step
  have run (m : ℕ) : M.run F (d*m) = startAt (readSlot ((σ ^ m) z)) := by
    induction m with
    | zero => rw [Nat.mul_zero, pow_zero]; exact start
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm (_ * m), Machine.run, Function.iterate_add_apply]
      unfold Machine.run at ih
      rw [ih, pow_succ', mul_apply]
      let w := readSlot ((σ ^ m) z)
      change (M.step F)^[length p + 1] (startAt (w.1,w.2)) = _
      rw [Function.iterate_succ_apply', follow _ _ _ le_rfl]
      exact join _
  refine ⟨d*N, ?_, ?_⟩
  · rw [run, show (σ ^ N) z = z from cy.pow_card_apply (mem z), start]
  intro x c
  let t := time (localSite x)
  have ht : t < d := Nat.lt_succ_of_lt (time_lt _)
  obtain ⟨w,hw⟩ := exists_read (side x) (entry_bound F x c)
  have visit (i m : ℕ) (hi : i < d) :
      M.visit F (i + d*m) = some (x,c) ↔ i = t ∧ (σ ^ m) z = w := by
    rw [Machine.visit, inp, input_iff, Machine.run, Function.iterate_add_apply]
    have hr := run m
    unfold Machine.run at hr
    rw [hr, ← read_injective.eq_iff, hw]
    generalize readSlot ((σ ^ m) z) = v
    obtain ⟨s,l⟩ := v
    rw [follow _ _ _ (Nat.le_of_lt_succ hi)]
    simp only [port, entry, Prod.mk.injEq, t]
    constructor
    · rintro ⟨rfl,rfl,he⟩
      exact ⟨rfl, rfl, (Equiv.eq_symm_apply _).mpr he⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,Equiv.apply_symm_apply _ _⟩
  obtain ⟨m,hm,e⟩ := cy.exists_pow_eq (mem z) (mem w)
  refine ⟨t+d*m, ⟨?_, (visit t m ht).mpr ⟨rfl,e⟩⟩, ?_⟩
  · have hle := Nat.mul_le_mul_left d (show m+1 ≤ N from hm)
    rw [Nat.mul_succ] at hle
    omega
  · rintro k ⟨hk, hv⟩
    have hk' : k / d < N := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.mul_comm])
    rw [← Nat.mod_add_div k d] at hv
    obtain ⟨ht', he'⟩ := (visit _ _ (Nat.mod_lt k hd)).mp hv
    have h := (cy.pow_apply_eq_pow_apply (mem z)).mp (he'.trans e.symm)
    exact (Nat.mod_add_div k d).symm.trans
      (congrArg₂ (· + ·) ht' (congrArg (d * ·) (h.eq_of_lt_of_lt hk' hm)))

namespace Residual

variable {a b : ℕ}

/-- The residual grid follows the joined comparison word until its
final connection. This holds for arbitrary site sets, including ridges. -/
theorem step_grid (F : Finset (Site (a+b))) (s : Bool) (t l : ℕ)
    (ht : t < length (a+b)) :
    (residualGrid a b).step F (s,t,l) = (s,t+1,move F s t l) := by
  simp only [Machine.step, residualGrid, input, move, ht, ite_true]
  cases h : siteAt (a+b) s t with
  | none => rfl
  | some x =>
    obtain ⟨hs,he⟩ := of_siteAt h
    simp only [Option.bind_some]
    split_ifs with h₀ h₁ h₂ <;>
      simp_all [Machine.bit, Equiv.swap_apply_def]

/-- For positive ranks, the two line exit rules suffice for the complete
traversal used to order the residual facets. -/
theorem complete_of_lineExits (ha : 0 < a) (hb : 0 < b)
    (h₀ : LineExits (a+b) a b) (h₁ : LineExits (a+b) b a)
    {F : Finset (Site (a+b))} (hf : F ∈ residualFacets a b) :
    (residualGrid a b).Complete F := by
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨h,hc⟩ := mem_filter.mp hm
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨σ,hs,cy,-⟩ := cycle_of_exits ha hb hl hr hc h₀ h₁
  refine complete_of_grid_cycle _ _ (false,false,⟨0,by omega⟩) σ rfl rfl ?_ ?_ cy
  · exact step_grid _
  · intro w
    have he (s : Bool) : siteAt (a+b) s (length (a+b)) = none := by simp [siteAt]
    rw [hs]
    simp [Machine.step, residualGrid, input, he, nextSlot]

end Residual
end SymFun.HookRibbon.Circular.Tours
