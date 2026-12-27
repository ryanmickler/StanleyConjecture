import StanleyConj.HookRibbonPlanarOpposite

/-!
# The full exterior is the doubled opposite partition

Return calculation in §6 of GPT Astra 6.3, `mixed_hook_tours.md`
at `6a9e64d`, and §§2 and 5 of `residual_tour.md` at `559f43b`
(unpublished). The returned slot determines the reflected mate,
including paths visiting either extra endpoint. We do not assume a
shortest word or a bound on the number of active paths.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv SymFun.HookRibbon.Circle

variable {p a b i j : ℕ} {s o : Bool} {F : Finset (Site p)} {z : Slot p}
  {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)} {ρ : Slot p → ℕ}

/-- A path from a physical opposite input uses at most two opposite
arcs. In the ordinary case where it reaches Y₀, injectivity of the
mate forces the arc from X₀ to have a physical exit. -/
theorem other_path (hf : F ∈ pairedFacets p a b)
    (rule : CircuitRule p a b d) (route : BlankRoute p a b o d)
    (read : ReadsSlots d F σ) (hc : (if s then b else a) < p)
    (he : (if s then a else b) < p)
    (hit : Hits (extendedInputs p (if s then b else a)) (selected z s) σ ρ)
    (hi : i ∈ range (p+1)) (phys : i ≠ 0) :
    let c := if s then b else a
    let e := if s then a else b
    let f := mate e (lineSupport F (!s))
    ρ (selected z (!s) (gridInput p e i)) = gridInput p c (mirror p (closeMate o f i)) := by
  intro c e f
  have step := other_step hf rule route read hc he hit hi
  change ρ (selected z (!s) (gridInput p e i)) =
    if o = true ∧ f i = 0 then ρ (selected z (!s) e) else gridInput p c (mirror p (f i)) at step
  rw [step]
  by_cases extra : o = true ∧ f i = 0
  · have zero : 0 ∈ range (p+1) := by simp
    have ne : f 0 ≠ 0 := fun eq =>
      (grid_double (other_support hf s)).inj.ne hi zero phys (extra.2.trans eq.symm)
    have more := other_step hf rule route read hc he hit zero
    change ρ (selected z (!s) (gridInput p e 0)) =
      if o = true ∧ f 0 = 0 then ρ (selected z (!s) e) else gridInput p c (mirror p (f 0)) at more
    rw [ite_eq_right (fun a => ne a.2),show gridInput p e 0 = e by simp [gridInput]] at more
    simpa [closeMate,extra.1,extra.2,phys] using more
  rw [ite_eq_right extra]
  by_cases flag : o = true
  · simp [closeMate,flag,phys,show f i ≠ 0 from fun e => extra ⟨flag,e⟩]
  simp [closeMate,flag]

/-- **First return at every extended output.** In the opposite
line's numbering, the starting X index is the reflection of p-j.
After the matching with the appropriate zero convention, reflect the
result back to obtain the input on the selected line. -/
theorem full_return (hf : F ∈ pairedFacets p a b)
    (rule : CircuitRule p a b d) (route : BlankRoute p a b o d)
    (read : ReadsSlots d F σ) (hc : (if s then b else a) < p)
    (he : (if s then a else b) < p)
    (hit : Hits (extendedInputs p (if s then b else a)) (selected z s) σ ρ)
    (hj : j < p ∨ j = p+(if s then b else a)) :
    let c := if s then b else a
    let e := if s then a else b
    let f := mate e (lineSupport F (!s))
    ρ (atPair z (d s j)) = gridInput p c (mirror p (closeMate o f (mirror p (p-j)))) := by
  intro c e f
  rcases hj with lt | rfl
  · have mi := mirror_mem (mem_range.mpr (show p-j < p+1 by omega))
    have nz : mirror p (p-j) ≠ 0 := by unfold mirror; split <;> omega
    have path := other_path hf rule route read hc he hit mi nz
    change ρ (selected z (!s) (gridInput p e (mirror p (p-j)))) = _ at path
    rw [reflected_input e lt] at path
    rw [rule.1 _ _ lt]
    exact path
  rw [full_blank hf route read hit]
  have zero : 0 ∈ range (p+1) := by simp
  have ez : p - (p+(if s then b else a)) = 0 := by omega
  rw [ez,mirror_zero]
  cases o
  · have step := other_step hf rule route read hc he hit zero
    change ρ (selected z (!s) (gridInput p e 0)) =
      if false = true ∧ f 0 = 0 then ρ (selected z (!s) e) else gridInput p c (mirror p (f 0)) at step
    rw [show gridInput p e 0 = e by simp [gridInput]] at step
    simpa only [closeMate,Bool.false_eq_true,false_and,ite_false] using step
  · have step := hit_grid hc hit zero
    simpa [closeMate,gridInput,c] using step

end SymFun.HookRibbon.Circular.Tours.LargeLink
