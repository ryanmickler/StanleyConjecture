import StanleyConj.HookRibbonPlanarBlanks
import StanleyConj.HookRibbonLargeLinkCut

/-!
# The full first hit on a single line

For the planar closures in §6 of GPT Astra 6.3, `mixed_hook_tours.md`
at `6a9e64d`, and §2 of `residual_tour.md` at `559f43b` (unpublished).
A full first hit skips every fixed blank and every input on the
opposite line. The two rank conventions differ only at extra outputs.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b c i : ℕ} {s t o : Bool} {F : Finset (Site p)} {z : Slot p}
  {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)} {ρ : Slot p → ℕ}

/-- A cyclic traversal admits a first-hit map on all physical
inputs and the extra input at c. -/
theorem full_hits (hc : c < p) (cy : σ.IsCycleOn (univ : Finset (Slot p))) (s : Bool) (z : Slot p) :
    ∃ ρ, Hits (extendedInputs p c) (selected z s) σ ρ := by
  refine hits_exists ⟨c,mem_extendedInputs.mpr ⟨by omega,fun _ => rfl⟩⟩ ?_ (slot_transitive cy)
  intro u hu v hv e
  have eq := congrArg readSlot e
  rw [selected,selected,read_atPair z s (mem_extendedInputs.mp hu).1,
    read_atPair z s (mem_extendedInputs.mp hv).1] at eq
  exact (Prod.mk.inj eq).2

/-- A skipped input gives the same first hit as the connection
at its actual grid exit. -/
theorem full_skip (read : ReadsSlots d F σ) (hit : Hits (extendedInputs p c) (selected z s) σ ρ)
    (lt : i < 2*p) (out : t = s → ¬ onLine p c i) :
    ρ (atPair z (d t (exitPos (lineSupport F t) i))) = ρ (selected z t i) := by
  have eq := read (selected z t i)
  rw [selected,read_atPair z t lt] at eq
  simp only [pos_support F] at eq
  change readSlot (σ (selected z t i)) = d t (exitPos (lineSupport F t) i) at eq
  rw [← eq,atPair_read]
  apply hit.skip
  intro j hj e
  have val := congrArg readSlot e
  rw [selected,selected,read_atPair z t lt,read_atPair z s (mem_extendedInputs.mp hj).1] at val
  obtain ⟨ts,rfl⟩ := Prod.mk.inj val
  exact out ts (mem_extendedInputs.mp hj)

/-- On a facet, the first hit is constant along every fixed path.
Consequently the two extra outputs have the first hits specified by
the blank route, independently of which line is selected. -/
theorem full_blank (hf : F ∈ pairedFacets p a b) (route : BlankRoute p a b o d)
    (read : ReadsSlots d F σ)
    (hit : Hits (extendedInputs p (if s then b else a)) (selected z s) σ ρ) (t : Bool) :
    ρ (atPair z (d t (p+(if t then b else a)))) =
      if o then ρ (selected z t (if t then b else a))
      else ρ (selected z (!t) (if t then a else b)) := by
  refine route (fun w => ρ (atPair z w)) ?_ t
  intro u l hl ne
  have e := full_skip read hit (t := u) (i := l) (by omega) (by
    rintro rfl h
    exact ne (h.2 hl))
  rw [fixed_blank_exits_general (paired_line hf u) hl ne] at e
  exact e

end SymFun.HookRibbon.Circular.Tours.LargeLink
