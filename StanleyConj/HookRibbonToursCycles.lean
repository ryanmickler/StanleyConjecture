import StanleyConj.HookRibbonToursConnections
import StanleyConj.HookRibbonToursOverlay

/-!
# The two possible slot cycles

For the connections in GPT Astra 6.3, `mixed_hook_tours.md`, §3 at
`6a9e64d` (unpublished), we prove a parity criterion in place of the
turning argument of `bdd_circular_loops.md`, §4 at `52e4bc7`. Each cycle
containing a blank contains an extra blank if the fixed blank exits
are correct. Compatibility excludes all other cycles as soon as the
physical exits agree with the arcs of the labels.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The sign of a cycle, counting the element itself even for a fixed point. -/
theorem sign_orbit (σ : Perm α) [DecidableRel σ.SameCycle] (x : α) :
    sign (σ.cycleOf x) = -(-1)^(univ.filter (σ.SameCycle x)).card := by
  by_cases h : σ x = x
  · have he : univ.filter (σ.SameCycle x) = {x} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hz => (hz.eq_of_left h).symm,fun e => e.symm.sameCycle _⟩
    rw [he,(cycleOf_eq_one_iff σ).mpr h]
    simp
  · rw [(isCycle_cycleOf σ h).sign]
    have e : (σ.cycleOf x).support = univ.filter (σ.SameCycle x) := by
      ext y
      rw [mem_support,cycleOf_apply]
      simp only [mem_filter,mem_univ,true_and]
      by_cases hy : σ.SameCycle x y
      · exact iff_of_true (by rw [ite_eq_left hy]; exact mt hy.apply_eq_self_iff.mpr h) hy
      · simp [hy]
    rw [e]

/-- An odd permutation of an even set with at most two orbits has a
single orbit. The two designated representatives may initially coincide. -/
theorem one_orbit (σ : Perm α) (ev : Even (Fintype.card α)) (sg : sign σ = -1)
    (x y : α) (cov : ∀ z, σ.SameCycle x z ∨ σ.SameCycle y z) :
    σ.IsCycleOn (univ : Finset α) := by
  classical
  have same : σ.SameCycle x y := by
    by_contra ne
    have he (z : α) : σ.SameCycle y z ↔ ¬ σ.SameCycle x z :=
      ⟨fun hy hx => ne (hx.trans hy.symm),fun hx => (cov z).resolve_left hx⟩
    have eq : σ.cycleOf x * σ.cycleOf y = σ := by
      ext z
      rw [mul_apply,cycleOf_apply,cycleOf_apply]
      by_cases h : σ.SameCycle x z <;> simp [he,h]
    have cnt : (univ.filter (σ.SameCycle x)).card + (univ.filter (σ.SameCycle y)).card =
        Fintype.card α := by
      simp_rw [he]
      rw [card_filter_add_card_filter_not,card_univ]
    rw [← eq,map_mul,sign_orbit,sign_orbit,neg_mul_neg,← pow_add,cnt] at sg
    obtain ⟨m,hm⟩ := ev
    rw [hm,← two_mul,pow_mul] at sg
    norm_num at sg
  have hx (z : α) := (cov z).elim id (fun h => same.trans h)
  refine ⟨?_,fun u _ v _ => (hx u).symm.trans (hx v)⟩
  rw [coe_univ]
  exact σ.bijective.bijOn_univ

variable {p a b : ℕ}

/-- The left and right blank starts that are not fixed in the joined word. -/
def extra (a b : ℕ) (s : Bool) : Blank (a+b+1) :=
  (s,⟨if s then b else a,by split <;> omega⟩)

/-- If ordinary blanks advance to their prescribed successors, every
blank belongs to the cycle of one of the two extra starts. -/
theorem blank_coverage (a b : ℕ) (σ : Perm (Slot (a+b+1)))
    (h : ∀ w, w ≠ extra a b false → w ≠ extra a b true →
      σ (false,w) = (false,advance a b w)) (w : Blank (a+b+1)) :
    σ.SameCycle (false,extra a b false) (false,w) ∨
    σ.SameCycle (false,extra a b true) (false,w) := by
  let e := numbering a b
  let r := finRotate (2*(a+b+1))
  have hm (i : Fin (2*(a+b+1))) : r i ≠ i := by
    apply mem_support.mp
    rw [show r = finRotate _ from rfl,support_finRotate_of_le (by omega)]
    exact mem_univ _
  have sc : r.SameCycle (e w) (e (extra a b false)) :=
    ((isCycle_iff_sameCycle (hm (e w))).mp (isCycle_finRotate_of_le (by omega))).mpr (hm _)
  obtain ⟨n,hn⟩ := sc.exists_nat_pow_eq
  clear sc
  induction n generalizing w with
  | zero =>
    have he : w = extra a b false := e.injective hn
    rw [he]
    exact .inl .rfl
  | succ n ih =>
    by_cases h₀ : w = extra a b false
    · rw [h₀]; exact .inl .rfl
    by_cases h₁ : w = extra a b true
    · rw [h₁]; exact .inr .rfl
    have ha : e (advance a b w) = r (e w) := e.apply_symm_apply _
    have step := ih (advance a b w) (by rw [ha,← mul_apply,← pow_succ]; exact hn)
    rw [← h w h₀ h₁,sameCycle_apply_right,sameCycle_apply_right] at step
    exact step

/-- A permutation orbit of slots must contain a blank if all transitions
between physical inputs follow the compatible labels. -/
theorem orbit_has_blank {L R : List (ℕ × ℕ)} (hc : compatible p L R = true)
    (σ : Perm (Slot p))
    (h : ∀ (s : Bool) (i : Fin p), (σ (true,s,i)).1 = true →
      ∃ j : Fin p, σ (true,s,i) = (true,!s,j) ∧
        arcAt p (if s then R else L) i j)
    (z : Slot p) : ∃ w, σ.SameCycle z (false,w) := by
  classical
  by_contra hn
  have phys (v : Slot p) (hv : σ.SameCycle z v) : v.1 = true := by
    obtain ⟨c,w⟩ := v
    cases c
    · exact (hn ⟨w,hv⟩).elim
    · rfl
  let U := (univ.filter (σ.SameCycle z)).image (fun v => (v.2.1,v.2.2.val))
  have hu : U.Nonempty := ⟨_, mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,.rfl⟩,rfl⟩⟩
  apply no_closed_physical hc U hu
  · intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact v.2.2.isLt
  · intro w hw
    obtain ⟨⟨c,s,i⟩,hv,rfl⟩ := mem_image.mp hw
    have hsc := (mem_filter.mp hv).2
    have he : c = true := phys _ hsc
    subst c
    have hnext := hsc.apply_right
    obtain ⟨j,hj,arc⟩ := h s i (phys _ hnext)
    rw [hj] at hnext
    exact ⟨j.val,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hnext⟩,rfl⟩,arc⟩

end SymFun.HookRibbon.Circular.Tours
