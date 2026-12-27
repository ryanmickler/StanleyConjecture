import StanleyConj.HookRibbonToursInteriorResolve

/-!
# Actual triangular switches for the two resolutions

We recover a replacement site on the changed line from the full square
words used in Lemma 3 of GPT Astra 6.3, *A Boolean interval partition
of the residual circular complex*, unpublished `residual_tour.md`,
§3 at `8709e14`. The exit test leaves the ordinary rank bound on the
two extras explicit.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j u : ℕ} {R F : Finset (Site p)} {s : Bool} {x y : Site p}

/-- The triangular condition is automatic for a stopped square time
when each physical right exit meets a later physical input. -/
theorem site_of_later (hu : u < length p) (h : Later p (stopAt R s u)) :
    ∃ z : LSite p, time z = u := by
  obtain ⟨ht,e⟩ := time_cell hu
  have hcon := h.contact_sites (decide (p*p ≤ u)) ht
  simp only [stopAt,e,ite_true,contactAt,decide_eq_true_eq] at hcon
  obtain ⟨z,_,c,m⟩ := hcon
  exact ⟨z,by rw [← e,← c,← m]; rfl⟩

/-- If stopping a comparison transposes two distinct inputs, the
site is absent from the ridge and its entry transposition is the
specified one. -/
theorem switch_at_time (ne : i ≠ j) (hs : side y = s) (hy : time (localSite y) = u)
    (step : (swap i j).trans (pos R s (u+1)) = pos R s u) :
    y ∉ R ∧ changeAt R y = swap i j := by
  subst s u
  have absent : y ∉ R := by
    intro h
    have e := DFunLike.congr_fun step i
    simp only [trans_apply,swap_apply_left,pos,move,siteAt_time,h,ite_true,refl_apply] at e
    exact ne ((pos R (side y) (time (localSite y))).injective e.symm)
  refine ⟨absent,?_⟩
  ext z
  let t := time (localSite y)
  have e := pos_after (mem_insert_self y R) (Nat.lt_succ_self t) z
  rw [erase_insert absent] at e
  apply (pos R (side y) (t+1)).injective
  change pos R (side y) (t+1) (swap (entry R y false) (entry R y true) z) = _
  rw [← e]
  have v := DFunLike.congr_fun step z
  change pos R (side y) (t+1) (swap i j z) = pos R (side y) t z at v
  rw [v,pos,trans_apply,pos_before (insert y R) y le_rfl,erase_insert absent]
  simp [move,t,siteAt_time]

/-- Cancelling an interleaving pair gives a physical switch. Its
support has the required ranks if the new pairing avoids the two
extras in the ordinary case. This last check is void for residual ranks. -/
theorem switch_of_interleaving (hp : p ≤ a+b+1)
    (hf : lineSupport F (side x) ∈ supports p a b) (hx : x ∈ F)
    (hr : F.erase x = R) (hs : side x = s)
    (ord : OrderedEnds p a (pos R s))
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j) (cross : Interleaves R s i j) :
    ∃ y, side y = s ∧ y ∉ R ∧ changeAt R y = swap i j ∧
      ((p = a+b+1 → pos R s (length p) (swap i j a) ≠ p+a) →
        lineSupport (insert y R) s ∈ supports p a b) := by
  obtain ⟨t,ht,step,test⟩ := resolve_interleaving ord hi hj ne cross
  have run := runs_stopped step
  have legal : Later p (stopAt R s t) := test.later run
  obtain ⟨z,hz⟩ := site_of_later ht legal
  let y := lineSite s z
  have sy : side y = s := by cases s <;> rfl
  have ly : localSite y = z := by cases s <;> rfl
  obtain ⟨absent,sw⟩ := switch_at_time ne sy (show time (localSite y) = t by rw [ly,hz]) step
  refine ⟨y,sy,absent,sw,?_⟩
  intro extra
  have ex (e : p = a+b+1) : stopped R s t i j (length p) a ≠ p+a := by
    rw [stopped,ite_eq_left ht,trans_apply]
    exact extra e
  have face := legal.face (test.blanks run hp ex)
  have eq : sites p (stopAt R s t) = insert z (lineSupport R s) := by
    subst s R
    rw [stop_sites F x hz,line_erase]
  rw [eq] at face
  have fresh : z ∉ lineSupport R s := fun h => absent (mem_filter.mp h).2
  have line : lineSupport (insert y R) s = insert z (lineSupport R s) := by
    ext w
    cases s <;> simp [lineSupport,lineSite,y]
  rw [line]
  refine mem_supports.mpr ⟨?_,face⟩
  rw [card_insert_of_notMem fresh,← hr,← hs,line_erase,card_erase_add_one (mem_line hx)]
  exact (mem_supports.mp hf).1

end SymFun.HookRibbon.Circular.Tours
