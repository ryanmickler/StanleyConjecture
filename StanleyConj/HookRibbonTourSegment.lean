import StanleyConj.HookRibbonTourOrdered

/-!
# The priority comparison at one grid time

In the joined traversal of `mixed_hook_tours.md` at `6a9e64d`, §6,
a prescribed contact has no letter, a crossing updates the position
permutation, and an unprescribed contact compares the two incoming
names. This step uses no restriction on the ranks.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n t u : ℕ} {P T : Finset (LSite (n+1))} {c : Bool}
  {i : Fin (n+1+n)} {σ : Perm (Fin (n+1+n+1))} {π : Fin (n+1+n+1) ↪ ℕ}

/-- The joined time identifies one physical site in the selected line. -/
theorem time_injective {p : ℕ} : Function.Injective (time (p := p)) := by
  intro x y e
  by_contra h
  exact time_ne (x := .inl x) (y := .inl y) (by simpa using h) rfl e

/-- The time of a contact in either forward square is the joined
time of a site of its support. -/
theorem contact_time_iff {p : ℕ} (S : Finset (LSite p)) (c : Bool) (h : t < p*p) :
    contactAt S c t ↔ ∃ z ∈ S, time z = joinedTime p c t := by
  constructor
  · rw [contactAt,decide_eq_true_eq]
    rintro ⟨z,hz,rfl,rfl⟩
    exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,e⟩
    exact (contact_iff S c h).mpr ⟨.inl z,by simp [hz],by rw [← e]; exact siteAt_time (.inl z)⟩

/-- Once the state agrees with the path positions, the names at the
two compared positions are the incoming names of the actual site. -/
theorem Tracks.incoming_eq (h : Tracks T u σ) (hi : i.val = lower (n+1) u)
    {z : LSite (n+1)} (hz : time z = u) :
    incoming T z false = σ i.castSucc ∧ incoming T z true = σ i.succ := by
  have eq (k : Fin (n+1+n+1)) : pos (T.disjSum T) false u (σ k).val = k.val := by
    rw [← h]; simp
  have e (b : Bool) : pos (T.disjSum T) false u (incoming T z b).val =
      lower (n+1) u + b.toNat := by
    subst u
    exact pos_entry (T.disjSum T) (.inl z) b
  constructor <;> apply Fin.ext <;> apply (pos (T.disjSum T) false u).injective <;>
    rw [e,eq] <;> simp [hi]

/-- The test at a single time is vacuous for a crossing or a
prescribed site and is precisely the order test otherwise. -/
theorem Tracks.test (h : Tracks T (joinedTime (n+1) c t) σ)
    (ht : t < (n+1)*(n+1)) (hi : i.val = lower (n+1) (joinedTime (n+1) c t)) :
    (∀ z ∈ T, z ∉ P → joinedTime (n+1) c t ≤ time z →
        time z < joinedTime (n+1) c t + 1 → π (incoming T z false) < π (incoming T z true)) ↔
    (contactAt P c t = false → contactAt T c t = true → π (σ i.castSucc) < π (σ i.succ)) := by
  constructor
  · intro f hp hc
    obtain ⟨z,hz,eq⟩ := (contact_time_iff T c ht).mp hc
    have hz' : z ∉ P := fun he => Bool.eq_false_iff.mp hp
      ((contact_time_iff P c ht).mpr ⟨z,he,eq⟩)
    obtain ⟨l,r⟩ := h.incoming_eq hi eq
    rw [← l,← r]
    exact f z hz hz' eq.ge (by omega)
  · intro f z hz hz' l r
    have eq : time z = joinedTime (n+1) c t := by omega
    have hp : contactAt P c t = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨y,hy,e⟩ := (contact_time_iff P c ht).mp he
      exact hz' (time_injective (e.trans eq.symm) ▸ hy)
    obtain ⟨a,b⟩ := h.incoming_eq hi eq
    rw [a,b]
    exact f hp ((contact_time_iff T c ht).mpr ⟨z,hz,eq⟩)

/-- The contribution of one cell to the trace on its joined line.
The argument i is the comparison index in joined order. -/
def cellTrace (P T : Finset (LSite (n+1))) (c : Bool) (t : ℕ) (i : Fin (n+1+n)) :=
  if contactAt P c t then [] else [(i,!contactAt T c t)]

/-- The trace step advances the positions as in the tour. At every
unprescribed contact it imposes exactly the priority test. -/
theorem reads_cell (hp : P ⊆ T) (ht : t < (n+1)*(n+1))
    (hi : i.val = lower (n+1) (joinedTime (n+1) c t)) :
    ReadsSegment P T π (joinedTime (n+1) c t) (joinedTime (n+1) c t + 1)
      (cellTrace P T c t i) := by
  intro σ h
  rw [h.test ht hi]
  constructor
  · intro k
    rw [pos,move_eq_forward_decision T c ht]
    cases e : contactAt P c t
    · cases f : contactAt T c t
      · simp only [cellTrace,e,f,Bool.false_eq_true,ite_false,Bool.not_false,out_cons,
          Words.step,ite_true,out_nil,mul_one,inv_mul_adj_apply,adj_val,h k,hi,trans_apply,swap_apply_def]
      · simpa [cellTrace,e,f,Words.step] using h k
    · simpa [cellTrace,e,keeps_of_subset hp c t e] using h k
  · cases e : contactAt P c t <;> cases f : contactAt T c t <;>
      simp [cellTrace,e,f,ordered_cons,ordered_nil]

end SymFun.HookRibbon.Circular.Connected
