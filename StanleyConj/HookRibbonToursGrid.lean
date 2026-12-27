import StanleyConj.HookRibbonToursRidges

/-!
# Following a site in the joined grids of the circular complex

We use the two grids of GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§1 and §3 (unpublished). The first grid runs forward. In the second grid both
time and position are reversed. All indices are zero-based. The grid is square
even though `LSite` allows contacts only on the weak upper triangle in the
first grid and on the strict upper triangle in the second.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ}

/-- The line of a site. The first line has value `false`. -/
def side : Site p → Bool
  | .inl _ => false
  | .inr _ => true

/-- The site in the coordinates of its own line. -/
def localSite : Site p → LSite p
  | .inl x | .inr x => x

/-- The site on line `s` with given local coordinates. -/
def lineSite (s : Bool) (x : LSite p) : Site p := if s then .inr x else .inl x

/-- The number of comparisons made in a joined word on one line. -/
def length (p : ℕ) : ℕ := 2 * (p*p)

/-- The time of a contact in the joined word of its line. -/
def time (x : LSite p) : ℕ :=
  let u := x.src.val + p * x.tgt.val
  if x.col then length p - 1 - u else u

/-- The cell index, in the reading order of the forward grid. -/
def cell (p t : ℕ) : ℕ := if t < p*p then t else length p - 1 - t

/-- The earlier position compared at time `t`. -/
def lower (p t : ℕ) : ℕ :=
  let i := cell p t % p
  let j := cell p t / p
  if t < p*p then p - 1 + i - j else p - 1 + j - i

/-- The site of a comparison, with forced crossings outside the triangle. -/
def siteAt (p : ℕ) (s : Bool) (t : ℕ) : Option (Site p) :=
  let c := decide (p*p ≤ t)
  let i := cell p t % p
  let j := cell p t / p
  if h : t < length p ∧ i < p ∧ j < p ∧ i + c.toNat ≤ j then
    some (lineSite s ⟨(c, ⟨i,h.2.1⟩, ⟨j,h.2.2.1⟩), h.2.2.2⟩)
  else none

/-- The row-major index is less than the area of the square. -/
theorem cell_bound (x : LSite p) : x.src.val + p * x.tgt.val < p*p := by
  have := Nat.mul_le_mul_left p x.tgt.isLt
  rw [Nat.mul_succ] at this
  omega

/-- Every actual site has a time before the end of its word. -/
theorem time_lt (x : LSite p) : time x < length p := by
  have h := cell_bound x
  simp only [time, length]
  split <;> omega

/-- Reading the time of a site recovers its colour and both coordinates. -/
theorem siteAt_time (x : Site p) : siteAt p (side x) (time (localSite x)) = some x := by
  have aux (s : Bool) (u : LSite p) : siteAt p s (time u) = some (lineSite s u) := by
    have hp : 0 < p := Nat.zero_lt_of_lt u.src.isLt
    have h := cell_bound u
    have h₁ : cell p (time u) = u.src.val + p * u.tgt.val := by
      simp only [cell, time, length]
      split_ifs <;> omega
    have h₂ : decide (p*p ≤ time u) = u.col := by
      simp only [time, length]
      by_cases e : u.col = true <;> simp [e] <;> omega
    have h₃ := time_lt u
    unfold siteAt
    simp only [h₁, h₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.src.isLt,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt u.src.isLt, zero_add]
    rw [dite_eq_left ⟨h₃, u.src.isLt, u.tgt.isLt, u.2⟩]
    rfl
  cases x with
  | inl x => exact aux false x
  | inr x => exact aux true x

/-- A successful lookup selects only the site on that line at that time. -/
theorem of_siteAt {s : Bool} {t : ℕ} {x : Site p} (h : siteAt p s t = some x) :
    side x = s ∧ time (localSite x) = t := by
  simp only [siteAt] at h
  split at h
  next ht =>
    have h₁ := Nat.mod_add_div (cell p t) p
    have h₂ : (if decide (p*p ≤ t) then
        length p - 1 - (cell p t % p + p * (cell p t / p))
        else cell p t % p + p * (cell p t / p)) = t := by
      rw [h₁]
      simp only [cell, length, decide_eq_true_eq]
      unfold length at ht
      split_ifs <;> omega
    obtain rfl := Option.some.inj h
    cases s <;> exact ⟨rfl, h₂⟩
  next => contradiction

/-- Both positions at any comparison are in the list of size `2p`. -/
theorem lower_bound {t : ℕ} (h : t < length p) : lower p t + 1 < 2*p := by
  have hc : cell p t < p*p := by
    unfold length at h
    unfold cell length
    split <;> omega
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro e; simp [e] at hc)
  have hi := Nat.mod_lt (cell p t) hp
  have hj := (Nat.div_lt_iff_lt_mul hp).mpr hc
  simp only [lower]
  generalize cell p t % p = i at *
  generalize cell p t / p = j at *
  split <;> omega

/-- A state records the line, the time within that line, and the current position. -/
abbrev State := Bool × ℕ × ℕ

/-- The state just before the comparison at input `c` of `x`. -/
def port (x : Site p) (c : Bool) : State :=
  let t := time (localSite x)
  (side x, t, lower p t + c.toNat)

/-- The input at a state. Away from the two positions of an actual site the
transition of the tour is forced. -/
def input (p : ℕ) (z : State) : Option (Site p × Bool) :=
  let k := lower p z.2.1
  (siteAt p z.1 z.2.1).bind fun x =>
    if z.2.2 = k then some (x,false) else
    if z.2.2 = k+1 then some (x,true) else none

/-- A site input is read at exactly its specified state. -/
theorem input_iff {z : State} {x : Site p} {c : Bool} :
    input p z = some (x,c) ↔ z = port x c := by
  constructor
  · obtain ⟨s,t,l⟩ := z
    simp only [input]
    cases h : siteAt p s t with
    | none => simp
    | some y =>
      obtain ⟨hs,ht⟩ := of_siteAt h
      simp only [Option.bind_some]
      split_ifs with h₀ h₁
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp [port, hs, ht, h₀]
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp [port, hs, ht, h₁]
      · simp
  · rintro rfl
    cases c <;> simp [input, port, siteAt_time]

/-- The initial blank. When the first block is empty the tour starts on
the second line, including when `a=b=0`. -/
def firstBlank (a : ℕ) : Bool × ℕ := (decide (a = 0), 0)

/-- Successor in the cyclic list of blanks of §3. Its six blocks are the
first `a` on line zero, the first `b` on line one, the two extra blanks
in reverse line order, and the remaining blanks in line order. -/
def nextBlank (a b : ℕ) (s : Bool) (i : ℕ) : Bool × ℕ :=
  let p := a+b+1
  if s then
    if i < b then (true,i+1)
    else if i = b then (false,a)
    else if i+1 < p then (true,i+1) else firstBlank a
  else if i < a then
    if i+1 < a then (false,i+1) else (true,0)
  else if i+1 < p then (false,i+1)
  else if b+1 < p then (true,b+1) else firstBlank a

/-- A physical output enters the opposite line. A fixed blank returns to
the successor of its own start. An extra blank returns to the successor
of the extra start of the opposite line. -/
def connect (a b : ℕ) (s : Bool) (f : ℕ) : Bool × ℕ :=
  let p := a+b+1
  if f < p then (!s,p+f) else
    if f-p = (if s then b else a) then nextBlank a b (!s) (if s then a else b)
    else nextBlank a b s (f-p)

/-- The state at entry to a joined word. -/
def startAt (w : Bool × ℕ) : State := (w.1,0,w.2)

/-- The circular tour. At every non-site the swap is compulsory. The extra
time at the end of each word performs the fixed connection. -/
def grid (a b : ℕ) : Machine (Site (a+b+1)) State :=
  let p := a+b+1
  { start := startAt (firstBlank a)
    input := input p
    exit := fun x c => (side x, time (localSite x) + 1,
      lower p (time (localSite x)) + c.toNat)
    forced := fun z =>
      if z.2.1 < length p then
        let k := lower p z.2.1
        (z.1, z.2.1+1, Equiv.swap k (k+1) z.2.2)
      else startAt (connect a b z.1 z.2.2) }

/-- One step on positions is a permutation even for an arbitrary set of sites. -/
def move (F : Finset (Site p)) (s : Bool) (t : ℕ) : Equiv.Perm ℕ :=
  let k := lower p t
  match siteAt p s t with
  | some x => if x ∈ F then Equiv.refl _ else Equiv.swap k (k+1)
  | none => Equiv.swap k (k+1)

/-- The position at time `t` of an entry of a joined word. -/
def pos (F : Finset (Site p)) (s : Bool) : ℕ → Equiv.Perm ℕ
  | 0 => Equiv.refl _
  | t+1 => (pos F s t).trans (move F s t)

/-- The comparison rule on a line agrees with the step in the full tour. -/
theorem step_grid (F : Finset (Site (a+b+1))) (s : Bool) {t : ℕ}
    (ht : t < length (a+b+1)) (l : ℕ) :
    (grid a b).step F (s,t,l) = (s,t+1,move F s t l) := by
  simp only [Machine.step, grid, input, move, ht, ite_true]
  cases h : siteAt (a+b+1) s t with
  | none => rfl
  | some x =>
    obtain ⟨hs,he⟩ := of_siteAt h
    simp only [Option.bind_some]
    split_ifs with h₀ h₁ h₂ <;>
      simp_all [Machine.bit, Equiv.swap_apply_def]
/-- Every comparison fixes positions outside the word. -/
theorem move_fixed (F : Finset (Site p)) (s : Bool) {t l : ℕ} (h : t < length p)
    (hl : 2*p ≤ l) : move F s t l = l := by
  have hb := lower_bound h
  have hs : Equiv.swap (lower p t) (lower p t + 1) l = l :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [move]
  split
  · split
    · rfl
    · exact hs
  · exact hs

/-- The initial entry at a position in a word is one of the `2p` entries. -/
theorem entry_lt (F : Finset (Site p)) (s : Bool) {t l : ℕ} (h : t ≤ length p)
    (hl : l < 2*p) : (pos F s t).symm l < 2*p := by
  have fixed (m : ℕ) (hm : 2*p ≤ m) : pos F s t m = m := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change move F s t (pos F s t m) = m
      rw [ih (by omega), move_fixed _ _ (by omega) hm]
  by_contra! he
  have := fixed _ he
  rw [Equiv.apply_symm_apply] at this
  omega

/-- Running an entry up to the end of its grid word agrees with the
position permutation. -/
theorem follow (F : Finset (Site (a+b+1))) (s : Bool) (e : ℕ) {t : ℕ}
    (ht : t ≤ length (a+b+1)) :
    ((grid a b).step F)^[t] (startAt (s,e)) = (s,t,pos F s t e) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), step_grid _ _ ht]
    rfl

/-- Reading an entire word from one slot and taking the prescribed connection
to the next slot. -/
def nextSlot (a b : ℕ) (F : Finset (Site (a+b+1))) (w : Bool × ℕ) : Bool × ℕ :=
  connect a b w.1 (pos F w.1 (length (a+b+1)) w.2)

/-- The list of slots visited by the tour. -/
def slot (a b : ℕ) (F : Finset (Site (a+b+1))) (m : ℕ) : Bool × ℕ :=
  (nextSlot a b F)^[m] (firstBlank a)

/-- The state after any number of whole words is the corresponding slot. -/
theorem run_words (F : Finset (Site (a+b+1))) (n : ℕ) :
    (grid a b).run F ((length (a+b+1)+1)*n) = startAt (slot a b F n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (_ * n), Machine.run, Function.iterate_add_apply]
    unfold Machine.run at ih
    rw [ih, Function.iterate_succ_apply']
    change (grid a b).step F (((grid a b).step F)^[length (a+b+1)]
      (startAt ((slot a b F n).1, (slot a b F n).2))) = _
    rw [follow _ _ _ le_rfl]
    have hs (s : Bool) : siteAt (a+b+1) s (length (a+b+1)) = none := by
      simp [siteAt]
    have es : slot a b F (n+1) = nextSlot a b F (slot a b F n) :=
      Function.iterate_succ_apply' _ _ _
    rw [es]
    simp [Machine.step, grid, input, hs, nextSlot]

/-- The entry that visits a given site input on the corresponding line. -/
def entry (F : Finset (Site p)) (x : Site p) (c : Bool) : ℕ :=
  (pos F (side x) (time (localSite x))).symm (port x c).2.2

/-- The two entries of a comparison lie in the slot range. -/
theorem entry_bound (F : Finset (Site p)) (x : Site p) (c : Bool) :
    entry F x c < 2*p := by
  apply entry_lt _ _ (time_lt _).le
  have h := lower_bound (time_lt (localSite x))
  cases c <;> simp [port] <;> omega

/-- The input is visited at time `t` of word `n` exactly when both the time and
the slot agree with its coordinates. -/
theorem visit_iff (F : Finset (Site (a+b+1))) (n : ℕ) {t : ℕ}
    (ht : t ≤ length (a+b+1)) (x : Site (a+b+1)) (c : Bool) :
    (grid a b).visit F (t + (length (a+b+1)+1)*n) = some (x,c) ↔
      t = time (localSite x) ∧ slot a b F n = (side x, entry F x c) := by
  change input (a+b+1) ((grid a b).run F _) = _ ↔ _
  rw [input_iff, Machine.run, Function.iterate_add_apply]
  have hr := run_words F n
  unfold Machine.run at hr
  rw [hr]
  generalize slot a b F n = w
  obtain ⟨s,l⟩ := w
  rw [follow F s l ht]
  simp only [port, entry, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,he⟩
    exact ⟨rfl, rfl, (Equiv.eq_symm_apply _).mpr he⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,Equiv.apply_symm_apply _ _⟩

/-- The slot assertion in §3. Only the list of final positions is needed
to check this condition, independently of intermediate comparisons. -/
def SlotCircuit (a b : ℕ) (F : Finset (Site (a+b+1))) : Prop :=
  slot a b F (4*(a+b+1)) = firstBlank a ∧
  ∀ s e, e < 2*(a+b+1) → ∃! n : ℕ, n < 4*(a+b+1) ∧ slot a b F n = (s,e)

/-- **Completeness of the tour from its slots.** Each input is visited exactly
once if the final positions make the slots into a single circuit. -/
theorem complete_of_slotCircuit {F : Finset (Site (a+b+1))} (hc : SlotCircuit a b F) :
    (grid a b).Complete F := by
  let d := length (a+b+1)+1
  let n := 4*(a+b+1)
  have hd : 0 < d := Nat.succ_pos _
  refine ⟨d*n, ?_, ?_⟩
  · rw [run_words, hc.1]
    rfl
  intro x c
  let t := time (localSite x)
  have ht : t < d := Nat.lt_succ_of_lt (time_lt _)
  obtain ⟨m, ⟨hm, he⟩, hu⟩ := hc.2 (side x) _ (entry_bound F x c)
  refine ⟨t+d*m, ⟨?_, (visit_iff F m (Nat.le_of_lt_succ ht) x c).mpr ⟨rfl,he⟩⟩, ?_⟩
  · have hle := Nat.mul_le_mul_left d (show m+1 ≤ n from hm)
    rw [Nat.mul_succ] at hle
    omega
  · rintro k ⟨hk, hv⟩
    have hk' : k / d < n := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.mul_comm])
    have hmod := Nat.mod_lt k hd
    rw [← Nat.mod_add_div k d] at hv
    obtain ⟨ht', he'⟩ := (visit_iff F _ (Nat.le_of_lt_succ hmod) x c).mp hv
    have hm' := hu _ ⟨hk',he'⟩
    exact (Nat.mod_add_div k d).symm.trans (congrArg₂ (· + ·) ht' (congrArg (d * ·) hm'))
/-- Two distinct sites on one line cannot have the same time. -/
theorem time_ne {x y : Site p} (hne : x ≠ y) (hs : side x = side y) :
    time (localSite x) ≠ time (localSite y) := by
  intro he
  have h := siteAt_time x
  rw [hs, he, siteAt_time] at h
  exact hne (Option.some.inj h.symm)

/-- Following an entry from its start reaches the input corresponding to it. -/
theorem follow_entry (F : Finset (Site (a+b+1))) (x : Site (a+b+1)) (c : Bool) :
    ((grid a b).step F)^[time (localSite x)] (startAt (side x, entry F x c)) =
      port x c := by
  rw [follow _ _ _ (time_lt _).le]
  simp [port, entry]

/-- In a ridge word, two comparisons of the same entry in increasing time
order are joined by the part of that entry's path between them. -/
theorem leadsTo_of_entry {R : Finset (Site (a+b+1))} {x y : Site (a+b+1)}
    {c d : Bool} (hx : x ∉ R) (hs : side x = side y)
    (ht : time (localSite x) < time (localSite y)) (he : entry R x c = entry R y d) :
    (grid a b).LeadsTo R x c y d := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
  have h := follow_entry R y d
  rw [hk, Nat.add_comm _ k, Function.iterate_add_apply, ← hs, ← he,
    Function.iterate_succ_apply', follow_entry] at h
  have step : (grid a b).step R (port x c) = (grid a b).exit x (!c) := by
    have w : (grid a b).input (port x c) = some (x,c) := input_iff.mpr rfl
    simp [Machine.step, w, Machine.bit, hx]
  rw [step] at h
  exact ⟨k, input_iff.mpr h⟩

/-- **Shared ridge signs from one common entry**, §3, Theorem 2.
For two distinct repairs of a ridge it suffices to find a common entry at
opposite positions in the two comparisons in the ridge word. -/
theorem opposite_signs_of_entry {F G : Finset (Site (a+b+1))} {x y : Site (a+b+1)}
    (hf : SlotCircuit a b F) (hg : SlotCircuit a b G) (hx : x ∈ F) (hy : y ∈ G)
    (hr : F.erase x = G.erase y) (hne : x ≠ y) (hs : side x = side y)
    (h : ∃ c, entry (F.erase x) x c = entry (F.erase x) y (!c)) :
    (grid a b).Negative F x ↔ ¬ (grid a b).Negative G y := by
  apply Machine.opposite_signs (complete_of_slotCircuit hf) (complete_of_slotCircuit hg) hx hy hr
  obtain ⟨c,hc⟩ := h
  refine ⟨c, ?_⟩
  rcases lt_or_gt_of_ne (time_ne hne hs) with lt | gt
  · exact .inl (leadsTo_of_entry (notMem_erase _ _) hs lt hc)
  · exact .inr (leadsTo_of_entry (by rw [hr]; exact notMem_erase _ _) hs.symm gt hc.symm)

end SymFun.HookRibbon.Circular.Tours
