import StanleyConj.HookRibbonToursGrid

/-!
# Comparing the two forward grids at the join

We prove the reversal rule of `bdd_circular_ridges.md`, §3, at `52e4bc7`
(Codex's notes, unpublished). For both colours the forward grid uses
the actual swaps of GPT Astra 6.3, `mixed_hook_tours.md`, §1 at `6a9e64d`
(unpublished). This calculation is valid for every support. It uses no
reducedness hypothesis and no identification with the decreasing sort.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p : ℕ}

/-- Time of a square cell in its joined word, given the colour and the
time in the forward grid of that colour. -/
def joinedTime (p : ℕ) (c : Bool) (t : ℕ) :=
  if c then length p - 1 - t else t

/-- A contact of colour `c` at forward time `t`. -/
def contactAt (S : Finset (LSite p)) (c : Bool) (t : ℕ) : Bool :=
  decide (∃ x ∈ S, x.col = c ∧ x.src.val + p * x.tgt.val = t)

/-- In both forward grids the compared positions are the same. -/
def forwardMove (S : Finset (LSite p)) (c : Bool) (t : ℕ) : Equiv.Perm ℕ :=
  if contactAt S c t then Equiv.refl _ else Equiv.swap (lower p t) (lower p t+1)

/-- Position of an entry after the first `t` comparisons of a forward grid. -/
def forward (S : Finset (LSite p)) (c : Bool) : ℕ → Equiv.Perm ℕ
  | 0 => Equiv.refl _
  | t+1 => (forward S c t).trans (forwardMove S c t)

/-- Reading a physical site in the joined grid is equivalent to reading
its own colour at its own forward time. -/
theorem contact_iff (S : Finset (LSite p)) (c : Bool) {t : ℕ} (ht : t < p*p) :
    contactAt S c t = true ↔ ∃ x ∈ S.disjSum S,
      siteAt p false (joinedTime p c t) = some x := by
  rw [contactAt,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,hc,he⟩
    refine ⟨.inl x,by simp [hx],?_⟩
    have e : joinedTime p c t = time x := by rw [← hc,← he]; rfl
    rw [e]
    exact siteAt_time (Sum.inl x)
  · rintro ⟨x,hx,he⟩
    obtain ⟨hs,eq⟩ := of_siteAt he
    cases x with
    | inr x => contradiction
    | inl x =>
      refine ⟨x,by simpa using hx,?_⟩
      change time x = joinedTime p c t at eq
      have hb := cell_bound x
      simp only [time,joinedTime,length] at eq
      cases c <;> by_cases hc : x.col = true <;> simp [hc] at eq ⊢ <;> omega

/-- The joined step is the forward decision at the corresponding site
with the positions numbered in the joined order. -/
theorem move_eq_forward_decision (S : Finset (LSite p)) (c : Bool) {t : ℕ}
    (ht : t < p*p) :
    move (S.disjSum S) false (joinedTime p c t) =
      if contactAt S c t then Equiv.refl _ else
        Equiv.swap (lower p (joinedTime p c t)) (lower p (joinedTime p c t)+1) := by
  have e := contact_iff S c ht
  simp only [move]
  cases he : siteAt p false (joinedTime p c t) <;> simp [he] at e <;> simp [e]

/-- On the first grid the position permutations agree at all times. -/
theorem forward_first (S : Finset (LSite p)) {t : ℕ} (h : t ≤ p*p) :
    pos (S.disjSum S) false t = forward S false t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pos,forward,ih (by omega)]
    exact congrArg (Equiv.trans (forward S false t)) (move_eq_forward_decision S false h)

/-- In the second grid both positions of the comparison are reflected. -/
theorem lower_reflect {t : ℕ} (h : t < p*p) :
    lower p (joinedTime p true t) + lower p t + 2 = 2*p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  have hi := Nat.mod_lt t hp
  have hj := (Nat.div_lt_iff_lt_mul hp).mpr h
  have ht : ¬ joinedTime p true t < p*p := by simp [joinedTime,length]; omega
  have hc : cell p (joinedTime p true t) = t := by
    rw [cell,ite_eq_right ht]
    simp [joinedTime,length]
    omega
  simp only [lower,hc,ite_eq_right ht,ite_eq_left h,show cell p t = t by simp [cell,h]]
  generalize t % p = i at *
  generalize t / p = j at *
  omega

/-- The reflected input of a crossing is the reflected output of
the opposite traversal. -/
theorem swap_reflect {k l x y : ℕ} (hk : k+l+2 = 2*p) (he : x+y+1 = 2*p) :
    Equiv.swap k (k+1) x + Equiv.swap l (l+1) y + 1 = 2*p := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- From complementary terminal positions one can follow the second
grid forward while traversing the joined word backwards. -/
theorem forward_second (S : Finset (LSite p)) (e f : ℕ)
    (h : pos (S.disjSum S) false (length p) e + f + 1 = 2*p)
    {t : ℕ} (ht : t ≤ p*p) :
    pos (S.disjSum S) false (length p - t) e + forward S true t f + 1 = 2*p := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have ih' := ih (by omega)
    let k := joinedTime p true t
    have ek : length p - t = k + 1 := by simp [k,joinedTime,length]; omega
    have ek' : length p - (t+1) = k := by simp [k,joinedTime]; omega
    rw [ek, pos, Equiv.trans_apply] at ih'
    rw [ek', forward, Equiv.trans_apply,forwardMove]
    unfold k at ih' ⊢
    rw [move_eq_forward_decision S true ht] at ih'
    cases hcon : contactAt S true t
    · rw [hcon] at ih'
      have he := swap_reflect (lower_reflect ht) ih'
      simpa using he
    · rw [hcon] at ih'
      exact ih'

/-- Every actual joined exit remains within the `2p` positions. -/
theorem pos_lt (F : Finset (Site p)) (s : Bool) {t e : ℕ} (ht : t ≤ length p)
    (he : e < 2*p) : pos F s t e < 2*p := by
  induction t with
  | zero => exact he
  | succ t ih =>
    rw [pos,Equiv.trans_apply]
    by_contra! h
    have eq := move_fixed F s (Nat.lt_of_succ_le ht) h
    have e' := (move F s t).injective eq
    rw [e'] at h
    exact h.not_gt (ih (by omega))

/-- **Grid exit test.** The joined path from A entry `e` ends at the
reversal of B entry `f` if and only if the two forward exits have
complementary indices at the join. -/
theorem join_iff (S : Finset (LSite p)) {e : ℕ} (he : e < 2*p) (f : ℕ) :
    pos (S.disjSum S) false (length p) e + f + 1 = 2*p ↔
      forward S false (p*p) e + forward S true (p*p) f + 1 = 2*p := by
  have along (g : ℕ) (hg : pos (S.disjSum S) false (length p) e + g + 1 = 2*p) :
      forward S false (p*p) e + forward S true (p*p) g + 1 = 2*p := by
    have h := forward_second S e g hg (le_refl _)
    rw [show length p - p*p = p*p by unfold length; omega,forward_first S (le_refl _)] at h
    exact h
  refine ⟨along f,?_⟩
  intro eq
  let g := 2*p - 1 - pos (S.disjSum S) false (length p) e
  have hb := pos_lt (S.disjSum S) false (le_refl _) he
  have hg := along g (by unfold g; omega)
  have ef : f = g := (forward S true (p*p)).injective (by omega)
  rw [ef]
  unfold g
  omega

end SymFun.HookRibbon.Circular.Tours
