import StanleyConj.MacdonaldWallFactors

/-!
# The two-column walk in the wall restriction

For *Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §4, (13), retain the unnormalized
interaction from `MacdonaldFlow.shiftCoeff`. When the walk crosses a marked
level, its interaction supplies the ratio of the two linear factors there.
A crossing in the opposite direction returns that ratio to the residual
weight. Truncating to the marked interval gives the cleared version of the
walk without dividing by a required factor.
-/

noncomputable section

open Finset SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

open Side

/-- The interaction between a selected node x and an omitted node y. -/
def interaction (x y : QQt) := (y - beta * x) / (y - x)

/-- Removing a common nonzero scale preserves the interaction, including
at coincident nodes under the field convention for division by zero. -/
theorem interaction_scale {c : QQt} (hc : c ≠ 0) (x y : QQt) :
    interaction (c * x) (c * y) = interaction x y := by
  unfold interaction
  rw [mul_left_comm beta, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc]

/-- On the upper wall the shift coefficient contributes β as well as
the ratio. On the lower wall it contributes the ratio alone. -/
def multiplier : Side → QQt
  | upper => beta
  | lower => 1

/-- Interaction in the direction of an increasing number of marked levels. -/
def forward (side : Side) (x y : QQt) :=
  match side with
  | upper => interaction x y
  | lower => interaction y x

/-- Compute the ratio at the marked level after rescaling the pivot. -/
theorem forward_target (side : Side) (h : ℕ) (v : QQt) :
    forward side (target side) (u ^ h * v) = multiplier side * ratio side h v := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  have he (t : QQt) : beta * (1 - t / beta) = beta - t := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hb]
  cases side with
  | upper =>
    simp only [forward, target, interaction, multiplier, ratio, forced, other, mul_one]
    rw [← mul_div_assoc, he, ← neg_div_neg_eq, neg_sub, neg_sub]
  | lower =>
    simp only [forward, target, interaction, multiplier, ratio, forced, other, one_mul]
    rw [← mul_div_mul_left (1 - u ^ h * v) (1 - u ^ h * v / beta) hb, he, mul_sub, mul_one]

/-- At a crossing, rescale the shifted pivot to its wall value.
The equality p + a = h + k says the two shifted nodes meet level h. -/
theorem forward_at_wall {side : Side} {p h k a : ℕ} {x y Z : QQt}
    (hw : u ^ p * (Z * x) = target side) (he : p + a = h + k) :
    forward side (u ^ k * x) (u ^ a * y) = multiplier side * ratio side h (Z * y) := by
  have hu : u ≠ 0 := inv_ne_zero macT_ne_zero
  have ht : target side ≠ 0 := by
    cases side
    · exact one_ne_zero
    · exact div_ne_zero macQ_ne_zero macT_ne_zero
  have hc : u ^ p * Z ≠ 0 := by
    intro hc
    apply ht
    rw [← hw, ← mul_assoc, hc, zero_mul]
  have hx : u ^ p * Z * (u ^ k * x) = u ^ k * target side := by rw [← hw]; ac_rfl
  have hy : u ^ p * Z * (u ^ a * y) = u ^ k * (u ^ h * (Z * y)) := by
    calc
      _ = u ^ (p + a) * (Z * y) := by rw [pow_add]; ac_rfl
      _ = _ := by rw [he, pow_add]; ac_rfl
  have scale (c : QQt) (hne : c ≠ 0) (r t : QQt) :
      forward side (c * r) (c * t) = forward side r t := by
    cases side <;> simp only [forward, interaction_scale hne]
  rw [← scale _ hc, hx, hy, scale _ (pow_ne_zero _ hu), forward_target]

variable {n : ℕ}

/-- Pair contribution to one operator step. There is an interaction
precisely when one of the two columns is selected. -/
def pair (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) (j l : Fin n) : QQt :=
  let x := u ^ a j * X j
  let y := u ^ a l * X l
  if j ∈ I then (if l ∈ I then 1 else interaction x y)
  else (if l ∈ I then interaction y x else 1)

/-- A new marked level is crossed during this step. -/
def gains (side : Side) (p h k b k' b' : ℕ) : Prop :=
  marked side p h ∧ ¬ crossed side p h k b ∧ crossed side p h k' b'

instance (side : Side) (p h k b k' b' : ℕ) : Decidable (gains side p h k b k' b') := by
  unfold gains
  infer_instance

/-- If the walk gains a level, only the appropriate column moved and the
shifted counts determine the level uniquely. -/
theorem gain_eq {side : Side} {p h : ℕ} {a : Fin n → ℕ} {I : Finset (Fin n)} {j l : Fin n}
    (hg : gains side p h (a j) (a l) (advance a I j) (advance a I l)) :
    p + a l = h + a j ∧
      (match side with
       | upper => j ∈ I ∧ l ∉ I
       | lower => l ∈ I ∧ j ∉ I) := by
  obtain ⟨_, hbefore, hafter⟩ := hg
  cases side <;> by_cases hj : j ∈ I <;> by_cases hl : l ∈ I <;>
    simp only [advance, crossed, hj, hl, ite_true, ite_false] at hbefore hafter <;>
    simp [hj, hl] <;> omega

/-- Value returned to the residual product on a backwards crossing. -/
def returned (side : Side) (p h k b k' b' : ℕ) (v : QQt) : QQt :=
  if crossed side p h k' b' then 1 else credit side p h k b v

/-- The residual pair factor removes the new ratio or returns the old
one when stepping back. No division by a forced wall factor occurs. -/
def pairRest (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (a : Fin n → ℕ) (I : Finset (Fin n)) (j l : Fin n) : QQt :=
  if ∃ h ∈ range s, gains side p h (a j) (a l) (advance a I j) (advance a I l)
  then multiplier side
  else pair X a I j l * ∏ h ∈ range s,
    returned side p h (a j) (a l) (advance a I j) (advance a I l) (Z * X l)

/-- Moving forward changes just the level where the two counts meet. -/
theorem balance_gain {side : Side} {s p h : ℕ} {a : Fin n → ℕ} {I : Finset (Fin n)}
    {j l : Fin n} (v : QQt) (hs : h ∈ range s)
    (hg : gains side p h (a j) (a l) (advance a I j) (advance a I l)) :
    balance side s p (advance a I j) (advance a I l) v =
      balance side s p (a j) (a l) v * ratio side h v := by
  obtain ⟨he, hmove⟩ := gain_eq hg
  unfold balance
  rw [← prod_erase_mul _ _ hs, ← prod_erase_mul (range s)
    (fun r => credit side p r (a j) (a l) v) hs]
  have h0 : credit side p h (a j) (a l) v = 1 := ite_eq_right (fun e => hg.2.1 e.2)
  have h1 : credit side p h (advance a I j) (advance a I l) v = ratio side h v :=
    ite_eq_left ⟨hg.1, hg.2.2⟩
  rw [h0, h1, mul_one]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  have hne := (mem_erase.mp hr).1
  have hiff : crossed side p r (advance a I j) (advance a I l) ↔
      crossed side p r (a j) (a l) := by
    cases side <;> simp only at hmove
    · simp only [crossed, advance, ite_eq_left hmove.1, ite_eq_right hmove.2]
      omega
    · simp only [crossed, advance, ite_eq_left hmove.1, ite_eq_right hmove.2]
      omega
  simp only [credit, hiff]

/-- Multiplying the pair coefficient by the old balance and extracting
the new one leaves the explicit residual coefficient of this step. -/
theorem pair_transfer {side : Side} {X : Fin n → QQt} {Z : QQt} {p : ℕ} {j : Fin n}
    (hw : u ^ p * (Z * X j) = target side) (s : ℕ) (a : Fin n → ℕ)
    (I : Finset (Fin n)) (l : Fin n) :
    balance side s p (a j) (a l) (Z * X l) * pair X a I j l =
      pairRest side s p X Z a I j l *
        balance side s p (advance a I j) (advance a I l) (Z * X l) := by
  unfold pairRest
  split_ifs with hf
  · obtain ⟨h, hs, hg⟩ := hf
    obtain ⟨he, hmove⟩ := gain_eq hg
    have hi : pair X a I j l = multiplier side * ratio side h (Z * X l) := by
      rw [← forward_at_wall hw he]
      cases side <;> simp only at hmove <;> simp [pair, forward, hmove.1, hmove.2]
    rw [hi, balance_gain _ hs hg]
    ac_rfl
  · rw [mul_assoc, mul_comm _ (pair X a I j l)]
    congr 1
    unfold balance
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun h hh => ?_
    by_cases hb : crossed side p h (advance a I j) (advance a I l)
    · by_cases hm : marked side p h
      · have ho : crossed side p h (a j) (a l) := by
          by_contra hneg
          exact hf ⟨h, hh, hm, hneg, hb⟩
        simp [returned, credit, hm, ho, hb]
      · simp [returned, credit, hm]
    · simp [returned, credit, hb]

/-- Part of a shift coefficient from the deleted board. Retain the
original β power so the step has the normalization of `shiftCoeff`. -/
def deletedStep (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  beta ^ I.card.choose 2 *
    ∏ l ∈ I.erase j, ∏ r ∈ (Iᶜ : Finset (Fin n)).erase j, interaction (u ^ a l * X l) (u ^ a r * X r)

/-- Isolate exactly the interactions involving the pivot. -/
theorem split_step (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :
    shiftCoeff X a I = deletedStep X a I j * ∏ l ∈ univ.erase j, pair X a I j l := by
  let g := fun l r => interaction (u ^ a l * X l) (u ^ a r * X r)
  change beta ^ I.card.choose 2 * (∏ l ∈ I, ∏ r ∈ Iᶜ, g l r) =
    (beta ^ I.card.choose 2 * ∏ l ∈ I.erase j, ∏ r ∈ (Iᶜ : Finset (Fin n)).erase j, g l r) * _
  rw [mul_assoc]
  congr 1
  by_cases hj : j ∈ I
  · have hpair : (∏ l ∈ univ.erase j, pair X a I j l) = ∏ l ∈ Iᶜ, g j l := by
      have he : (univ.erase j).filter (fun l => l ∉ I) = Iᶜ := by
        ext l
        simp only [mem_filter, mem_erase, mem_univ, mem_compl]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨fun hlj => h (hlj.symm ▸ hj), trivial⟩, h⟩
      rw [← he, prod_filter]
      apply prod_congr rfl
      intro l _
      by_cases hl : l ∈ I <;> simp [pair, hj, hl, g]
    rw [hpair, erase_eq_of_notMem (show j ∉ Iᶜ by simp [hj]), prod_erase_mul _ _ hj]
  · have hpair : (∏ l ∈ univ.erase j, pair X a I j l) = ∏ l ∈ I, g l j := by
      have he : (univ.erase j).filter (fun l => l ∈ I) = I := by
        ext l
        simp only [mem_filter, mem_erase, mem_univ]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨fun hlj => hj (hlj ▸ h), trivial⟩, h⟩
      conv_rhs => lhs; rw [← he]
      rw [prod_filter]
      apply prod_congr rfl
      intro l _
      simp [pair, hj, g]
    rw [hpair, erase_eq_of_notMem hj, ← prod_mul_distrib]
    exact prod_congr rfl fun l _ => (prod_erase_mul Iᶜ (g l) (mem_compl.mpr hj)).symm

/-- The factor of one residual shift. Remove the pivot column j from
the elementary shift, then multiply by the remaining interaction
`pairRest` of j with every other column. Whether I contains j
determines the pivot increment. The walk for column l is determined
by the difference of its shift count and the pivot count. -/
def residualStep (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  deletedStep X a I j * ∏ l ∈ univ.erase j, pairRest side s p X Z a I j l

/-- The one-step change of potential for all columns simultaneously. -/
theorem step_transfer {side : Side} {X : Fin n → QQt} {Z : QQt} {p : ℕ} {j : Fin n}
    (hw : u ^ p * (Z * X j) = target side) (s : ℕ) (a : Fin n → ℕ)
    (I : Finset (Fin n)) :
    potential side s p X Z j a * shiftCoeff X a I =
      residualStep side s p X Z a I j * potential side s p X Z j (advance a I) := by
  rw [split_step X a I j, mul_left_comm, residualStep, mul_assoc]
  congr 1
  unfold potential
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun l _ => pair_transfer hw s a I l

end MacdonaldFlow.Wall
