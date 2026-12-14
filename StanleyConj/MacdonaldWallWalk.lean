import StanleyConj.MacdonaldWallFactors

/-!
# The change of the walk potential at one operator step

This module is the second of three steps in the proof of
`MacdonaldFlow.Wall.numerator_factorization`. It uses the walls, marked levels, walks, forced
factors F_h, other factors O_h and potential Θ of `MacdonaldWallFactors`, at a pivot box (i, j)
and level p.

**One operator step.** A step of degree d selects a set I of d source columns. With the
shifted nodes y_l := u^{a_l} X_l of a shift vector a, its coefficient is the shift coefficient
(`MacdonaldFlow.shiftCoeff X a I`)

  c_I(a) := β^{C(|I|, 2)} ∏_{l ∈ I} ∏_{r ∉ I} ι(y_l, y_r),

where ι(x, y) := (y − βx)/(y − x) (`MacdonaldFlow.Wall.interaction x y`) is the interaction of a
selected node x with an omitted node y. The step then replaces a by the shift vector a + 1_I,
which adds one at each column of I (`MacdonaldFlow.advance a I`).

**Main result.** `MacdonaldFlow.Wall.step_transfer`: if u^p Zᵢ Xⱼ equals 1 (upper wall) or β
(lower wall), then for every shift vector a and every step I,

  Θ(a) c_I(a) = c'_I(a) Θ(a + 1_I).

The residual step coefficient c'_I(a) (`MacdonaldFlow.Wall.residualStep`) is the deleted shift
coefficient, the shift coefficient on the board with column j deleted and with the original
power of β, times one residual pair factor ρ_l(a, I) (`MacdonaldFlow.Wall.pairRest`) for each
column l ≠ j. The factor ρ_l(a, I) is β on the upper wall and 1 on the lower wall if the step
moves the walk of l across a new marked level. Otherwise it is the interaction of j and l in
this step times the quotients F_h/O_h of the marked levels h that the walk crosses back. No
forced factor is ever divided by.

**The identity at a crossing.** `MacdonaldFlow.Wall.forward_at_wall`: if p + a_l = h + aⱼ,
then the interaction of the shifted pivot node u^{aⱼ} Xⱼ and the shifted node u^{a_l} X_l,
taken in the order given by the wall, equals β times the quotient F_h/O_h at the site (i, l, h)
on the upper wall, and that quotient itself on the lower wall. The interaction therefore
supplies the factor that the potential gains in that step.

**Sources.** The proof of Theorem 5, equation (13), in §4 of the note *Wall factorization on
a single route triangulation*, `bdd_route_walls.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `b0e09dd`). The note uses the normalized walk factors
a_l(r) and b_l(r). Here the unnormalized interaction of the shift coefficient is kept and
only the marked levels are tracked.
-/

noncomputable section

open Finset SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

open Side

/-- The interaction ι(x, y) := (y − βx)/(y − x) of a selected node x with an omitted node y in a
shift coefficient. -/
def interaction (x y : QQt) := (y - beta * x) / (y - x)

/-- Scaling both nodes by the same nonzero c leaves the interaction unchanged. This includes
coincident nodes, where both sides are 0 by the convention x/0 = 0. -/
theorem interaction_scale {c : QQt} (hc : c ≠ 0) (x y : QQt) :
    interaction (c * x) (c * y) = interaction x y := by
  unfold interaction
  rw [mul_left_comm beta, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hc]

/-- The multiplier ε, the scalar by which the interaction at a crossing differs from the quotient
F_h/O_h of the forced factor by the other factor: ε := β on the upper wall and ε := 1 on the
lower wall. -/
def multiplier : Side → QQt
  | upper => beta
  | lower => 1

/-- The oriented interaction ι_±(x, y) of the pivot node x and another node y in the step that
moves the walk across a new marked level. On the upper wall the pivot is selected and y
omitted, giving ι_±(x, y) := ι(x, y). On the lower wall y is selected and the pivot omitted,
giving ι_±(x, y) := ι(y, x). -/
def forward (side : Side) (x y : QQt) :=
  match side with
  | upper => interaction x y
  | lower => interaction y x

/-- With the pivot node at its wall value and the other node at u^h v, the oriented
interaction ι_± equals ε F_h(v)/O_h(v), the multiplier times the quotient of the forced factor by
the other factor at level h and node product v. -/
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

/-- Suppose u^p Z x equals the wall value and p + a = h + k. Then the oriented interaction
satisfies ι_±(u^k x, u^a y) = ε F_h(Z y)/O_h(Z y), with the multiplier ε, the forced factor F_h
and the other factor O_h. The equality p + a = h + k says that the two shifted nodes meet
level h. -/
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

/-- The pair factor ι_{jl}(a, I), the factor of the shift coefficient for the step I that involves
the pivot column j and another column l, at shift vector a. It is ι(y_j, y_l) if j is selected
and l is not, ι(y_l, y_j) if l is selected and j is not, and 1 otherwise, where
y_r := u^{a_r} X_r. -/
def pair (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) (j l : Fin n) : QQt :=
  let x := u ^ a j * X j
  let y := u ^ a l * X l
  if j ∈ I then (if l ∈ I then 1 else interaction x y)
  else (if l ∈ I then interaction y x else 1)

/-- The step from counts (k, b) to (k', b') of the pivot and of column l crosses the marked
level h for the first time: h is marked, not crossed before the step and crossed after it. -/
def gains (side : Side) (p h k b k' b' : ℕ) : Prop :=
  marked side p h ∧ ¬ crossed side p h k b ∧ crossed side p h k' b'

/-- Whether a step crosses a new marked level is decidable. -/
instance (side : Side) (p h k b k' b' : ℕ) : Decidable (gains side p h k b k' b') := by
  unfold gains
  infer_instance

/-- If the step I makes the walk of l cross the marked level h, then p + a_l = h + aⱼ before
the step. On the upper wall j is selected and l is not. On the lower wall l is selected and j
is not. -/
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

/-- The factor at level h returned to the residual coefficient by a step from counts (k, b)
to (k', b'): 1 if h is crossed after the step, and the credit before the step otherwise. It
equals the quotient F_h/O_h exactly when the step crosses back over a marked level. -/
def returned (side : Side) (p h k b k' b' : ℕ) (v : QQt) : QQt :=
  if crossed side p h k' b' then 1 else credit side p h k b v

/-- The residual pair factor ρ_l(a, I) of the step I for the pivot j and a column l ≠ j. If the
step crosses a new marked level h < s, it is β on the upper wall and 1 on the lower wall.
Otherwise it is the pair factor ι_{jl}(a, I) times the returned factors (`returned`) at the
levels h < s. No forced factor is divided by. -/
def pairRest (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (a : Fin n → ℕ) (I : Finset (Fin n)) (j l : Fin n) : QQt :=
  if ∃ h ∈ range s, gains side p h (a j) (a l) (advance a I j) (advance a I l)
  then multiplier side
  else pair X a I j l * ∏ h ∈ range s,
    returned side p h (a j) (a l) (advance a I j) (advance a I l) (Z * X l)

/-- If the step I crosses the marked level h < s, the balance after the step is the balance
before it times the quotient F_h(v)/O_h(v) at level h. No other level changes. -/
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

/-- One step for one pair. If u^p Z Xⱼ equals the wall value, then for every shift vector a,
step I and column l, the balance of l before the step times the pair factor ι_{jl}(a, I)
equals the residual pair factor ρ_l(a, I) times the balance after the step. -/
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

/-- The deleted shift coefficient, the shift coefficient of the step I on the board with the
pivot column j deleted: β^{C(|I|, 2)} times the interactions of the selected columns other than j
with the omitted columns other than j. The power of β is that of the full step, so that
`split_step` holds without a correction. -/
def deletedStep (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  beta ^ I.card.choose 2 *
    ∏ l ∈ I.erase j, ∏ r ∈ (Iᶜ : Finset (Fin n)).erase j, interaction (u ^ a l * X l) (u ^ a r * X r)

/-- The shift coefficient c_I(a) is the deleted shift coefficient times the product of the pair
factors ι_{jl}(a, I) over the columns l ≠ j. -/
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

/-- The residual step coefficient c'_I(a) of the step I at a wall with pivot column j: the deleted
shift coefficient times the product of the residual pair factors ρ_l(a, I) over the columns
l ≠ j. Whether I contains j decides whether the pivot count increases. For each l the factor
depends on the walk of l, the difference of the counts of l and j. -/
def residualStep (side : Side) (s p : ℕ) (X : Fin n → QQt) (Z : QQt)
    (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  deletedStep X a I j * ∏ l ∈ univ.erase j, pairRest side s p X Z a I j l

/-- The change of the potential at one step. If u^p Z Xⱼ equals the wall value, then for every
shift vector a and step I, Θ(a) c_I(a) = c'_I(a) Θ(a + 1_I), where Θ is the potential, c_I the
shift coefficient, c'_I the residual step coefficient and a + 1_I the shift vector after the
step. This is the induction step of `MacdonaldFlow.Wall.shiftSum_transfer`. -/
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
