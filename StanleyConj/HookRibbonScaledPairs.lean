import StanleyConj.HookRibbonScaledNormal

/-!
# Counting lower and upper normals by translating skew edges

For the count in “Counting the lower directions” of
`notes/hook_family/scaled_dilation.md` at `da87d9f` we compute the
difference of the two counts. In increasing content, a horizontal edge
goes right and a vertical edge goes down. Translating both ends of an
ordered pair by one preserves order. Translating one end changes the
count by one per edge. This gives horizontal minus vertical edges.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset UnionCorr UnionCorr.Window

variable {μ lam : YoungDiagram}

/-- An edge in increasing content, expressed by the distributions of its
starting and ending boxes against every function of the content. -/
def Moves (W : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℤ) : Prop :=
  ∀ F : ℤ → ℤ, ∑ c ∈ W, g c * F (ct c) = ∑ c ∈ W, f c * F (ct c + 1)

/-- The horizontal arrow starts at a box with a right neighbour. -/
theorem moves_right (μ lam : YoungDiagram) :
    Moves (skewCells μ lam) (nxt μ lam .x) (prv μ lam .x) := by
  intro F
  simpa [ct, UnionCorr.step, add_sub_right_comm] using
    sum_prv (ν := μ) (lam := lam) .x (fun c => F (ct c))

/-- The vertical arrow starts at a box with a lower neighbour. -/
theorem moves_down (μ lam : YoungDiagram) :
    Moves (skewCells μ lam) (prv μ lam .y) (nxt μ lam .y) := by
  intro F
  have h := sum_prv (ν := μ) (lam := lam) .y (fun c => F (ct c + 1))
  have e (c : ℕ × ℕ) : ct (UnionCorr.step .y c) + 1 = ct c := by
    simp [ct, UnionCorr.step]; ring
  simpa only [zsmul_eq_mul, Int.cast_id, e] using h.symm

/-- The weighted count of strict ordered pairs of boxes. -/
def pairs (W : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℤ) :=
  ∑ x ∈ W, ∑ y ∈ W, if ct x < ct y then f x * g y else 0

variable {W : Finset (ℕ × ℕ)} {f g f' g' : ℕ × ℕ → ℤ}

/-- Move the first member of each ordered pair along its arrow. -/
theorem Moves.first (h : Moves W f f') (g : ℕ × ℕ → ℤ) :
    pairs W f' g = ∑ x ∈ W, ∑ y ∈ W,
      if ct x + 1 < ct y then f x * g y else 0 := by
  simpa [pairs, mul_sum, mul_ite] using
    h (fun i => ∑ y ∈ W, if i < ct y then g y else 0)

/-- Moving both members preserves the ordered count. -/
theorem Moves.both (h : Moves W f f') (k : Moves W g g') :
    pairs W f' g' = pairs W f g := by
  rw [h.first]
  apply sum_congr rfl
  intro x _
  simpa [mul_ite, mul_comm (f x)] using
    k (fun i => if ct x + 1 < i then f x else 0)

/-- Moving the first endpoint of a pair past its own successor removes
one pair per edge when all contents are distinct. -/
theorem Moves.later (h : Moves W f f') (hinj : Set.InjOn ct W) :
    pairs W f 1 = pairs W f' 1 + ∑ x ∈ W, f' x := by
  have he : (∑ x ∈ W, ∑ y ∈ W, if ct x + 1 = ct y then f x else 0) =
      ∑ x ∈ W, f' x := by
    have he' := h (fun i => ∑ y ∈ W, if i = ct y then 1 else 0)
    simp only [mul_sum, mul_ite, mul_one, mul_zero] at he'
    rw [← he']
    apply sum_congr rfl
    intro x hx
    rw [sum_eq_single_of_mem x hx (fun y hy hne => ite_eq_right (fun e => hne (hinj hy hx e.symm))),
      ite_eq_left rfl]
  rw [← he, h.first, pairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Pi.one_apply, mul_one]
  split_ifs <;> omega

/-- Moving the second endpoint instead adds one pair per edge. -/
theorem Moves.earlier (h : Moves W f f') (hinj : Set.InjOn ct W) :
    pairs W 1 f' = pairs W 1 f + ∑ x ∈ W, f x := by
  unfold pairs
  rw [sum_comm, sum_comm (s := W) (t := W) (f := fun x y =>
    if ct x < ct y then (1 : ℕ × ℕ → ℤ) x * f y else 0)]
  have hh := h (fun i => ∑ x ∈ W, if ct x < i then 1 else 0)
  simp only [mul_sum, mul_ite, mul_one, mul_zero] at hh
  simp only [Pi.one_apply, one_mul]
  rw [hh, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have he : (∑ x ∈ W, if ct x = ct y then f y else 0) = f y := by
    rw [sum_eq_single_of_mem y hy (fun x hx hne => ite_eq_right (fun e => hne (hinj hx hy e))),
      ite_eq_left rfl]
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split_ifs <;> omega


/-- The signed count of a normal is one for a lower site and minus one
for an upper site. -/
def balance (w : Weight) : ℤ := if low w then 1 else -1

/-- On a normal pair the two signs are determined by the strict order of
the contents. -/
theorem pair_balance (hsq : NoSquare μ lam) {x y : ℕ × ℕ}
    (hx : x ∈ skewCells μ lam) (hy : y ∈ skewCells μ lam) (h : NormalPair μ lam x y) :
    balance (wt2 1 1 + (cellWt x - cellWt y)) = if ct x < ct y then 1 else -1 := by
  have hs := normalSign_pair hsq hx hy h
  rw [balance, pair_wt]
  rw [pair_wt, NormalSign, wt2_e1, wt2_e2] at hs
  by_cases hl : low (wt2 (1 + ((x.2 : ℤ) - y.2)) (1 + ((x.1 : ℤ) - y.1)))
  · rw [ite_eq_left hl]
    unfold low at hl
    rw [wt2_e2] at hl
    rw [ite_eq_left (show ct x < ct y by unfold ct; omega)]
  · rw [ite_eq_right hl]
    unfold low at hl
    rw [wt2_e2] at hl
    rw [ite_eq_right (show ¬ct x < ct y by unfold ct; omega)]

/-- Number of ordered pairs with no incoming vertical edge at the first
box and an incoming vertical edge at the second, plus the corresponding
end-of-component term. -/
def partCount (W : Finset (ℕ × ℕ)) (r d : ℕ × ℕ → ℤ) :=
  pairs W 1 d - pairs W d d + pairs W r 1 - pairs W r r - pairs W r d

/-- Translating the two edge sets together cancels all quadratic terms
of the signed count. Only one term per edge remains. -/
theorem partCount_sub (hsq : NoSquare μ lam) :
    partCount (skewCells μ lam) (nxt μ lam .x) (prv μ lam .y) -
      partCount (skewCells μ lam) (prv μ lam .x) (nxt μ lam .y) =
      (skewHEdges μ lam : ℤ) - skewVEdges μ lam := by
  have hi : Set.InjOn ct (skewCells μ lam) := fun _ hx _ hy => ct_inj hsq hx hy
  have r := moves_right μ lam
  have d := moves_down μ lam
  have hr : (∑ i ∈ skewCells μ lam, prv μ lam .x i) = (skewHEdges μ lam : ℤ) := by
    have e := r (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    exact sum_boole (fun c : ℕ × ℕ => (c.1,c.2+1) ∈ skewCells μ lam) _
  have hd : (∑ i ∈ skewCells μ lam, prv μ lam .y i) = (skewVEdges μ lam : ℤ) := by
    have e := d (fun _ => 1)
    simp only [mul_one] at e
    rw [← e]
    exact sum_boole (fun c : ℕ × ℕ => (c.1+1,c.2) ∈ skewCells μ lam) _
  rw [partCount, partCount, r.both r, d.both d, r.both d, r.later hi, d.earlier hi, hr, hd]
  ring

/-- The first part of `coefN` reverses the order of the boxes. This sum
uses the forward order in both terms. -/
theorem partCount_eq (W : Finset (ℕ × ℕ)) (r d : ℕ × ℕ → ℤ) :
    partCount W r d = ∑ x ∈ W, ∑ y ∈ W, if ct x < ct y then
        (1 - d x) * d y + r x * (1 - r y - d y) else 0 := by
  simp only [partCount, pairs, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [Pi.one_apply]
  split <;> ring

open Classical in
/-- The full multiset of pair normals has lower count minus upper count
equal to the number of horizontal edges minus vertical edges. -/
theorem pair_sum (hsq : NoSquare μ lam) :
    ∑ p ∈ normalPairs μ lam, balance (wt2 1 1 + (cellWt p.1 - cellWt p.2)) =
      (skewHEdges μ lam : ℤ) - skewVEdges μ lam := by
  rw [← partCount_sub hsq, partCount_eq, partCount_eq, normalPairs, sum_filter, sum_product]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  have h := coefN_eq hsq x y
  simp only [coefN] at h
  by_cases hn : NormalPair μ lam x y
  · rw [ite_eq_left hn, pair_balance hsq hx hy hn]
    rw [ite_eq_left hn] at h
    split_ifs at h ⊢ <;> first | omega | linarith
  · rw [ite_eq_right hn]
    rw [ite_eq_right hn] at h
    split_ifs at h ⊢ <;> first | omega | linarith

end SymFun.HookRibbon.Scaled
