import StanleyConj.HookRibbonInitialCount

/-!
# Detecting a missing facet by Hilbert growth

Codex, `bdd_circular_facets.md` §5 and `bdd_circular_chains.md` §6 (10)
at 52e4bc7 use the contribution of a facet to the leading Hilbert
coefficient. We give an elementary version for the cumulative Hilbert
function using only binomials.
-/

namespace SymFun.HookRibbon.Circular

open Finset

/-- The cumulative function has at least `f` contributions of dimension
`d` along arbitrarily large cutoffs, allowing a fixed shift of degrees. -/
def FacetGrowth (H : ℕ → ℕ) (d f : ℕ) : Prop :=
  ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N, f * (n-k).choose d ≤ H n

/-- A shift of `k` in a cumulative count costs at most `k` times the
count in one lower dimension. -/
theorem choose_shift_bound (n k r : ℕ) :
    n.choose (r+1) ≤ (n-k).choose (r+1) + k * n.choose r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have hb : (n-k).choose (r+1) ≤ (n-(k+1)).choose (r+1) + n.choose r := by
      cases he : n-k with
      | zero => simp
      | succ m =>
        have h : n-(k+1) = m := by omega
        rw [h, Nat.choose_succ_succ]
        have := Nat.choose_le_choose r (show m ≤ n by omega)
        rw [add_comm]
        exact Nat.add_le_add_left this _
    omega

/-- In dimension `r+1` one shifted facet eventually outweighs any
fixed multiple of the counts in dimension `r`. -/
theorem choose_dominates {n r c : ℕ} (h : r + c * (r+1) < n) :
    c * n.choose r < n.choose (r+1) := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r+1))
  rw [Nat.choose_succ_right_eq, mul_comm c, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

/-- If the expected leading count is attained up to a fixed shift, a
further shifted copy cannot fit in the lower-dimensional error term. -/
theorem FacetGrowth.no_missing {H : ℕ → ℕ} {f r : ℕ} (h : FacetGrowth H (r+1) f)
    (c s : ℕ) (hb : ∀ n ≥ 2*r, H n + (n-s).choose (r+1) ≤
      f * n.choose (r+1) + c * n.choose r) : False := by
  obtain ⟨k,hk⟩ := h
  let C := f*k + c + s
  obtain ⟨n,hn,hh⟩ := hk (2*r + C*(r+1) + 1)
  have hlt := choose_dominates (r := r) (c := C) (n := n) (by omega)
  have h₁ := Nat.mul_le_mul_left f (choose_shift_bound n k r)
  rw [mul_add, ← mul_assoc] at h₁
  have h₂ := choose_shift_bound n s r
  have h₃ := hb n (by omega)
  unfold C at hlt
  rw [add_mul, add_mul] at hlt
  omega

/-- A support of size at most `r` contributes at most the count for
size `r` once the cutoff is at least `2*r`. -/
theorem choose_le_of_small_card {k r n : ℕ} (h : k ≤ r) (hn : 2*r ≤ n) :
    n.choose k ≤ n.choose r := by
  induction h with
  | refl => exact le_rfl
  | @step r _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

variable {E : Type}

/-- Bound the face count by the number of largest supports and a
remainder growing one dimension more slowly. -/
theorem face_sum_bound (Δ : Finset (Finset E)) {r n : ℕ}
    (hd : ∀ S ∈ Δ, S.card ≤ r+1) (hn : 2*r ≤ n) :
    ∑ S ∈ Δ, n.choose S.card ≤
      (Δ.filter (fun S => S.card = r+1)).card * n.choose (r+1) + Δ.card * n.choose r := by
  rw [← sum_filter_add_sum_filter_not Δ (fun S => S.card = r+1)]
  apply Nat.add_le_add
  · exact sum_le_card_nsmul _ _ _ fun S hS => le_of_eq (congrArg (Nat.choose n) (mem_filter.mp hS).2)
  · apply le_trans _ (Nat.mul_le_mul_right _ (card_filter_le Δ (fun S => ¬S.card = r+1)))
    apply sum_le_card_nsmul
    intro S hS
    obtain ⟨hS,he⟩ := mem_filter.mp hS
    exact choose_le_of_small_card (lt_of_le_of_ne (hd S hS) he |> Nat.le_of_lt_succ) hn

/-- The largest supports alone contribute this many monomials. -/
theorem face_sum_lower (Δ : Finset (Finset E)) (d n : ℕ) :
    (Δ.filter (fun S => S.card = d)).card * n.choose d ≤ ∑ S ∈ Δ, n.choose S.card := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S => S.card = d) Δ)
    (fun _ _ _ => Nat.zero_le _))
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun S hS => le_of_eq (congrArg (Nat.choose n) (mem_filter.mp hS).2.symm)

/-- A top-dimensional contribution cannot be missing in any dimension,
including zero, if the cumulative count fits under the face count. -/
theorem FacetGrowth.no_missing_support {H : ℕ → ℕ} {d : ℕ} {Δ : Finset (Finset E)}
    (h : FacetGrowth H d (Δ.filter (fun S => S.card = d)).card)
    (hd : ∀ S ∈ Δ, S.card ≤ d) (s : ℕ)
    (hb : ∀ n, H n + (n-s).choose d ≤ ∑ S ∈ Δ, n.choose S.card) : False := by
  cases d with
  | zero =>
    obtain ⟨k,hk⟩ := h
    obtain ⟨n,_,hn⟩ := hk 0
    have he : Δ.filter (fun S => S.card = 0) = Δ :=
      filter_true_of_mem (fun S hS => Nat.eq_zero_of_le_zero (hd S hS))
    have hf := hb n
    rw [he, Nat.choose_zero_right, mul_one] at hn
    have he' : (∑ S ∈ Δ, n.choose S.card) = Δ.card := by
      trans ∑ _S ∈ Δ, (1 : ℕ)
      · exact sum_congr rfl fun S hS => by rw [Nat.eq_zero_of_le_zero (hd S hS), Nat.choose_zero_right]
      · simp
    rw [he', Nat.choose_zero_right] at hf
    omega
  | succ r =>
    exact h.no_missing Δ.card s fun n hn => (hb n).trans (face_sum_bound Δ hd hn)

end SymFun.HookRibbon.Circular
