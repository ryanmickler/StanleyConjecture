import StanleyConj.HookRibbonScaledProbe

/-!
# Lower normal pairs on the changed staircase

In the span calculation of (10) in `notes/hook_family/scaled_dilation.md`,
the new lower pairs start at the left cell in row `k` and end at the last
cell of a row from zero through `k`. An empty column creates no pair.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled.Probe

open Finset UnionCorr UnionCorr.Window UnionCorr.StairTC Geo Classical

variable {n k : ℕ} {e : Bool}

/-- The skew shape of the modified staircase. -/
abbrev cells (n k : ℕ) (e : Bool) :=
  skewCells (rows n k e).inner (rows n k e).outer

/-- Distinct skew cells cannot share a column. -/
theorem unique_column {x y : ℕ × ℕ} (hx : x ∈ cells n k e) (hy : y ∈ cells n k e)
    (h : x.2 = y.2) : x.1 = y.1 := by
  have he := e.toNat_le
  rw [cells, mem] at hx hy
  simp only [right,left] at hx hy
  split_ifs at hx hy <;> omega

/-- A skew cell has no lower neighbour in the skew diagram. -/
theorem no_below {x : ℕ × ℕ} (hx : x ∈ cells n k e) :
    ¬∃ y ∈ cells n k e, UnionCorr.step .y y = x := by
  rintro ⟨y,hy,rfl⟩
  have hh := unique_column hx hy rfl
  simp [UnionCorr.step] at hh

/-- A horizontal edge is present exactly at the left endpoint of the
widened ribbon. -/
theorem edge_iff (hk : k ≤ n) (x : ℕ × ℕ) :
    x ∈ cells n k e ∧ UnionCorr.step .x x ∈ cells n k e ↔
      e = true ∧ x = (k,n-k) := by
  simp only [cells, mem, UnionCorr.step, Prod.ext_iff, right, left]
  cases e <;> simp <;> split_ifs <;> omega

/-- The new horizontal edge increases the original hook arm by one. -/
theorem edges (hk : k ≤ n) :
    skewHEdges (rows n k e).inner (rows n k e).outer = e.toNat := by
  have he : (cells n k e).filter (fun x => UnionCorr.step .x x ∈ cells n k e) =
      if e then {(k,n-k)} else ∅ := by
    ext x
    rw [mem_filter, edge_iff hk]
    cases e <;> simp
  change ((cells n k e).filter (fun x => UnionCorr.step .x x ∈ cells n k e)).card = _
  rw [he]
  cases e <;> simp

/-- Index the lower pairs by the row of the second cell. -/
def endsAt (n k j : ℕ) := ((k,n-k), (j,n-j+1))

/-- Among all normal pairs, those with increasing content are exactly
the lower pairs. Only the span change has such pairs. -/
theorem pairs (hk : k ≤ n) :
    (normalPairs (rows n k e).inner (rows n k e).outer).filter
      (fun z => ct z.1 < ct z.2) =
      if e then (range (k+1)).image (endsAt n k) else ∅ := by
  ext ⟨x,y⟩
  rw [mem_filter, normalPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,hp⟩,hxy⟩
    rcases hp with ⟨h,_⟩ | ⟨_,⟨_,h⟩|⟨hx',_,_⟩⟩
    · omega
    · exact (no_below hy h).elim
    obtain ⟨rfl,rfl⟩ := (edge_iff hk x).mp ⟨hx,hx'⟩
    rw [ite_eq_left rfl, mem_image]
    change (n-k : ℕ) - (k : ℤ) < (y.2 : ℤ) - y.1 at hxy
    have hh := (mem _).mp hy
    change y.1 ≤ n ∧ left n k y.1 ≤ y.2 ∧ y.2 ≤ right n k true y.1 at hh
    simp only [right, left, Bool.toNat_true] at hh
    have hj : y.1 < k+1 := by
      by_contra! hn
      rw [ite_eq_right (by omega : ¬y.1 < k+1)] at hh
      omega
    refine ⟨y.1,mem_range.mpr hj,?_⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change n - y.1 + 1 = y.2
    rw [ite_eq_left hj] at hh
    clear * - hk hh hj hxy
    split_ifs at hh <;> omega
  · split
    · rename_i he
      subst e
      rw [mem_image]
      rintro ⟨j,hj,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hx := (edge_iff (e := true) hk (k,n-k)).mpr ⟨rfl,rfl⟩
      rw [mem_range] at hj
      have hy : (j,n-j+1) ∈ cells n k true := by
        simp only [cells, mem, right, left, Bool.toNat_true]
        split_ifs <;> omega
      have hc : ct (k,n-k) < ct (j,n-j+1) := by simp only [ct]; omega
      refine ⟨⟨⟨hx.1,hy⟩,.inr ⟨hc,.inr ⟨hx.2,?_,no_below hy⟩⟩⟩,hc⟩
      simp only [UnionCorr.step, mem, right, left, Bool.toNat_true]
      split_ifs <;> omega
    · simp

/-- The total first exponent of the lower pairs is minus the sum of
the integers from zero to `k` for a span, and zero for an empty column. -/
theorem pair_change (hk : k ≤ n) :
    (∑ z ∈ normalPairs (rows n k e).inner (rows n k e).outer,
      contribution (.q : Dir (n+1)) (wt2 1 1 + (cellWt z.1 - cellWt z.2))) =
      if e then -((k+1).choose 2 : ℤ) else 0 := by
  let S := normalPairs (rows n k e).inner (rows n k e).outer
  have h (z : (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ S) :
      contribution (.q : Dir (n+1)) (wt2 1 1 + (cellWt z.1 - cellWt z.2)) =
      if ct z.1 < ct z.2 then (1 : ℤ) + (z.1.2 - (z.2.2 : ℤ)) else 0 := by
    obtain ⟨hxy,hp⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hh := pair_balance (rows n k e).sq hx hy hp
    rw [balance] at hh
    rw [contribution]
    split_ifs at hh ⊢ <;> try omega
    all_goals simp [linear,pair_wt,wt2_e1]
  rw [sum_congr (s₁ := S) rfl h, ← sum_filter]
  unfold S
  rw [pairs hk]
  cases e with
  | false => simp
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, sum_image]
    · have ht (j : ℕ) (hj : j ∈ range (k+1)) :
          (1 : ℤ) + ((endsAt n k j).1.2 - ((endsAt n k j).2.2 : ℤ)) = -(↑(k-j) : ℤ) := by
        rw [mem_range] at hj
        simp only [endsAt]
        omega
      rw [sum_congr rfl ht, sum_neg_distrib, ← Nat.cast_sum, Nat.choose_two_right,
        ← sum_range_id, ← sum_range_reflect (fun j => j) (k+1)]
      simp
    · intro i _ j _ hij
      exact congrArg (fun z => z.2.1) hij

end SymFun.HookRibbon.Scaled.Probe
