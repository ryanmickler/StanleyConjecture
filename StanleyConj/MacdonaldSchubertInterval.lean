import StanleyConj.MacdonaldSchubertRotation
import StanleyConj.MacdonaldSchubertShuffle

/-!
# Vanishing for a difference operator on consecutive slots

In the ordered formula (6) of `bottom_positions.md` (17 December 2026,
version `585b6fbf46c8`), each lowering uses a separate interval. We
apply the last-slot proof of grouping inside each interval, keeping
the same ambient orbit and never evaluating a rational function by a
polynomial functional.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {α : Fin n → ℕ}

/-- A localized expression has a polynomial representative in the
kernel of every ordered coordinate of this orbit. -/
def ZeroAt (α : Fin n → ℕ) (x : Localized n) : Prop :=
  ∃ f : Alphabet n, algebraMap _ (Localized n) f = x ∧ OrbitZero α f

/-- The polynomial representative is unique. -/
theorem zeroAt_map {f : Alphabet n} :
    ZeroAt α (algebraMap _ (Localized n) f) ↔ OrbitZero α f := by
  refine ⟨?_, fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨g,hg,h⟩
  rwa [← IsFractionRing.injective (Alphabet n) (Localized n) hg]

/-- Add two polynomial representatives. -/
theorem ZeroAt.add {x y : Localized n} (hx : ZeroAt α x) (hy : ZeroAt α y) :
    ZeroAt α (x+y) := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨g,rfl,hg⟩ := hy
  exact ⟨_, map_add _ f g, hf.add hg⟩

/-- Multiply the representative by a plane scalar, not an alphabet variable. -/
theorem ZeroAt.scale {x : Localized n} (hx : ZeroAt α x) (c : QQt) :
    ZeroAt α (scalar n c * x) := by
  obtain ⟨f,rfl,hf⟩ := hx
  exact ⟨_, by rw [smul_eq_C_mul, map_mul]; rfl, hf.smul c⟩

/-- Closure under sums, including the empty sum. -/
theorem ZeroAt.sum {ι : Type*} {s : Finset ι} {p : ι → Localized n}
    (h : ∀ i ∈ s, ZeroAt α (p i)) : ZeroAt α (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨_,map_zero _,OrbitZero.zero _⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Consecutive slots are essential: the step is a single Hecke operator. -/
theorem ZeroAt.step {x : Localized n} (hx : ZeroAt α x) {m : ℕ} (hm : m+1 < n) :
    ZeroAt α (step ⟨m, by omega⟩ ⟨m+1,hm⟩ x) := by
  obtain ⟨f,rfl,hf⟩ := hx
  exact ⟨_,step_poly_nat hm f,(hf.hecke m).smul macT⟩

/-- `segment n l m` consists of `m` consecutive slots starting at `l`,
truncated at the alphabet size. -/
def segment (n l m : ℕ) := slots n (l+m) \ slots n l

/-- Slot bounds for a consecutive segment. -/
@[simp] theorem mem_segment {l m : ℕ} {i : Fin n} :
    i ∈ segment n l m ↔ l ≤ i.val ∧ i.val < l+m := by
  simp only [segment, mem_sdiff, mem_slots]; omega

/-- Increasing the length includes the previous segment. -/
theorem segment_mono {l j m : ℕ} (h : j ≤ m) : segment n l j ⊆ segment n l m := by
  intro i hi
  simp only [mem_segment] at *
  omega

/-- Extend a segment by the next available slot. -/
theorem segment_succ {l m : ℕ} (h : l+m < n) :
    segment n l (m+1) = insert ⟨l+m,h⟩ (segment n l m) := by
  ext i
  simp only [mem_segment, mem_insert, Fin.ext_iff]; omega

/-- Cardinality without truncation. -/
theorem segment_card {l m : ℕ} (h : l+m ≤ n) : (segment n l m).card = m := by
  rw [segment, card_sdiff_of_subset (slots_mono (by omega))]
  have ha (k : ℕ) (hk : k ≤ n) : (slots n k).card = k := prefix_card hk
  rw [ha _ h, ha _ (by omega), Nat.add_sub_cancel_left]

/-- Induction on the distance moved from the last selected slot. -/
theorem ZeroAt.branch {l m j : ℕ} {D : Table n} (hj : j ≤ m) (hm : l+m < n)
    (h : Covariant D (segment n l (m+1))) (hf : ZeroAt α (D (segment n l (j+1)))) :
    ZeroAt α (Schubert.branch D (segment n l j) (segment n l m \ segment n l j)
      ⟨l+m,hm⟩) := by
  induction m, hj using Nat.le_induction with
  | base =>
    rw [segment_succ hm] at hf
    simpa [Schubert.branch, crossing] using hf
  | succ m hj ih =>
    have hm' : l+m < n := by omega
    have hr := (ih hm' (h.mono (segment_mono (by omega)))).step hm
    let x : Fin n := ⟨l+m,hm'⟩
    have hx : x ∉ segment n l j := by simp [x]; omega
    rw [segment_succ hm', insert_sdiff_of_notMem _ hx]
    rw [← step_branch (x := x) h (segment_mono (by omega))
      (sdiff_subset.trans (segment_mono (by omega))) _ _ hx]
    · exact hr
    all_goals simp [x, Fin.ext_iff] <;> omega

/-- The entire weighted shuffle sum on an interval passes the orbit
test if the initial block does. -/
theorem ZeroAt.weighted {l m j : ℕ} {D : Table n} (hm : l+m ≤ n) (hj : j ≤ m)
    (h : Covariant D (segment n l m)) (hf : ZeroAt α (D (segment n l j))) :
    ZeroAt α (Schubert.weighted D (segment n l m) j) := by
  induction m generalizing j D with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [Schubert.weighted, segment, crossing] using hf
  | succ m ih =>
    by_cases he : j = m+1
    · subst j
      have hs : (segment n l (m+1)).powersetCard (m+1) = {segment n l (m+1)} := by
        simpa only [segment_card hm] using powersetCard_self (segment n l (m+1))
      simpa [Schubert.weighted, hs, crossing] using hf
    cases j with
    | zero => simpa [Schubert.weighted, segment, crossing] using hf
    | succ j =>
      have hm' : l+m < n := by omega
      have hz : (⟨l+m,hm'⟩ : Fin n) ∉ segment n l m := by simp
      have hb := ZeroAt.branch (by omega : j ≤ m) hm' h hf
      have ha := ih hm'.le (by omega) (h.mono (segment_mono (by omega))) hf
      rw [segment_succ hm'] at h ⊢
      rw [weighted_succ _ hz, ← map_pow]
      exact (ha.scale _).add (ih hm'.le (by omega) (h.branch hz) hb)

/-- A difference operator with an extra factor fixed by the swaps on
the active interval. Only the initial subset at each size is tested. -/
theorem ZeroAt.difference {l m : ℕ} {f : Alphabet n} {x : Localized n}
    (hm : l+m ≤ n)
    (h : Covariant (fun A => shifted f A * x) (segment n l m))
    (hf : ∀ k ≤ m, ZeroAt α (shifted f (segment n l k) * x)) :
    ZeroAt α (ColumnSplit.difference 1 (segment n l m) (shifted f) * x) := by
  rw [ColumnSplit.difference, sum_powerset, segment_card hm, sum_mul]
  refine ZeroAt.sum fun k hk => ?_
  have hw := ZeroAt.weighted hm (Nat.lt_succ_iff.mp (mem_range.mp hk)) h
    (hf k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  have he := hw.scale ((-1 : QQt)^k * macT^(k.choose 2))
  rw [Schubert.weighted, map_mul, map_pow, map_neg, map_one, map_pow, mul_sum] at he
  rw [sum_mul]
  convert he using 1
  refine sum_congr rfl fun I hi => ?_
  rw [(mem_powersetCard.mp hi).2]
  ring

end SymFun.ColumnSplit.Schubert
