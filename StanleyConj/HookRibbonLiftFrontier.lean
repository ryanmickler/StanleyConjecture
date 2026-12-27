import StanleyConj.HookRibbonLiftOrders

/-!
# Joining the two common orders

For the realization in *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §§4–5,
read each top block in increasing target order and each opposite right block
in reverse. We use the extra pair convention of GPT Astra 6.3, *A Boolean
interval partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §4.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a : ℕ} {P : Finset (LSite p)} {E σ : Perm ℕ} {w : Bool → ℕ → ℕ}

/-- Path at an X frontier position. Positions outside the frontier
are fixed by convention. -/
def atFront (p : ℕ) (w : Bool → ℕ → ℕ) (i : ℕ) :=
  if i < p then w true i else if i < 2*p then w false (2*p-1-i) else i

/-- Each frontier position has an input of the prescribed block. -/
theorem atFront_mem (ord : ∀ c, TargetOrder P a E c (w c))
    {i : ℕ} (hi : i < 2*p) :
    atFront p w i < 2*p ∧ incoming p a E (atFront p w i) = decide (i < p) := by
  unfold atFront
  split
  next lo =>
    obtain ⟨mem,eq⟩ := mem_filter.mp ((ord true).enum.1 (mem_range.mpr lo))
    exact ⟨mem_range.mp mem,by simpa [lo] using eq⟩
  next ge =>
    have lt : 2*p-1-i < p := by omega
    obtain ⟨mem,eq⟩ := mem_filter.mp ((ord false).enum.1 (mem_range.mpr lt))
    exact ⟨mem_range.mp mem,by simpa [ge] using eq⟩

/-- Both orders together enumerate all frontier letters without
repetition. -/
theorem atFront_bij (ord : ∀ c, TargetOrder P a E c (w c)) :
    Function.Bijective (atFront p w) := by
  constructor
  · intro i j eq
    by_cases hi : i < 2*p
    · by_cases hj : j < 2*p
      · obtain ⟨_,l⟩ := atFront_mem ord hi
        obtain ⟨_,r⟩ := atFront_mem ord hj
        rw [eq,r,decide_eq_decide] at l
        by_cases ii : i < p
        · have jj := l.mpr ii
          simp only [atFront,ii,jj,ite_true] at eq
          exact (ord true).enum.2.1 (mem_range.mpr ii) (mem_range.mpr jj) eq
        have jj := mt l.mp ii
        simp only [atFront,ii,jj,ite_false,hi,hj,ite_true] at eq
        have same : 2*p-1-i = 2*p-1-j := (ord false).enum.2.1
          (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
        omega
      have e : atFront p w j = j := by simp [atFront,hj,show ¬j < p by omega]
      have := (atFront_mem ord hi).1
      omega
    have e : atFront p w i = i := by simp [atFront,hi,show ¬i < p by omega]
    by_cases hj : j < 2*p
    · have := (atFront_mem ord hj).1
      omega
    simpa [e,atFront,hi,hj,show ¬i < p by omega,show ¬j < p by omega] using eq
  intro i
  by_cases hi : i < 2*p
  · have mem : i ∈ blockInputs p a E (incoming p a E i) :=
      mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩
    obtain ⟨z,hz,e⟩ := (ord _).enum.2.2 mem
    have lt := mem_range.mp hz
    cases col : incoming p a E i
    · rw [col] at e
      refine ⟨2*p-1-z,?_⟩
      rw [atFront,ite_eq_right (by omega),ite_eq_left (by omega),
        show 2*p-1-(2*p-1-z) = z by omega,e]
    · rw [col] at e
      exact ⟨z,by rw [atFront,ite_eq_left lt,e]⟩
  exact ⟨i,by simp [atFront,hi,show ¬i < p by omega]⟩


/-- Each of the two forward permutations computed from the X
frontier. The Y permutation uses both reversals. -/
def cutList (p : ℕ) (E σ : Perm ℕ) (c : Bool) : Perm ℕ :=
  if c then (letter p E true).symm.trans (σ.trans (turn (2*p))) else σ

/-- No input outside the frontier moves in either list. -/
theorem cutList_fixed (fix : ∀ i, 2*p ≤ i → E i = i)
    (out : ∀ i, 2*p ≤ i → σ i = i) (c : Bool) (i : ℕ) (hi : 2*p ≤ i) :
    cutList p E σ c i = i := by
  have e : (letter p E true).symm i = i :=
    (letter p E true).symm_apply_eq.mpr (letter_fixed fix _ _ hi).symm
  cases c <;> simp [cutList,turn,e,out i hi,hi.not_gt]

/-- The opposite letter meets the given X input at the complementary
position. This equation also determines that opposite letter uniquely. -/
theorem cutList_meet (fix : ∀ i, 2*p ≤ i → E i = i) (out : ∀ i, 2*p ≤ i → σ i = i)
    (i : ℕ) (hi : i < 2*p) (j : ℕ) :
    σ i + cutList p E σ true j + 1 = 2*p ↔ E i + j + 1 = 2*p := by
  have lt := slot_lt out hi
  have et := slot_lt fix hi
  have e : σ i + cutList p E σ true (letter p E true i) + 1 = 2*p := by
    simp [cutList,turn,lt]
    omega
  have r : E i + letter p E true i + 1 = 2*p := by
    simp [letter,turn,et]
    omega
  constructor
  · intro a
    have same : j = letter p E true i := (cutList p E σ true).injective (by omega)
    rwa [same]
  · intro a
    rwa [show j = letter p E true i by omega]

/-- The order of the blocks among the frontier positions realizes
the required fixed and nonfixed halves. -/
theorem cutOrders_of_front (ord : ∀ c, TargetOrder P a E c (w c))
    (fix : ∀ i, 2*p ≤ i → E i = i) (fixed : ∀ i < p, i ≠ a → E i = p+i)
    (out : ∀ i, 2*p ≤ i → σ i = i) (front : ∀ i, σ.symm i = atFront p w i) :
    CutOrders p a E σ (cutList p E σ true) := by
  have half (i : ℕ) (hi : i < 2*p) : incoming p a E i = decide (σ i < p) := by
    have e := (atFront_mem ord (slot_lt out hi)).2
    rwa [← front,symm_apply_apply] at e
  refine ⟨fix,fun i hi ne => ⟨fixed _ hi ne,?_⟩,?_,cutList_meet fix out⟩
  · have e := half i (by omega)
    rw [incoming,ite_eq_left ⟨hi,ne⟩,decide_eq_decide] at e
    exact e.symm
  · intro i hi
    have e := half i hi.1
    rw [incoming_line hi,decide_eq_decide] at e
    have := xy_ne (p := p) (i := i) (j := E i)
    omega

/-- The corresponding top and right inputs in each forward list.
The argument `i` is the target index in both orders. -/
theorem cutList_letters (front : ∀ i, σ.symm i = atFront p w i)
    (c : Bool) {i : ℕ} (hi : i < p) :
    (cutList p E σ c).symm i = letter p E c (w (!c) i) ∧
    (cutList p E σ c).symm (2*p-1-i) = letter p E c (w c i) := by
  have lo : i < 2*p := by omega
  have mid : 2*p-1-i < 2*p := by omega
  have ge : ¬ 2*p-1-i < p := by omega
  have rev : 2*p-1-(2*p-1-i) = i := by omega
  have left : σ.symm i = w true i := by rw [front,atFront,ite_eq_left hi]
  have right : σ.symm (2*p-1-i) = w false i := by
    rw [front,atFront,ite_eq_right ge,ite_eq_left mid,rev]
  cases c
  · exact ⟨left,right⟩
  · simp [cutList,turn,lo,mid,rev,left,right]

/-- Shortestness in the two blocks expressed in the joined paths.
If two inputs are in one half and agree in initial and final order,
that order also holds at the join. -/
theorem cutList_shortest (ord : ∀ c, TargetOrder P a E c (w c))
    (fix : ∀ i, 2*p ≤ i → E i = i) (out : ∀ i, 2*p ≤ i → σ i = i)
    (front : ∀ i, σ.symm i = atFront p w i)
    {i j : ℕ} (ij : i < j) (hi : j < 2*p) (ej : E i < E j)
    (same : σ i < p ↔ σ j < p) : σ i < σ j := by
  have lb := slot_lt out (ij.trans hi)
  have rb := slot_lt out hi
  have el := slot_lt fix (ij.trans hi)
  have er := slot_lt fix hi
  by_contra! le
  have gt := lt_of_le_of_ne le (σ.injective.ne ij.ne.symm)
  have l := front (σ i)
  have r := front (σ j)
  rw [symm_apply_apply] at l r
  by_cases left : σ i < p
  · have right := same.mp left
    rw [atFront,ite_eq_left left] at l
    rw [atFront,ite_eq_left right] at r
    have bad := (ord true).shortest _ _ gt left
      (show w true (σ i) < w true (σ j) by rwa [← l,← r])
    rw [← l,← r,(pairRow_values el).2,(pairRow_values er).2] at bad
    omega
  · have right := mt same.mpr left
    rw [atFront,ite_eq_right left,ite_eq_left lb] at l
    rw [atFront,ite_eq_right right,ite_eq_left rb] at r
    have dec : letter p E true j < letter p E true i := by
      simp [letter,turn,el,er]
      omega
    have bad := (ord false).shortest (2*p-1-σ i) (2*p-1-σ j) (by omega)
      (by omega) (by rw [← l,← r]; exact dec)
    rw [← l,← r,(pairRow_values er).1,(pairRow_values el).1] at bad
    omega

end SymFun.HookRibbon.Circular.Tours
