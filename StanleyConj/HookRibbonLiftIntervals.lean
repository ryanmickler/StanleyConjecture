import StanleyConj.HookRibbonLiftRidge

/-!
# Interval counts of the crossing triangle

Equation (8) in *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §5,
and GPT Astra 6.3, *A Boolean interval partition of the residual
circular complex*, unpublished `residual_tour.md` at `786eebf`, §4,
Lemma 5. With the cut before X₀ we allow either colour at the first of
the six endpoints. The local calculation allows any interval.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a i j k : ℕ} {E : Perm ℕ}

/-- An arc with X endpoint `x` and Y endpoint `y` contributes when
it lies in the half-open interval and starts at the specified colour.
The value `false` denotes X. -/
def arcScore (c : Bool) (l r x y : ℕ) : ℕ :=
  if c then (if l ≤ y ∧ y < x ∧ x < r then 1 else 0)
  else (if l ≤ x ∧ x < y ∧ y < r then 1 else 0)

/-- Switching the endpoint roles also switches the requested colour. -/
theorem arcScore_flip (c : Bool) (l r x y : ℕ) :
    arcScore c l r x y = arcScore (!c) l r y x := by cases c <;> rfl

/-- The three local gains have disjoint supports. Each of the three
pairwise minima is the total for the crossing triple 14, 25, 36.
Here `x,y,z` are positions 1, 3, 5 and `u,v,w` are 4, 6, 2. -/
theorem six_scores {x y z u v w : ℕ} (xw : x < w) (wy : w < y)
    (yu : y < u) (uz : u < z) (zv : z < v) (c : Bool) (l r : ℕ) :
    let f := arcScore c l r
    let base := f x u + f y v + f z w
    let A := f x v + f y u + f z w
    let B := f x w + f y v + f z u
    let C := f x u + f y w + f z v
    min A B = base ∧ min A C = base ∧ min B C = base := by
  cases c <;> simp only [arcScore,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    split_ifs <;> omega

/-- The six endpoints in the cyclic order after cutting before X₀.
The inputs are listed in increasing X order and the three pairs
in `E` are the diameters of these six positions. -/
def SixEnds (p : ℕ) (E : Perm ℕ) (i j k : ℕ) : Prop :=
  let x := Xcoord p i
  let y := Xcoord p j
  let z := Xcoord p k
  let u := Ycoord p (E i)
  let v := Ycoord p (E j)
  let w := Ycoord p (E k)
  (x < w ∧ w < y ∧ y < u ∧ u < z ∧ z < v) ∨
    (v < x ∧ x < w ∧ w < y ∧ y < u ∧ u < z)

/-- The three interleavings required for deleting the switches. -/
theorem SixEnds.crossings (h : SixEnds p E i j k) :
    let f := fun x y => ¬ uncrossed (Xcoord p x) (Ycoord p (E x))
      (Xcoord p y) (Ycoord p (E y))
    f i j ∧ f i k ∧ f j k := by
  unfold SixEnds at h
  dsimp only [uncrossed,insideArc] at h ⊢
  omega

/-- The interval count on the extended line. Physical intervals start
at 2 or later, so an extra pair cannot contribute. -/
noncomputable def intervalScore (p a : ℕ) (E : Perm ℕ) (c : Bool) (l r : ℕ) :=
  ∑ x ∈ extendedInputs p a, arcScore c l r (Xcoord p x) (Ycoord p (E x))

/-- Separate the three contributions from the rest of the diagram.
The other inputs are unaffected by any of the resolutions. -/
theorem split_scores (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (E : Perm ℕ) (c : Bool) (l r : ℕ) :
    let f := fun x y => arcScore c l r (Xcoord p x) (Ycoord p (E y))
    let score := fun D => intervalScore p a D c l r
    ∃ n, score E = n + (f i i + f j j + f k k) ∧
      score ((swap i j).trans E) = n + (f i j + f j i + f k k) ∧
      score ((swap i k).trans E) = n + (f i k + f j j + f k i) ∧
      score ((swap j k).trans E) = n + (f i i + f j k + f k j) := by
  let D := (((extendedInputs p a).erase i).erase j).erase k
  let f := fun x y => arcScore c l r (Xcoord p x) (Ycoord p (E y))
  let n := ∑ x ∈ D, f x x
  have split (s : Perm ℕ) (fix : ∀ x, x ≠ i → x ≠ j → x ≠ k → s x = x) :
      intervalScore p a (s.trans E) c l r = n + (f i (s i) + f j (s j) + f k (s k)) := by
    have h₁ := mem_extendedInputs.mpr hi
    have h₂ := mem_erase.mpr ⟨ij.symm,mem_extendedInputs.mpr hj⟩
    have h₃ := mem_erase.mpr ⟨jk.symm,mem_erase.mpr ⟨ik.symm,mem_extendedInputs.mpr hk⟩⟩
    change (∑ x ∈ extendedInputs p a, f x (s x)) = _
    have e : (∑ x ∈ D, f x (s x)) = n := by
      apply sum_congr rfl
      intro x hx
      simp only [D,mem_erase] at hx
      rw [fix x hx.2.2.1 hx.2.1 hx.1]
    rw [← add_sum_erase _ _ h₁,← add_sum_erase _ _ h₂,← add_sum_erase _ _ h₃,e]
    omega
  refine ⟨n,split (Equiv.refl _) (fun _ _ _ _ => rfl),?_,?_,?_⟩
  · simpa only [swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne ik.symm jk.symm]
      using split (swap i j) (fun _ l r _ => swap_apply_of_ne_of_ne l r)
  · simpa only [swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne ij.symm jk]
      using split (swap i k) (fun _ l _ r => swap_apply_of_ne_of_ne l r)
  · simpa only [swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne ij ik]
      using split (swap j k) (fun _ _ l r => swap_apply_of_ne_of_ne l r)

/-- **Equation (8)**. The interval counts of any two different
resolutions have the crossing count as their pointwise minimum.
The calculation also covers triangles incident to both extras. -/
theorem SixEnds.min_scores (h : SixEnds p E i j k) (hi : onLine p a i)
    (hj : onLine p a j) (hk : onLine p a k) (c : Bool) (l r : ℕ) :
    let s := fun D => intervalScore p a D c l r
    let A := s ((swap i j).trans E)
    let B := s ((swap i k).trans E)
    let C := s ((swap j k).trans E)
    min A B = s E ∧ min A C = s E ∧ min B C = s E := by
  obtain ⟨ij,ik,jk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    unfold SixEnds at h
    dsimp only at h
    exact ⟨fun e => by subst j; omega,fun e => by subst k; omega,fun e => by subst k; omega⟩
  obtain ⟨n,b,u,v,w⟩ := split_scores hi hj hk ij ik jk E c l r
  dsimp only at b u v w ⊢
  rw [b,u,v,w]
  rcases h with ⟨a₁,a₂,a₃,a₄,a₅⟩|⟨a₁,a₂,a₃,a₄,a₅⟩
  · have := six_scores a₁ a₂ a₃ a₄ a₅ c l r
    dsimp only at this
    omega
  · have := six_scores a₁ a₂ a₃ a₄ a₅ (!c) l r
    dsimp only at this
    simp only [← arcScore_flip c] at this
    omega

end SymFun.HookRibbon.Circular.Tours
