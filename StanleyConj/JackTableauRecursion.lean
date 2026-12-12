import StanleyConj.KnopInterp
import StanleyConj.JackPieri

/-!
# Adjacent transposition for nonsymmetric Jack tableaux

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), §§4–5, pp. 8 and 12–14. Rows,
columns and labels start at zero. We encode the extra first-column condition by placing label
`i` immediately to the left of row `i`. This fixed column is called the basement. Assigning
weight zero to forbidden labelings lets us reindex the entire sum in Lemma 5.2.
-/

noncomputable section
open scoped Classical
open MvPolynomial Finset
namespace SymFun.KnopSahi

local notation "K" => RatFunc ℚ
variable {n : ℕ}

/-- A cell in a composition diagram, with its column bounded by its row length. -/
abbrev Box (a : Fin n → ℕ) := (i : Fin n) × Fin (a i)

/-- Contribution of row `k` to the leg of `(i,j)` in Knop–Sahi §4, p. 8. With zero-based
columns, count an upper row when `j ≤ a k < a i` and a lower row when `j < a k ≤ a i`. -/
def legTerm (a : Fin n → ℕ) (i : Fin n) (j : ℕ) (k : Fin n) : ℕ :=
  if (k < i ∧ j ≤ a k ∧ a k < a i) ∨ (i < k ∧ j < a k ∧ a k ≤ a i) then 1 else 0

/-- Knop–Sahi's twisted hook `d_a(i,j) = α(arm + 1) + leg + 1` at a cell of `a` (§4, p. 8).
The formula uses truncated subtraction for arbitrary column indices. -/
def hook (a : Fin n → ℕ) (i : Fin n) (j : ℕ) : K :=
  ((a i - j : ℕ) : K) * jackAlpha + ((∑ k, legTerm a i j k : ℕ) : K) + 1

/-- The twisted hook is nonzero in `ℚ(α)` for every row and column index, since its constant
term is positive. In particular we may divide by the first hook in Lemma 5.2. -/
theorem hook_ne_zero (a : Fin n → ℕ) (i : Fin n) (j : ℕ) : hook a i j ≠ 0 := by
  have h := natCast_add_natCast_mul_alpha_ne_zero ((∑ k, legTerm a i j k) + 1)
    (a i - j) (Or.inl (Nat.succ_ne_zero _))
  rw [Nat.cast_add, Nat.cast_one] at h
  unfold hook
  convert h using 1
  ring

/-- Two cells attack one another in §5(a,b) when they are in one column
or the lower cell is one column to the right of the upper cell. -/
def Attacks {a : Fin n → ℕ} (s t : Box a) : Prop :=
  (s.1 < t.1 ∧ (s.2.val = t.2.val ∨ t.2.val = s.2.val + 1)) ∨
  (t.1 < s.1 ∧ (t.2.val = s.2.val ∨ s.2.val = t.2.val + 1))

/-- A labeling is admissible if attacking cells have distinct labels (Knop–Sahi §5(a,b)). The
first-column condition for 0-admissibility is imposed separately. -/
def Proper {a : Fin n → ℕ} (T : Box a → Fin n) : Prop :=
  ∀ s t, Attacks s t → T s ≠ T t

/-- Label of the left neighbor of a cell, using the fixed row index just before column zero.
-/
def leftLabel {a : Fin n → ℕ} (T : Box a → Fin n) (s : Box a) : Fin n :=
  if s.2.val = 0 then s.1 else T ⟨s.1, ⟨s.2.val - 1, by omega⟩⟩

/-- A first-column label below its row index contributes zero. Otherwise a cell contributes
its twisted hook if its label agrees with `leftLabel`, and one if the labels differ. -/
def factor {a : Fin n → ℕ} (T : Box a → Fin n) (s : Box a) : K :=
  if s.2.val = 0 ∧ T s < s.1 then 0 else
  if T s = leftLabel T s then hook a s.1 s.2.val else 1

/-- The coefficient of a labeling in the nonsymmetric tableau sum, extended
by zero to labelings violating any of §5(a)–(c). -/
def coeff0 {a : Fin n → ℕ} (T : Box a → Fin n) : K :=
  if Proper T then ∏ s, factor T s else 0

/-- The generating polynomial F′ in the proof of Theorem 5.1. Each
0-admissible labeling contributes its weight times its content monomial. -/
def tableauF (a : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∑ T : Box a → Fin n, C (coeff0 T) * ∏ s, X (T s)

/-- The polynomial action of Φ in §4, rotating all variables and multiplying
by the last variable. -/
def raise (f : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  X (Fin.last n) * rename (finRotate (n + 1)).symm f

/-- The polynomial attached to the empty composition is the unit. -/
theorem tableauF_zero : tableauF (0 : Fin n → ℕ) = 1 := by
  have : IsEmpty (Box (0 : Fin n → ℕ)) := ⟨fun s => Fin.elim0 s.2⟩
  simp [tableauF, coeff0, Proper]

/-- The adjacent transposition interchanging indices `i` and `i + 1` in the rows or the
alphabet. -/
abbrev stepSwap (i : Fin n) := Equiv.swap i.castSucc i.succ

/-- The permutation of the cells when row lengths are permuted. -/
def permBoxes (a : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Box a ≃ Box (a ∘ p.symm) :=
  Equiv.sigmaCongr p fun i => finCongr (by simp)

/-- The row of the transported cell is the permuted row. -/
@[simp] theorem permBoxes_row (a : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (s : Box a) :
    (permBoxes a p s).1 = p s.1 := rfl

/-- Transporting a row preserves every column index. -/
@[simp] theorem permBoxes_col (a : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (s : Box a) :
    (permBoxes a p s).2.val = s.2.val := rfl

variable {a : Fin (n+1) → ℕ} {i : Fin n}

/-- An adjacent swap with an empty row preserves the relative order of
all occupied rows. -/
private theorem swap_order (ha : a i.castSucc = 0) (s t : Box a) :
    stepSwap i s.1 < stepSwap i t.1 ↔ s.1 < t.1 := by
  have aux (u : Box a) : u.1 ≠ i.castSucc := by
    intro h
    have hu := u.2.isLt
    have : a u.1 = 0 := (congrArg a h).trans ha
    omega
  have hsucc : i.succ.val = i.castSucc.val + 1 := rfl
  simp only [stepSwap, Equiv.swap_apply_def, if_neg (aux _)]
  split_ifs <;> have := aux s <;> have := aux t <;> omega

/-- If row `i` is empty, swapping it with the following row decreases the first hook of the
moved row by one, when that cell exists. All other hooks are unchanged. -/
private theorem hook_swap (ha : a i.castSucc = 0) (s : Box a) :
    hook (a ∘ (stepSwap i).symm) (stepSwap i s.1) s.2.val =
      hook a s.1 s.2.val - if s.1 = i.succ ∧ s.2.val = 0 then 1 else 0 := by
  have hs : s.1 ≠ i.castSucc := by
    intro h
    have hlt := s.2.isLt
    have : a s.1 = 0 := (congrArg a h).trans ha
    omega
  have hsum : ∑ k, legTerm a s.1 s.2.val k =
      (∑ k, legTerm (a ∘ (stepSwap i).symm) (stepSwap i s.1) s.2.val k) +
      (if s.1 = i.succ ∧ s.2.val = 0 then 1 else 0) := by
    rw [← Equiv.sum_comp (stepSwap i) (legTerm (a ∘ (stepSwap i).symm) (stepSwap i s.1) s.2.val)]
    conv_rhs =>
      rhs
      rw [← sum_ite_eq' univ i.castSucc (fun _ => if s.1 = i.succ ∧ s.2.val = 0 then 1 else 0)
        |>.trans (if_pos (mem_univ _))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hlt := s.2.isLt
    have hz : k = i.castSucc → a k = 0 := fun h => (congrArg a h).trans ha
    have hsucc : i.succ.val = i.castSucc.val + 1 := rfl
    simp only [legTerm, Function.comp_apply, Equiv.symm_apply_apply]
    simp only [stepSwap, Equiv.swap_apply_def]
    split_ifs <;> omega
  simp only [hook, Function.comp_apply, Equiv.symm_apply_apply, hsum]
  push_cast
  split_ifs <;> ring

/-- A cell is determined by its row and column. -/
theorem box_ext {m : ℕ} {b : Fin m → ℕ} {s t : Box b}
    (hi : s.1 = t.1) (hj : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  change i = k at hi
  subst k
  exact congrArg (Sigma.mk i) (Fin.ext hj)

/-- Away from the first column, permuting the rows by `p` and the labels by `q` sends the left
neighbor's label to its image under `q`. The first column uses the fixed row index instead. -/
private theorem left_perm {m : ℕ} {b : Fin m → ℕ} (p q : Equiv.Perm (Fin m))
    (T : Box b → Fin m) (s : Box b) (h : s.2.val ≠ 0) :
    leftLabel (q ∘ T ∘ (permBoxes b p).symm) (permBoxes b p s) =
      q (leftLabel T s) := by
  unfold leftLabel
  rw [if_neg (show (permBoxes b p s).2.val ≠ 0 from h), if_neg h]
  apply congrArg q
  apply congrArg T
  apply (permBoxes b p).symm_apply_eq.mpr
  exact box_ext rfl rfl

/-- If row `i` is empty, moving row `i + 1` up one place preserves the factor at every cell
except possibly the first cell of the moved row. -/
private theorem factor_move (ha : a i.castSucc = 0) (T : Box a → Fin (n+1))
    (s : Box a) (h : ¬ (s.1 = i.succ ∧ s.2.val = 0)) :
    factor (T ∘ (permBoxes a (stepSwap i)).symm) (permBoxes a (stepSwap i) s) =
      factor T s := by
  have hs : s.1 ≠ i.castSucc := fun he => (Nat.ne_of_gt (Nat.zero_lt_of_lt s.2.isLt))
    ((congrArg a he).trans ha)
  have hl : leftLabel (T ∘ (permBoxes a (stepSwap i)).symm) (permBoxes a (stepSwap i) s) =
      leftLabel T s := by
    by_cases hj : s.2.val = 0
    · unfold leftLabel
      rw [if_pos (show (permBoxes a (stepSwap i) s).2.val = 0 from hj), if_pos hj]
      exact Equiv.swap_apply_of_ne_of_ne hs (fun e => h ⟨e, hj⟩)
    · exact left_perm (stepSwap i) (Equiv.refl _) T s hj
  simp only [factor, hl, Function.comp_apply, Equiv.symm_apply_apply, permBoxes_col,
    permBoxes_row, hook_swap ha, if_neg h, sub_zero]
  by_cases hj : s.2.val = 0
  · rw [show stepSwap i s.1 = s.1 from Equiv.swap_apply_of_ne_of_ne hs (fun e => h ⟨e, hj⟩)]
  · simp [hj]

/-- If row `i` is empty, interchanging the labels `i` and `i + 1` preserves every local factor
except possibly the first cell of row `i + 1`. -/
private theorem factor_relabel (ha : a i.castSucc = 0) (T : Box a → Fin (n+1))
    (s : Box a) (h : ¬ (s.1 = i.succ ∧ s.2.val = 0)) :
    factor (stepSwap i ∘ T) s = factor T s := by
  by_cases hj : s.2.val = 0
  · have hs : s.1 ≠ i.castSucc := fun he => (Nat.ne_of_gt (Nat.zero_lt_of_lt s.2.isLt))
      ((congrArg a he).trans ha)
    have ht : s.1 ≠ i.succ := fun e => h ⟨e, hj⟩
    have hsucc : i.succ.val = i.castSucc.val + 1 := rfl
    have hlt : stepSwap i (T s) < s.1 ↔ T s < s.1 := by
      simp only [stepSwap, Equiv.swap_apply_def]
      split_ifs <;> omega
    have he : stepSwap i (T s) = s.1 ↔ T s = s.1 := by
      rw [← (stepSwap i).injective.eq_iff (a := T s) (b := s.1),
        show stepSwap i s.1 = s.1 from Equiv.swap_apply_of_ne_of_ne hs ht]
    simp only [factor, Function.comp_apply, leftLabel, if_pos hj, hlt, he]
  · simp [factor, leftLabel, hj]

/-- Suppose an empty row is followed by a nonempty row with first hook `d`. For each labeling,
`d` times its weight after moving the row equals its original weight plus `d - 1` times its
weight after interchanging the two labels. Only the first cell requires a case split. -/
private theorem coeff_move (ha : a i.castSucc = 0) (hb : 0 < a i.succ)
    (T : Box a → Fin (n+1)) :
    hook a i.succ 0 * coeff0 (T ∘ (permBoxes a (stepSwap i)).symm) =
      (hook a i.succ 0 - 1) * coeff0 (stepSwap i ∘ T) + coeff0 T := by
  let p := stepSwap i
  let e := permBoxes a p
  let u : Box a := ⟨i.succ, ⟨0,hb⟩⟩
  have hm : Proper (T ∘ e.symm) ↔ Proper T := by
    unfold Proper
    simp only [← e.forall_congr_right, Function.comp_apply, Equiv.symm_apply_apply,
      Attacks, e, p, permBoxes_row, permBoxes_col, swap_order ha]
  have hr : Proper (p ∘ T) ↔ Proper T := by simp [Proper]
  change _ * coeff0 (T ∘ e.symm) = _ * coeff0 (p ∘ T) + _
  simp only [coeff0, hm, hr]
  split_ifs with ht
  case neg => ring
  rw [← Equiv.prod_comp e (factor (T ∘ e.symm))]
  -- Factor out the common product away from the first cell of the moved row.
  let S := univ.erase u
  have he (s : Box a) (hs : s ∈ S) : ¬ (s.1 = i.succ ∧ s.2.val = 0) :=
    fun h => (mem_erase.mp hs).1 (box_ext h.1 h.2)
  have hm' : ∏ s ∈ S, factor (T ∘ e.symm) (e s) = ∏ s ∈ S, factor T s :=
    prod_congr rfl fun s hs => factor_move ha T s (he s hs)
  have hr' : ∏ s ∈ S, factor (p ∘ T) s = ∏ s ∈ S, factor T s :=
    prod_congr rfl fun s hs => factor_relabel ha T s (he s hs)
  have hu : hook a i.succ 0 * factor (T ∘ e.symm) (e u) =
      (hook a i.succ 0 - 1) * factor (p ∘ T) u + factor T u := by
    have hp : p i.succ = i.castSucc := Equiv.swap_apply_right _ _
    have hd : hook (a ∘ p.symm) i.castSucc 0 = hook a i.succ 0 - 1 := by
      simpa only [show u.1 = i.succ from rfl, show u.2.val = 0 from rfl, and_self,
        if_true, show stepSwap i i.succ = i.castSucc from hp] using hook_swap ha u
    have hsucc : i.succ.val = i.castSucc.val + 1 := rfl
    simp only [factor, leftLabel, Function.comp_apply, Equiv.symm_apply_apply,
      show (e u).1 = i.castSucc from hp, show (e u).2.val = 0 from rfl,
      show u.1 = i.succ from rfl, show u.2.val = 0 from rfl, true_and, if_true, hd]
    simp only [p, stepSwap, Equiv.swap_apply_def]
    split_ifs <;> first | omega | ring
  rw [← mul_prod_erase _ _ (mem_univ u), hm', ← mul_prod_erase _ (factor (p ∘ T)) (mem_univ u),
    hr', ← mul_prod_erase _ (factor T) (mem_univ u), ← mul_assoc, hu]
  ring

/-- If row `i` is empty and row `i + 1` has positive length and first hook `d`, then
`d F′_{sᵢa} = (d - 1) sᵢ F′_a + F′_a`. Here `sᵢ` acts on the variables on the right.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 5.2, p. 13. Summing
`coeff_move` over labelings gives the transposition step of the nonsymmetric formula. -/
theorem knop_sahi1996_lem_5_2_empty_row_swap (ha : a i.castSucc = 0) (hb : 0 < a i.succ) :
    C (hook a i.succ 0) * tableauF (a ∘ (stepSwap i).symm) =
      C (hook a i.succ 0 - 1) * rename (stepSwap i) (tableauF a) + tableauF a := by
  let p := stepSwap i
  let e := permBoxes a p
  let move := e.arrowCongr (Equiv.refl (Fin (n+1)))
  let rel := (Equiv.refl (Box a)).arrowCongr p
  unfold tableauF
  rw [← Equiv.sum_comp move, map_sum, ← Equiv.sum_comp rel
    (fun T => rename (stepSwap i) (C (coeff0 T) * ∏ s, X (T s))),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have hprod : ∏ s, X (move T s) = (∏ s, X (T s) : MvPolynomial _ K) := by
    rw [← Equiv.prod_comp e]
    simp [move]
  have hr : rename p (∏ s, X (rel T s) : MvPolynomial _ K) = ∏ s, X (T s) := by
    simp [rel, p, stepSwap]
  rw [hprod, map_mul, rename_C, hr, ← mul_assoc, ← map_mul,
    show hook a i.succ 0 * coeff0 (move T) = _ from coeff_move ha hb T, map_add, map_mul,
    show rel T = stepSwap i ∘ T from rfl]
  ring

end SymFun.KnopSahi
