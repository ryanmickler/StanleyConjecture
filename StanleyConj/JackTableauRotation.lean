import StanleyConj.JackTableauRecursion

/-!
# Rotation of nonsymmetric Jack tableaux

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 5.3, pp. 13–15. The
rotation `KnopInterp.unstar` moves the first row to the end and inserts a cell on its left.
The first-column condition forces the largest label at the new cell, which contributes one
twisted hook.
-/

noncomputable section
open scoped Classical
open KnopInterp Finset MvPolynomial
namespace SymFun.KnopSahi
local notation "K" => RatFunc ℚ
variable {n : ℕ} (a : Fin (n+1) → ℕ)

local notation "R" => Equiv.symm (finRotate (n + 1))

/-- Under rotation the top row goes to the bottom and gains one cell.
Every other row moves up without changing length. -/
private theorem unstar_row_length (i : Fin (n+1)) :
    (i = 0 ∧ R i = Fin.last n ∧ unstar a (R i) = a i + 1) ∨
    (i ≠ 0 ∧ (R i).val + 1 = i.val ∧ unstar a (R i) = a i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : R 0 = Fin.last n := (finRotate (n+1)).symm_apply_eq.mpr ((finRotate_last (n := n)).symm)
    simp [h, unstar]
  · have h : R j.succ = j.castSucc := (finRotate (n+1)).symm_apply_eq.mpr (by simp)
    simp [h, unstar]

/-- The twisted hook of every old cell is unchanged under `Φ`. The first row moves to the end
and its column indices increase by one, exchanging the two leg comparisons for that row. -/
theorem hook_rotate (i : Fin (n+1)) (j : ℕ) :
    hook (unstar a) (R i) (j + if i = 0 then 1 else 0) = hook a i j := by
  have harm : unstar a (R i) - (j + if i = 0 then 1 else 0) = a i - j := by
    have := unstar_row_length a i
    split_ifs <;> omega
  unfold hook
  rw [harm, ← Equiv.sum_comp R (legTerm (unstar a) _ _)]
  congr 3
  apply sum_congr rfl
  intro k _
  have hi := unstar_row_length a i
  have hk := unstar_row_length a k
  have hl : (Fin.last n).val = n := rfl
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  simp only [legTerm]
  split_ifs <;> omega

/-- The extra cell of Φa, in the first column of its last row. -/
def newBox : Box (unstar a) :=
  ⟨Fin.last n, ⟨0, Nat.pos_of_ne_zero (unstar_last a)⟩⟩

/-- The injection of the original diagram into the rotated one. -/
def rotateBox (s : Box a) : Box (unstar a) :=
  ⟨R s.1, ⟨s.2.val + if s.1 = 0 then 1 else 0, by
    have := unstar_row_length a s.1
    have := s.2.isLt
    split_ifs <;> omega⟩⟩

/-- The new cell and the rotated old cells partition the diagram of Φa. -/
def rotation : Option (Box a) ≃ Box (unstar a) := by
  let f : Option (Box a) → Box (unstar a) := fun x => x.elim (newBox a) (rotateBox a)
  have hne (s : Box a) : newBox a ≠ rotateBox a s := by
    intro he
    have hr : Fin.last n = R s.1 := congrArg Sigma.fst he
    have hj : 0 = s.2.val + if s.1 = 0 then 1 else 0 :=
      congrArg (fun t : Box (unstar a) => t.2.val) he
    have hz : s.1 = 0 := by rw [← (finRotate (n+1)).apply_symm_apply s.1, ← hr, finRotate_last]
    simp [hz] at hj
  have hinj : Function.Injective f := by
    rintro (_ | s) (_ | t) h
    · rfl
    · exact (hne t h).elim
    · exact (hne s h.symm).elim
    · have hr : s.1 = t.1 := (R).injective (congrArg Sigma.fst h)
      have hj : s.2.val + (if s.1 = 0 then 1 else 0) =
          t.2.val + (if t.1 = 0 then 1 else 0) :=
        congrArg (fun u : Box (unstar a) => u.2.val) h
      rw [show (if s.1 = 0 then 1 else 0) = (if t.1 = 0 then 1 else 0) by rw [hr]] at hj
      exact congrArg some (box_ext hr (Nat.add_right_cancel hj))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩)
  have hsz := size_star (unstar_last a)
  rw [star_unstar] at hsz
  simp only [Box, Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
  exact hsz

/-- Each old cell maps to the row above it, with one extra column for
the former top row. -/
@[simp] theorem rotation_some (s : Box a) : rotation a (some s) = rotateBox a s := rfl

/-- The added position in the rotated diagram is the new first cell. -/
@[simp] theorem rotation_none : rotation a none = newBox a := rfl

/-- The labeling after rotating the rows and the alphabet. -/
def rotateLabels (T : Box a → Fin (n+1)) : Box (unstar a) → Fin (n+1) :=
  fun s => (rotation a).symm s |>.elim (Fin.last n) (fun t => R (T t))

/-- The rotated basement forces the label of the inserted cell. -/
@[simp] theorem rotateLabels_new (T : Box a → Fin (n+1)) :
    rotateLabels a T (newBox a) = Fin.last n := by
  unfold rotateLabels
  rw [← rotation_none, Equiv.symm_apply_apply]
  rfl

/-- The labels of the old cells are shifted by the inverse cycle. -/
@[simp] theorem rotateLabels_old (T : Box a → Fin (n+1)) (s : Box a) :
    rotateLabels a T (rotateBox a s) = R (T s) := by
  unfold rotateLabels
  rw [← rotation_some, Equiv.symm_apply_apply]
  rfl

/-- Rotation preserves the attack relation among the original cells. -/
private theorem attacks_rotate (s t : Box a) :
    Attacks (rotateBox a s) (rotateBox a t) ↔ Attacks s t := by
  have hs := unstar_row_length a s.1
  have ht := unstar_row_length a t.1
  have hl : (Fin.last n).val = n := rfl
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  simp only [Attacks, rotateBox]
  split_ifs <;> omega

/-- A cell attacking the new one comes from column zero below the old
first row. A zero label at such a cell was forbidden by the basement. -/
private theorem attacks_new (s : Box a) :
    Attacks (newBox a) (rotateBox a s) ↔ s.2.val = 0 ∧ s.1 ≠ 0 := by
  have hs := unstar_row_length a s.1
  have hl : (Fin.last n).val = n := rfl
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  let j := s.2.val + if s.1 = 0 then 1 else 0
  change (Fin.last n < R s.1 ∧ (0 = j ∨ j = 0 + 1)) ∨
    (R s.1 < Fin.last n ∧ (j = 0 ∨ 0 = j + 1)) ↔ _
  have hnot := (Fin.le_last (R s.1)).not_gt
  by_cases h : s.1 = 0
  · have he : R s.1 = Fin.last n := (hs.resolve_right fun t => t.1 h).2.1
    rw [he]
    simp [h]
  · have he : R s.1 < Fin.last n := by
      have hval := (hs.resolve_left fun t => h t.1).2.1
      omega
    simp only [hnot, he, false_and, false_or, true_and]
    simp [j, h]

/-- For every old cell the label of its left neighbor rotates by the same permutation as its
own label. The new cell supplies the rotated basement label for the former first row. -/
private theorem left_rotate (T : Box a → Fin (n+1)) (s : Box a) :
    leftLabel (rotateLabels a T) (rotateBox a s) = R (leftLabel T s) := by
  have hr : (rotateBox a s).1 = R s.1 := rfl
  have hj : (rotateBox a s).2.val = s.2.val + if s.1 = 0 then 1 else 0 := rfl
  unfold leftLabel
  split_ifs with h h' h'
  · exact hr
  · omega
  · have hz : s.1 = 0 := by split_ifs at hj <;> omega
    have he : R s.1 = Fin.last n := by
      rw [hz]
      exact (finRotate (n+1)).symm_apply_eq.mpr (finRotate_last (n := n)).symm
    rw [he, ← rotateLabels_new a T]
    apply congrArg (rotateLabels a T)
    apply box_ext
    · exact hr.trans he
    simp only [hz, if_true] at hj
    change (rotateBox a s).2.val - 1 = 0
    omega
  · rw [← rotateLabels_old a T]
    apply congrArg (rotateLabels a T)
    apply box_ext
    · rfl
    change (rotateBox a s).2.val - 1 = s.2.val - 1 + if s.1 = 0 then 1 else 0
    omega

/-- Each first-column label is at least its row index, as required by Knop–Sahi §5(c), p. 12.
-/
def Basement {m : ℕ} {b : Fin m → ℕ} (T : Box b → Fin m) : Prop :=
  ∀ s, s.2.val = 0 → s.1 ≤ T s

/-- The nonzero terms of the tableau sum are precisely the 0-admissible
labelings, since every twisted hook is nonzero in the parameter field. -/
theorem coeff0_ne_iff {m : ℕ} {b : Fin m → ℕ} (T : Box b → Fin m) :
    coeff0 T ≠ 0 ↔ Proper T ∧ Basement T := by
  by_cases h : Proper T
  · rw [coeff0, if_pos h, prod_ne_zero_iff, and_iff_right h]
    simp only [Basement, mem_univ, forall_const]
    apply forall_congr'
    intro s
    unfold factor
    split_ifs <;> simp_all only [hook_ne_zero, one_ne_zero, ne_eq, not_true_eq_false,
      not_false_eq_true] <;> grind
  · simp [coeff0, h]

/-- A rotated labeling is 0-admissible exactly when the original labeling is. Attacks on the
new cell account for the old restriction on label zero, and the other first-column
inequalities shift by one. -/
private theorem admissible_rotate_iff (T : Box a → Fin (n+1)) :
    Proper (rotateLabels a T) ∧ Basement (rotateLabels a T) ↔ Proper T ∧ Basement T := by
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  have hl : (Fin.last n).val = n := rfl
  have hzero : R 0 = Fin.last n :=
    (finRotate (n+1)).symm_apply_eq.mpr (finRotate_last (n := n)).symm
  constructor
  · rintro ⟨hp, hb⟩
    constructor
    · intro s t hat he
      apply hp _ _ ((attacks_rotate a s t).mpr hat)
      simp [he]
    · intro s hj
      by_cases hs : s.1 = 0
      · rw [hs]; exact Fin.zero_le _
      have hne : T s ≠ 0 := by
        intro he
        apply hp _ _ ((attacks_new a s).mpr ⟨hj, hs⟩)
        simp [he, hzero]
      have h := hb (rotateBox a s) (by simp [rotateBox, hj, hs])
      rw [rotateLabels_old] at h
      change R s.1 ≤ R (T s) at h
      have := unstar_row_length a s.1
      have := unstar_row_length a (T s)
      omega
  · rintro ⟨hp, hb⟩
    have hnew (s : Box a) (hat : Attacks (newBox a) (rotateBox a s)) :
        rotateLabels a T (newBox a) ≠ rotateLabels a T (rotateBox a s) := by
      obtain ⟨hj, hs⟩ := (attacks_new a s).mp hat
      rw [rotateLabels_new, rotateLabels_old, ← hzero, (R).injective.ne_iff]
      have := hb s hj
      omega
    constructor
    · intro u v
      obtain ⟨(_ | s), rfl⟩ := (rotation a).surjective u <;>
        obtain ⟨(_ | t), rfl⟩ := (rotation a).surjective v
      · simp [Attacks]
      · exact hnew t
      · intro hat
        exact (hnew s (Or.symm hat)).symm
      · rw [rotation_some, rotation_some, attacks_rotate, rotateLabels_old, rotateLabels_old]
        exact fun hat => (R).injective.ne (hp s t hat)
    · intro u
      obtain ⟨(_ | s), rfl⟩ := (rotation a).surjective u
      · rw [rotation_none, rotateLabels_new]; exact fun _ => Fin.le_last _
      · rw [rotation_some, rotateLabels_old]
        intro h
        change (s.2.val + if s.1 = 0 then 1 else 0) = 0 at h
        change R s.1 ≤ R (T s)
        have := hb s
        have := unstar_row_length a s.1
        have := unstar_row_length a (T s)
        split_ifs at h
        omega

/-- The inserted box is 0-critical. All remaining factors agree under
rotation, and a forbidden labeling has zero weight on both sides. -/
private theorem coeff_rotate (T : Box a → Fin (n+1)) :
    coeff0 (rotateLabels a T) = hook (unstar a) (Fin.last n) 0 * coeff0 T := by
  by_cases h : Proper T ∧ Basement T
  · obtain ⟨hp, hb⟩ := (admissible_rotate_iff a T).mpr h
    rw [coeff0, if_pos hp, coeff0, if_pos h.1, ← Equiv.prod_comp (rotation a),
      Fintype.prod_option, rotation_none]
    have hnew : factor (rotateLabels a T) (newBox a) = hook (unstar a) (Fin.last n) 0 := by
      simp [factor, leftLabel, show (newBox a).1 = Fin.last n from rfl,
        show (newBox a).2.val = 0 from rfl]
    rw [hnew]
    congr 1
    refine prod_congr rfl fun s _ => ?_
    have hok {m : ℕ} {b : Fin m → ℕ} {U : Box b → Fin m} (hu : Basement U) (t : Box b) :
        ¬ (t.2.val = 0 ∧ U t < t.1) := fun ht => (hu t ht.1).not_gt ht.2
    rw [rotation_some, factor, if_neg (hok hb _), factor, if_neg (hok h.2 _),
      rotateLabels_old, left_rotate]
    simp only [(R).injective.eq_iff, rotateBox, hook_rotate]
  · have ht := not_ne_iff.mp (mt (coeff0_ne_iff T).mp h)
    have hu := not_ne_iff.mp
      (mt ((coeff0_ne_iff (rotateLabels a T)).trans (admissible_rotate_iff a T)).mp h)
    rw [ht, hu, mul_zero]

/-- For every composition `a` with at least one row, `F′_{Φa} = d Φ(F′_a)`, where `d` is the
first hook of the new last row. This is the creation step of the nonsymmetric tableau formula.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 5.3, p. 13, with proof
on pp. 14–15. -/
theorem knop_sahi1996_lem_5_3_tableau_rotation :
    tableauF (unstar a) = C (hook (unstar a) (Fin.last n) 0) * raise (tableauF a) := by
  have hi : Function.Injective (rotateLabels a) := by
    intro T U he
    funext s
    have h := congrFun he (rotateBox a s)
    rwa [rotateLabels_old, rotateLabels_old, (R).injective.eq_iff] at h
  unfold tableauF raise
  rw [map_sum, mul_sum, mul_sum]
  symm
  -- A filling outside the image must violate the basement condition at the new cell.
  apply Fintype.sum_of_injective _ hi
  · intro U hu
    have hz : coeff0 U = 0 := by
      by_contra hn
      have hb := ((coeff0_ne_iff U).mp hn).2
      apply hu
      refine ⟨fun s => finRotate (n+1) (U (rotateBox a s)), ?_⟩
      funext t
      obtain ⟨(_ | s), rfl⟩ := (rotation a).surjective t
      · rw [rotation_none, rotateLabels_new]
        exact le_antisymm (hb (newBox a) rfl) (Fin.le_last _)
      · simp
    rw [hz, map_zero, zero_mul]
  · intro T
    rw [coeff_rotate, ← Equiv.prod_comp (rotation a) (fun s => X (rotateLabels a T s)),
      Fintype.prod_option]
    simp only [rotation_none, rotation_some, rotateLabels_new, rotateLabels_old, map_mul,
      rename_C, map_prod, rename_X]
    ring

end SymFun.KnopSahi
