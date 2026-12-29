import StanleyConj.UnionBallotGrids
import Mathlib.Order.Preorder.Finite

/-!
# Cancellation of nonballot coordinate flags

Sections 3–4 of `notes/skew_flag_lr/reflection.md` (29 December 2026).
The first violation determines a unique reflection of the coordinate
flag and a transposition of the Jacobi–Trudi permutation. This is a known
cancellation, with a different choice of the first violation. The note gives
the references.
-/

noncomputable section
namespace UnionCorr.Horizontal.Ballot
open Finset Equiv SymFun
open scoped Classical

/-- Worst-prefix inequalities in every row. -/
def Good (n : ℕ) (A : Grid) := ∀ p < n, ∀ j, j+1 < n → excess A p j ≤ 0

/-- Strip dimensions for the column expansion of Jacobi–Trudi. -/
def dims (ν : YoungDiagram) {n : ℕ} (σ : Perm (Fin n)) (j : Fin n) : ℤ :=
  (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j

/-- A fixed flag together with its determinant term. -/
abbrev Term (μ ν lam : YoungDiagram) (n : ℕ) :=
  Σ σ : Perm (Fin n), Fibre μ lam (dims ν σ)

variable {A : Grid} {μ ν lam : YoungDiagram} {r i n : ℕ}

/-- The first defect exists on every nonballot flag. -/
theorem first_exists (hb : ¬ Good n A) : ∃ x : ℕ × ℕ, First A n x.1 x.2 := by
  unfold Good at hb
  push Not at hb
  let P := fun p => p < n ∧ ∃ j, j+1 < n ∧ 0 < excess A p j
  have hp : ∃ p, P p := hb
  let t := Nat.find hp
  obtain ⟨ht,j,hj,hv⟩ := (Nat.find_spec hp : P t)
  let S := (range n).filter fun k => k+1 < n ∧ 0 < excess A t k
  have hn : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,hv⟩⟩
  obtain ⟨_,hk,he⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨(t,S.max' hn),ht,hk,he,?_,?_⟩
  · intro p hpt k hs
    exact le_of_not_gt fun hv' => Nat.find_min hp hpt ⟨hpt.trans ht,k,hs,hv'⟩
  · intro k hlt hs
    exact le_of_not_gt fun hv' => hlt.not_ge (S.le_max' k
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hs,hv'⟩))

/-- Reflection cannot change the selected index. -/
theorem First.unique {s j : ℕ} (f : First A n r i) (g : First A n s j) :
    r = s ∧ i = j := by
  have he : r = s := le_antisymm
    (le_of_not_gt fun h => g.bad.not_ge (f.before s h j g.letter))
    (le_of_not_gt fun h => f.bad.not_ge (g.before r h i f.letter))
  subst s
  exact ⟨rfl,le_antisymm (le_of_not_gt fun h => f.bad.not_ge (g.larger i h f.letter))
    (le_of_not_gt fun h => g.bad.not_ge (f.larger j h g.letter))⟩

/-- The reflected stage leaves the endpoints and zero padding fixed. -/
theorem fits_reflect (h : Fits μ lam n A) (f : First A n r i) :
    Fits μ lam n (reflect A r i) := by
  refine ⟨interlaces_reflect h.toInterlaces f, ?_, ?_, ?_⟩
  · intro p
    simp [reflect,h.start]
  · intro p j hj
    simp [reflect,ne_of_gt (f.letter.trans_le hj), h.finish p j hj]
  · intro p j hp
    have ht := f.row
    have lo0 : lo A i p = 0 := by simp [lo,h.zero _ _ hp,h.zero (p+1) _ (by omega)]
    have hi0 : hi A i p = 0 := by
      cases p with
      | zero => omega
      | succ p =>
        have hn := h.nonneg p i
        rw [hi,h.zero _ _ hp,min_eq_left hn]
    simp [reflect,middle,show ¬p < r by omega,show p ≠ r by omega,lo0,hi0,h.zero _ _ hp]

/-- Exchange the two letter positions of the first violation. -/
def transposition (f : First A n r i) : Perm (Fin n) :=
  swap ⟨i,Nat.lt_of_succ_lt f.letter⟩ ⟨i+1,f.letter⟩

/-- The exchange of the two unread dimensions is the change
of strip sizes dictated by the partner permutation. -/
theorem mass_partner (h : Fits μ lam n A) (f : First A n r i)
    (σ : Perm (Fin n)) (hd : ∀ j : Fin n, mass A j n = dims ν σ j) (j : Fin n) :
    mass (reflect A r i) j n = dims ν (σ * transposition f) j := by
  let u : Fin n := ⟨i,Nat.lt_of_succ_lt f.letter⟩
  let v : Fin n := ⟨i+1,f.letter⟩
  obtain ⟨ha,hb⟩ := exchange h.toInterlaces f (fun j => h.zero n j le_rfl)
  change _ = dims ν (σ * swap u v) j
  by_cases hu : j = u
  · subst j
    rw [dims, Perm.mul_apply,swap_apply_left]
    change mass _ i n = _
    rw [ha, show mass A (i+1) n = _ from hd v]
    simp [dims,u,v]
    omega
  by_cases hv : j = v
  · subst j
    rw [dims, Perm.mul_apply,swap_apply_right]
    change mass _ (i+1) n = _
    rw [hb, show mass A i n = _ from hd u]
    simp [dims,u,v]
    omega
  have h1 : j.val ≠ i := fun e => hu (Fin.ext e)
  have h2 : j.val ≠ i+1 := fun e => hv (Fin.ext e)
  rw [dims, Perm.mul_apply,swap_apply_of_ne_of_ne hu hv]
  change _ = dims ν σ j
  rw [← hd j]
  simp [mass,reflect,h1,h2]

/-- Only the identity permutation can have a ballot fixed flag. -/
theorem good_perm {σ : Perm (Fin n)} (h : Fits μ lam n A)
    (hd : ∀ j : Fin n, mass A j n = dims ν σ j) (g : Good n A) : σ = 1 := by
  suffices hm : StrictMono σ from DFunLike.ext _ _ (congrFun hm.eq_id)
  cases n with
  | zero => exact fun x => Fin.elim0 x
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hg := g m (by omega) j (by omega)
    have hu := hd j.castSucc
    have hv := hd j.succ
    have ht := h.step m j
    unfold excess at hg
    simp only [dims, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hu hv
    rw [mass_succ] at hu
    by_contra! he
    have hr := ν.rowLen_anti _ _ (Fin.le_def.mp he)
    rw [Fin.le_def] at he
    omega

/-- Determinant sign of a coordinate flag. -/
def weight (t : Term μ ν lam n) : ℚ := ((Perm.sign t.1 : ℤ) : ℚ)

/-- Two terms are partners if related by the reflection at the first defect. -/
def Mate (t u : Term μ ν lam n) : Prop :=
  ∃ r i, ∃ f : First t.2.val n r i,
    u.1 = t.1 * transposition f ∧ u.2.val = reflect t.2.val r i

variable {t u v : Term μ ν lam n}

/-- Every nonballot term has a partner in the same determinant. -/
theorem mate_exists (h : ¬Good n t.2.val) : ∃ u, Mate t u := by
  obtain ⟨⟨r,i⟩,f⟩ := first_exists h
  exact ⟨⟨t.1 * transposition f, reflect t.2.val r i,
    fits_reflect t.2.prop.1 f, mass_partner t.2.prop.1 f t.1 t.2.prop.2⟩,r,i,f,rfl,rfl⟩

/-- The first violation determines the entire partner term. -/
theorem Mate.unique (h : Mate t u) (k : Mate t v) : u = v := by
  obtain ⟨r,i,f,hu,ha⟩ := h
  obtain ⟨s,j,g,hv,hb⟩ := k
  obtain ⟨rfl,rfl⟩ := f.unique g
  have he : u.1 = v.1 := hu.trans hv.symm
  have ht : u.2.val = v.2.val := ha.trans hb.symm
  clear hu hv ha hb
  rcases u with ⟨σ,⟨x,hx⟩⟩
  rcases v with ⟨τ,⟨y,hy⟩⟩
  change σ = τ at he
  change x = y at ht
  subst τ y
  rfl

/-- Reflection is symmetric, including the transposition of the letters. -/
theorem Mate.symm (h : Mate t u) : Mate u t := by
  obtain ⟨r,i,f,hs,ha⟩ := h
  have g : First u.2.val n r i := by
    rw [ha]
    exact first_reflect t.2.prop.1.toInterlaces f
  refine ⟨r,i,g,?_,?_⟩
  · have he : transposition g = transposition f := rfl
    rw [he,hs,mul_assoc,transposition,swap_mul_self,mul_one]
  · rw [ha, reflect_twice]

/-- A paired term violates ballotness. -/
theorem Mate.bad (h : Mate t u) : ¬Good n t.2.val := by
  obtain ⟨r,i,f,_⟩ := h
  exact fun g => f.bad.not_ge (g r f.row i f.letter)

/-- The adjacent transposition reverses the sign. -/
theorem Mate.cancel (h : Mate t u) : weight t + weight u = 0 := by
  obtain ⟨r,i,f,hs,_⟩ := h
  have hn : (⟨i,Nat.lt_of_succ_lt f.letter⟩ : Fin n) ≠ ⟨i+1,f.letter⟩ := by
    intro he
    exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val he)
  simp [weight,hs,transposition,Perm.sign_swap hn]

/-- The determinant contribution of all nonballot coordinate flags vanishes. -/
theorem cancel_bad [Fintype (Term μ ν lam n)] :
    ∑ t : Term μ ν lam n with ¬Good n t.2.val, weight t = 0 := by
  let s := univ.filter (fun t : Term μ ν lam n => ¬Good n t.2.val)
  have h (t : Term μ ν lam n) (ht : t ∈ s) := mate_exists (t := t) (mem_filter.mp ht).2
  let g := fun t ht => (h t ht).choose
  have hg (t) (ht : t ∈ s) : Mate t (g t ht) := (h t ht).choose_spec
  refine sum_involution g ?_ ?_ ?_ ?_
  · exact fun t ht => (hg t ht).cancel
  · intro t ht hn he
    have hc := (hg t ht).cancel
    rw [he] at hc
    exact hn (by linarith)
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _,(hg t ht).symm.bad⟩
  · intro t ht
    have hm : g t ht ∈ s := mem_filter.mpr ⟨mem_univ _,(hg t ht).symm.bad⟩
    exact (hg _ hm).unique (hg t ht).symm

/-- The ballot locus of the prescribed content at the coordinate fixed points. -/
abbrev Locus (μ ν lam : YoungDiagram) (n : ℕ) :=
  {A : Grid // Fits μ lam n A ∧ Good n A ∧ ∀ i : Fin n, mass A i n = ν.rowLen i}

/-- Identify the remaining terms with the ballot locus. -/
def survivors (μ ν lam : YoungDiagram) (n : ℕ) :
    {t : Term μ ν lam n // Good n t.2.val} ≃ Locus μ ν lam n where
  toFun t := ⟨t.val.2.val,t.val.2.prop.1,t.prop,fun i => by
    rw [t.val.2.prop.2 i,good_perm t.val.2.prop.1 t.val.2.prop.2 t.prop]
    simp [dims]⟩
  invFun x := ⟨⟨1,x.val,x.prop.1,fun i => by simp [dims,x.prop.2.2 i]⟩,x.prop.2.1⟩
  left_inv := by
    rintro ⟨⟨σ,⟨A,h,hd⟩⟩,g⟩
    have he : σ = 1 := good_perm h hd g
    subst σ
    rfl
  right_inv _ := rfl

/-- The signed sum of fixed flags reduces to the ordinary cardinality of
the ballot fixed flags. This uses only the flag determinant and reflection. -/
theorem lrCoeff_eq_locus (μ ν lam : YoungDiagram) (hl : lam.length ≤ n) (hv : ν.length ≤ n) :
    lrCoeff μ ν lam = (Nat.card (Locus μ ν lam n) : ℚ) := by
  let (σ : Perm (Fin n)) := Fintype.ofFinite (Fibre μ lam (dims ν σ))
  have he : lrCoeff μ ν lam = ∑ t : Term μ ν lam n, weight t := by
    rw [Fintype.sum_sigma]
    by_cases h : μ ≤ lam
    · rw [← flag_sum_eq_lrCoeff ν h hv]
      refine sum_congr rfl fun σ _ => ?_
      change _ * flagCount μ lam (dims ν σ) = _
      rw [flagCount_card h hl, Nat.card_eq_fintype_card]
      simp [weight,mul_comm]
    · rw [← column_sum μ ν lam hv]
      refine sum_congr rfl fun σ _ => ?_
      change _ * chains (List.ofFn (dims ν σ)) μ lam = _
      rw [chains_eq_card _ _ hl, Nat.card_eq_fintype_card]
      simp [weight,mul_comm]
  rw [he, ← sum_filter_add_sum_filter_not _ (fun t : Term μ ν lam n => Good n t.2.val),
    cancel_bad, add_zero, ← Nat.card_congr (survivors μ ν lam n), Nat.card_eq_fintype_card]
  rw [sum_subtype _ (p := fun t : Term μ ν lam n => Good n t.2.val) (by simp)]
  have hw (t : {t : Term μ ν lam n // Good n t.2.val}) : weight t.val = 1 := by
    rw [weight,good_perm t.val.2.prop.1 t.val.2.prop.2 t.prop]
    simp
  simp [hw]
  all_goals infer_instance

end UnionCorr.Horizontal.Ballot
