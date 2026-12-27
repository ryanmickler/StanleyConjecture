import StanleyConj.HookRibbonInitialCornerChange

/-!
# Specializing from a higher pivot in the last column

Direct proof of the orbit comparison used in Codex,
`bdd_circular_chains.md` §4, proof of Lemma 5 at 52e4bc7 (unpublished).
Instead of extracting the second partial permutation we change the
matrix along a line. The direction uses a column from the rightmost
possible suffix and a row already present whenever the pivot is finite.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Module

variable {p d v : ℕ} {I : Finset (Fin p)} {J : Fin p → Fin p}
  {A : Matrix (Fin p) (Fin p) ℂ} {k c : Fin p}

/-- At row v use that row of A. At the sentinel v = p, insert
an entry in column c alone. In both cases the resulting change
costs no rank in corners extending strictly past v. -/
theorem LastRay.change_row (hk : LastRay I d k c) (h : CornerBound I J d A)
    (hv : v = p ∨ ∃ s : Fin p, s.val = v ∧ A s c ≠ 0) :
    ∃ r : Fin p → ℂ, r c ≠ 0 ∧ (∀ j, c < j → r j = 0) ∧
      ∀ (w : Fin p → ℂ) (z : ℂ) (l u : ℕ), v < u → u ≤ p →
        finrank ℂ (cornerSpace (A + z • vecMulVec w r) l u) ≤
          finrank ℂ (cornerSpace A l u) := by
  rcases hv with rfl|⟨s,rfl,hs⟩
  · exact ⟨Pi.single c 1,by simp,fun _ hj => Pi.single_eq_of_ne hj.ne' _,
      fun _ _ _ _ hlt hle => (hlt.not_ge hle).elim⟩
  · exact ⟨A s,hs,hk.after h s,fun w z l _ hu _ => cornerSpace_change_row hu w z A l⟩

/-- An affine direction preserving every rank bound and creating
a nonzero entry before v for every nonzero parameter. This includes
the case of an initially zero column. -/
theorem LastRay.raise (hk : LastRay I d k c) (h : CornerBound I J d A)
    (hv : v = p ∨ ∃ s : Fin p, s.val = v ∧ A s c ≠ 0)
    (ha : (J k).val < v) (h0 : firstRows p v (A.col c) = 0) :
    ∃ B : Matrix (Fin p) (Fin p) ℂ, ∀ z : ℂ, z ≠ 0 →
      CornerBound I J d (A + z • B) ∧ ∃ i : Fin p, i.val < v ∧ (A + z • B) i c ≠ 0 := by
  obtain ⟨w,hw,hn,hs⟩ := cornerDirection A ha
  obtain ⟨r,hr,he,ht⟩ := hk.change_row h hv
  refine ⟨vecMulVec w r,fun z hz => ⟨?_,?_⟩⟩
  · intro l u hu
    by_cases hl : l ≤ c.val
    · by_cases hvu : v < u
      · exact (ht w z l u hvu hu).trans (h l u hu)
      by_cases hau : (J k).val < u
      · rcases hs l (hl.trans c.isLt.le) with hm|hm
        · exact (Submodule.finrank_mono (cornerSpace_change_col hm r z u)).trans (h l u hu)
        have hle := (hm u (le_of_not_gt hvu)).trans (h l _ (J k).isLt.le)
        refine le_trans (cornerSpace_add_one (A := A) (firstRows p u w) ?_)
          ((Nat.add_le_add_right hle 1).trans (hk.slack hl hau))
        exact fun i _ => ⟨_,firstRows_change A w r z u i⟩
      have hw' : firstRows p u w = 0 := (firstRows_zero _ _).mpr
        fun i hi => (firstRows_zero _ _).mp hw i (by omega)
      apply le_trans _ (h l u hu)
      apply Submodule.finrank_mono
      apply cornerSpace_le
      intro i hi
      rw [firstRows_change,hw',smul_zero,add_zero]
      exact cornerSpace_mem _ _ hi
    · apply le_trans _ (h l u hu)
      apply Submodule.finrank_mono
      apply cornerSpace_le
      intro i hi
      rw [firstRows_change,he _ (show c < i by omega),mul_zero,zero_smul,add_zero]
      exact cornerSpace_mem _ _ hi
  · rw [ne_eq,firstRows_zero] at hn
    push Not at hn
    obtain ⟨i,hi,hwi⟩ := hn
    have he : A i c = 0 := (firstRows_zero _ _).mp h0 i hi
    refine ⟨i,hi,?_⟩
    rw [Matrix.add_apply,he,zero_add,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    exact mul_ne_zero hz (mul_ne_zero hwi hr)

/-- In any family closed under affine specialization, it suffices to
handle the case in which the last available pivot is attained. -/
theorem LastRay.reduce (hk : LastRay I d k c) (h : CornerBound I J d A)
    (P : Matrix (Fin p) (Fin p) ℂ → Prop)
    (hs : ∀ M N, (∀ z : ℂ, z ≠ 0 → P (M + z • N)) → P M)
    (hp : ∀ M, CornerBound I J d M → M (J k) c ≠ 0 → P M) : P A := by
  suffices ∀ n : ℕ, ∀ M, CornerBound I J d M →
      (n = p ∨ ∃ i : Fin p, i.val = n ∧ M i c ≠ 0) → P M from this p A h (Or.inl rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hm hn
    by_cases he : M (J k) c = 0
    · by_cases hz : firstRows p n (M.col c) = 0
      · have hlt : (J k).val < n := by
          rcases hn with rfl|⟨i,rfl,hi⟩
          · exact (J k).isLt
          have hle : J k ≤ i := le_of_not_gt fun h' =>
            hi ((firstRows_zero _ _).mp (hk.before hm) i h')
          exact hle.lt_of_ne (fun h' => hi (h' ▸ he))
        obtain ⟨B,hB⟩ := hk.raise hm hn hlt hz
        apply hs _ B
        intro z hzne
        obtain ⟨hb,i,hi,hic⟩ := hB z hzne
        exact ih i.val hi _ hb (Or.inr ⟨i,rfl,hic⟩)
      · rw [firstRows_zero] at hz
        push Not at hz
        obtain ⟨i,hi,hic⟩ := hz
        exact ih i.val hi _ hm (Or.inr ⟨i,rfl,hic⟩)
    · exact hp M hm he

end SymFun.HookRibbon.Circular
