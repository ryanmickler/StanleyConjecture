import StanleyConj.HookRibbonLiftCuts
import Mathlib.Data.Finset.Sort

/-!
# The three moving predecessors

For the line of `shelling.md` at `787214f`, §2, the preceding points for
each of the two moving blocks can be read from the preceding points of
their union. Exchange the outputs at the two cuts and leave all other
outputs unchanged. The three cuts of the common refinement then give
three possible triples.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U D : Finset ℕ} {x y f g : ℕ → ℕ} {i j k : ℕ}

/-- Block names may be chosen to agree off the moving set without
changing the cyclic predecessor. -/
theorem Predecessor.rename (h : Predecessor A x i j) (hi : i ∈ A)
    (same : Same A x y) : Predecessor A y i j :=
  ⟨h.1,(same hi h.1).mp h.2.1,fun t ht e => h.2.2 t ht ((same hi ht).mpr e)⟩

/-- The noncrossing test also depends only on the partition. -/
theorem NC.rename (h : NC A x) (same : Same A x y) : NC A y := by
  intro i j k l hi hj hk hl a b c e d
  exact (same hi hj).mp (h hi hj hk hl a b c ((same hi hk).mpr e) ((same hj hl).mpr d))

/-- Off the moving set, the two cyclic predecessors agree. -/
theorem SameOff.pred_eq (h : SameOff A U x y) (hi : i ∈ A) (out : i ∉ U)
    (s : Predecessor A x i j) (t : Predecessor A y i k) : j = k := by
  have jn : j ∉ U := fun m => out ((h.first hi s.1 s.2.1).mpr m)
  have kn : k ∉ U := fun m => out ((h.second hi t.1 t.2.1).mpr m)
  obtain ⟨a,b⟩ := s.2.2 k t.1 (by rw [h.eq i hi out,h.eq k t.1 kn,t.2.1])
  obtain ⟨c,d⟩ := t.2.2 j s.1 (by rw [← h.eq i hi out,← h.eq j s.1 jn,s.2.1])
  omega

/-- If the previous moving point is in the same block, it is also
the previous point of that block. -/
theorem Predecessor.eq_back (s : Predecessor A x i j) (hi : i ∈ U)
    (sub : U ⊆ A) (cl : Closed A U x) (no : i ∉ cuts U x) : j = back U i := by
  have hj := (cl (sub hi) s.1 s.2.1).mp hi
  have e : x i = x (back U i) :=
    Classical.byContradiction fun ne => no (mem_filter.mpr ⟨hi,Ne.symm ne⟩)
  obtain ⟨a,b⟩ := s.2.2 _ (sub (back_mem hi)) e
  obtain ⟨c,d⟩ := back_order hi hj
  omega

/-- At either of exactly two cuts the block predecessor must be the
preceding point at the other cut. Injectivity excludes all uncut points. -/
theorem pred_at_cut (sub : U ⊆ A) (cl : Closed A U x)
    (pred : ∀ t ∈ A, Predecessor A x t (f t)) (inj : Set.InjOn f A)
    (two : cuts U x = {i,j}) : f i = back U j := by
  obtain ⟨hi,ne⟩ := mem_filter.mp (show i ∈ cuts U x by rw [two]; simp)
  have s := pred _ (sub hi)
  have hu := (cl (sub hi) s.1 s.2.1).mp hi
  have h : f i ∈ U.image (back U) := by
    rw [back_image (Subset.refl U) (fun _ => back_mem)]
    exact hu
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  have zi : z ≠ i := by
    rintro rfl
    exact ne ((congrArg x e).trans s.2.1.symm)
  have cut : z ∈ cuts U x := by
    by_contra no
    exact zi (inj (sub hz) (sub hi) (((pred z (sub hz)).eq_back hz sub cl no).trans e))
  rw [two,mem_insert,mem_singleton] at cut
  exact e.symm.trans (congrArg _ (cut.resolve_left zi))

/-- Sort a set of three cuts starting at the distinguished linear cut. -/
theorem sorted_cuts (size : D.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ D = {i,j,k} := by
  let e := D.orderEmbOfFin size
  have ij : e 0 < e 1 := e.strictMono (by decide)
  have jk : e 1 < e 2 := e.strictMono (by decide)
  refine ⟨_,_,_,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset (D.orderEmbOfFin_mem size 0)
      (insert_subset (D.orderEmbOfFin_mem size 1)
        (singleton_subset_iff.mpr (D.orderEmbOfFin_mem size 2)))
  · rw [size]
    exact le_of_eq (card_eq_three.mpr
      ⟨_,_,_,ij.ne,(ij.trans jk).ne,jk.ne,rfl⟩).symm

/-- The moving points have three common cuts in increasing order. -/
theorem Line.sorted (h : Line A U x y) :
    ∃ i j k, i < j ∧ j < k ∧ i ∈ U ∧ j ∈ U ∧ k ∈ U ∧
      cuts U x ∪ cuts U y = {i,j,k} := by
  have n := h.2.card_cuts (by rw [h.1.three]; decide)
  obtain ⟨i,j,k,ij,jk,e⟩ := sorted_cuts (n.trans h.1.three)
  have sub : ({i,j,k} : Finset ℕ) ⊆ U := e ▸ (show cuts U (joint x y) ⊆ U from filter_subset _ _)
  exact ⟨_,_,_,ij,jk,sub (by simp),sub (by simp),sub (by simp),(cuts_joint _ _ _).symm.trans e⟩

/-- A two-element subset of three distinct points consists of one
of the three pairs. -/
theorem cut_pairs (ij : i < j) (jk : j < k) (size : D.card = 2)
    (sub : D ⊆ {i,j,k}) : D = {i,j} ∨ D = {i,k} ∨ D = {j,k} := by
  have pair {r s : ℕ} (ne : r ≠ s) (hr : r ∈ D) (hs : s ∈ D) : D = {r,s} :=
    (eq_of_subset_of_card_le (insert_subset hr (singleton_subset_iff.mpr hs))
      (le_of_eq (size.trans (card_pair ne).symm))).symm
  by_cases hi : i ∈ D
  · by_cases hj : j ∈ D
    · exact Or.inl (pair ij.ne hi hj)
    exact Or.inr (Or.inl (eq_of_subset_of_card_le
      (fun t ht => by
        have := sub ht
        simp only [mem_insert,mem_singleton] at this ⊢
        exact this.imp_right fun e => e.resolve_left (fun eq => hj (eq ▸ ht)))
      (le_of_eq ((card_pair (ij.trans jk).ne).trans size.symm))))
  exact Or.inr (Or.inr (eq_of_subset_of_card_le
    (fun t ht => (mem_insert.mp (sub ht)).resolve_left (fun eq => hi (eq ▸ ht)))
    (le_of_eq ((card_pair jk.ne).trans size.symm))))

/-- The three possible output triples of a two-block regrouping,
in the order of the three common cuts i, j, k. -/
theorem pred_triples (sub : U ⊆ A) (cl : Closed A U x) (two : count x U = 2)
    (nc : NC A x) (pred : ∀ t ∈ A, Predecessor A x t (f t)) (inj : Set.InjOn f A)
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (ij : i < j) (jk : j < k)
    (inc : cuts U x ⊆ {i,j,k}) :
    (f i = back U j ∧ f j = back U i ∧ f k = back U k) ∨
    (f i = back U k ∧ f j = back U j ∧ f k = back U i) ∨
    (f i = back U i ∧ f j = back U k ∧ f k = back U j) := by
  unfold count at two
  have size := ((nc.two_arcs sub two).card_cuts (by rw [two]; decide)).trans two
  have ex {r s : ℕ} (h : cuts U x = {r,s}) :=
    And.intro (pred_at_cut sub cl pred inj h)
      (pred_at_cut sub cl pred inj (h.trans (pair_comm _ _)))
  have fix {r : ℕ} (hr : r ∈ U) := (pred r (sub hr)).eq_back hr sub cl
  rcases cut_pairs ij jk size inc with h | h | h
  · exact Or.inl ⟨(ex h).1,(ex h).2,fix hk (by simp [h,(ij.trans jk).ne',jk.ne'])⟩
  · exact Or.inr (Or.inl ⟨(ex h).1,fix hj (by simp [h,ij.ne',jk.ne]),(ex h).2⟩)
  · exact Or.inr (Or.inr ⟨fix hi (by simp [h,ij.ne,(ij.trans jk).ne]),ex h⟩)

end SymFun.HookRibbon.Circle
