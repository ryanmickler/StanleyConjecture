import StanleyConj.HookRibbonLargeLinkReindex
import StanleyConj.HookRibbonLargeLinkAlternate

/-!
# The active overlap test in consecutive ranks

For the connected case of GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6 (unpublished), relabel the
actual endpoint order, the exterior return and both omitted letters
by the ranks of the X inputs. Keep all legal patterns, including
any that need not lift to the given grid.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

/-- Position of an X of rank `i`. -/
def smallX (h i : ℕ) := 2*i+h

/-- Position of the Y matching X of rank `i`. -/
def smallY (h : ℕ) (w : ℕ → ℕ) (i : ℕ) := 2*w i+1-h

/-- A test on two permutations of at most six names and one root.
The first permutation gives Y ranks in X order, and the second gives
the new X rank reached from each original partner Y. The input
diagram has no isolates and the exterior matching is planar. -/
def SmallTest : Prop :=
  ∀ n h : ℕ, 4 ≤ n → n ≤ 6 → h ≤ 1 →
    ∀ w r : ℕ → ℕ, Set.BijOn w ↑(range n) ↑(range n) → Set.BijOn r ↑(range n) ↑(range n) →
    (∀ i ∈ range n, ∃ j ∈ range n, ¬ uncrossed (smallX h i) (smallY h w i)
      (smallX h j) (smallY h w j)) →
    (∀ i ∈ range n, ∀ j ∈ range n, uncrossed (smallX h (r i)) (smallY h w i)
      (smallX h (r j)) (smallY h w j)) →
    ∀ root ∈ range n, Pattern.Overlap (range n) (smallX h) (smallY h w) r root

variable {V : Finset ℕ} {X Y r : ℕ → ℕ} {h root : ℕ}

/-- Extend the X numbering to a permutation of natural numbers.
This makes renaming transpositions and iterating the return global
identities. Only the values on the finite set are prescribed. -/
theorem Alternating.reindex (H : Alternating V X Y h) :
    ∃ (e : Perm ℕ) (w : ℕ → ℕ), Set.BijOn w ↑(range V.card) ↑(range V.card) ∧
      Reindex V (range V.card) X Y (smallX h) (smallY h w) e := by
  obtain ⟨e,m⟩ := Perm.exists_extending_pair (fun i : ↥V => i.val)
    (fun i => number V X i.val) Subtype.val_injective
    (fun i j eq => Subtype.ext (H.x.2.1 i.2 j.2 eq))
  have he (i : ℕ) (hi : i ∈ V) : e i = number V X i := m ⟨i,hi⟩
  have bij : Set.BijOn e ↑V ↑(range V.card) := H.x.congr fun i hi => (he i hi).symm
  let w := number V Y ∘ e.symm
  have hw (i : ℕ) : w (e i) = number V Y i := by simp [w]
  refine ⟨e,w,H.y.comp bij.equiv_symm,bij,?_,?_,?_,?_⟩
  · intro i hi j hj
    rw [H.xx _ hi _ hj,smallX,smallX,he i hi,he j hj]
    omega
  · intro i hi j hj
    rw [H.yy _ hi _ hj,smallY,smallY,hw i,hw j]
    have := H.flag
    omega
  · intro i hi j hj
    rw [H.xy _ hi _ hj,smallX,smallY,he i hi,hw j]
  · intro i hi j hj
    rw [H.yx _ hi _ hj,smallY,smallX,hw i,he j hj]


/-- Transfer the bounded test to the original positions, with the
root and the exterior permuted by the same numbering. -/
theorem Alternating.overlap (H : Alternating V X Y h) (test : SmallTest)
    (lo : 4 ≤ V.card) (hi : V.card ≤ 6) (bij : Set.BijOn r ↑V ↑V)
    (cross : ∀ i ∈ V, ∃ j ∈ V, ¬ uncrossed (X i) (Y i) (X j) (Y j))
    (pl : ∀ i ∈ V, ∀ j ∈ V, uncrossed (Y i) (X (r i)) (Y j) (X (r j)))
    (cut : root ∈ V) : Pattern.Overlap V X Y r root := by
  obtain ⟨e,w,hw,R⟩ := H.reindex
  apply R.overlap
  refine test _ _ lo hi H.flag w _ hw (R.bij.comp (bij.comp R.bij.equiv_symm)) ?_ ?_
    _ (R.bij.1 cut)
  · intro x hx
    obtain ⟨i,mi,rfl⟩ := R.bij.2.2 hx
    obtain ⟨j,mj,n⟩ := cross _ mi
    exact ⟨e j,R.bij.1 mj,fun u => n ((R.uncross mi mi mj mj).mpr u)⟩
  · intro x hx y hy
    obtain ⟨i,mi,rfl⟩ := R.bij.2.2 hx
    obtain ⟨j,mj,rfl⟩ := R.bij.2.2 hy
    simp only [Function.comp_apply,symm_apply_apply]
    apply (R.uncross (bij.1 mi) mi (bij.1 mj) mj).mp
    have l := pl i mi j mj
    unfold uncrossed insideArc at l ⊢
    tauto

variable {p a b : ℕ} {s : Bool} {T F : Finset (Site p)}
  {U : Finset (Finset (Site p))} {d : Bool → ℕ → Bool × ℕ}
  {z : Slot p} {σ : Perm (Slot p)} {ρ : Slot p → ℕ}

/-- **Connected case on actual grids.** It suffices to check
`SmallTest` and to supply a planar exterior on the full extended line
of any one completion. All inactive paths have been removed. -/
theorem ActiveCut.overlap_of_connected (A : ActiveCut U T s a d z)
    (H : ShortGrid U T s a b) (test : SmallTest)
    (hf : F ∈ U) (sub : T ⊆ F) (read : ReadsSlots d F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot p)))
    (full : Hits (extendedInputs p a) (selected z s) σ ρ)
    (pl : ∀ i ∈ extendedInputs p a, ∀ j ∈ extendedInputs p a, i ≠ j →
      uncrossed (yEnd T s i) (Xcoord p (fromExit T s d z ρ i))
        (yEnd T s j) (Xcoord p (fromExit T s d z ρ j)))
    (conn : OneComponent (chordGraph T s a) (active T s a)) :
    Pattern.Overlap (active T s a) (Xcoord p) (yEnd T s) A.returnMap A.root := by
  obtain ⟨_,alt⟩ := H.alternating conn
  refine alt.overlap test H.bounds.1 H.bounds.2 (A.restrict H hf sub read cy full).active ?_
    (A.planar H hf sub read cy full pl conn) ((A.common _ hf sub _ read).mem z)
  intro i hi
  obtain ⟨j,e⟩ := mem_active.mp hi
  exact ⟨j,mem_active.mpr ⟨i,e.symm⟩,e.2.2.2.1⟩

end SymFun.HookRibbon.Circular.Tours.LargeLink
