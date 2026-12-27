import StanleyConj.HookRibbonInitialSplitDegree

/-!
# Partitioning the supported entries of a window into antichains

For the single-rectangle argument of Codex, `bdd_circular_facets.md` §2,
Lemma 3 at 52e4bc7 (unpublished). Use the maximum chain length strictly
preceding a cell as its zero-based layer. This works for every support,
including empty ones.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p q : ℕ} {W : RankWindow p} {S : Finset (LSite p)}

/-- Adjoin a cell beyond both coordinates of the current chain. -/
theorem IsChain.append_cell {t : Bool} {C : Finset (LSite p)} (hc : IsChain t C)
    {x : LSite p} (ht : x.col = t) (hl : ∀ y ∈ C, y.tgt < x.tgt ∧ y.src < x.src) :
    IsChain t (insert x C) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ht
    · exact hc.1 _ hy
  · intro y hy z hz he
    rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
    · rfl
    · exact ((hl _ hz').2.ne' he).elim
    · exact ((hl _ hy').2.ne he).elim
    · exact hc.2.1 _ hy' _ hz' he
  · intro y hy z hz he
    rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
    · exact (lt_irrefl _ he).elim
    · exact ((hl _ hz').2.not_gt he).elim
    · exact (hl _ hy').1
    · exact hc.2.2 _ hy' _ hz' he

namespace RankWindow

/-- Entries of S within the window. -/
def cells (W : RankWindow p) (S : Finset (LSite p)) :=
  S.filter fun x => x.col = W.t ∧ x.tgt.val < W.rows ∧ W.l ≤ x.src.val ∧ x.src.val < W.cols

/-- The support satisfies the prescribed chain bound. -/
def Fits (W : RankWindow p) (S : Finset (LSite p)) : Prop :=
  ∀ C ⊆ W.cells S, IsChain W.t C → C.card ≤ W.r

/-- Chain depth strictly below and to the left of a cell. -/
def depth (W : RankWindow p) (S : Finset (LSite p)) (i j : Fin p) :=
  chainLenFrom ((W.cells S).filter fun y => y.tgt < i ∧ y.src < j) W.t 0

/-- The chain witnessing the depth can be extended by the cell. -/
theorem depth_succ {x : LSite p} (hx : x ∈ W.cells S) :
    ∃ C ⊆ W.cells S, IsChain W.t C ∧ C.card = W.depth S x.tgt x.src + 1 ∧
      ∀ y ∈ C, y.tgt ≤ x.tgt ∧ y.src ≤ x.src := by
  obtain ⟨C,hc,ht,_,he⟩ := Tours.longest
    ((W.cells S).filter fun y => y.tgt < x.tgt ∧ y.src < x.src) W.t 0
  have hl (y) (hy : y ∈ C) := (mem_filter.mp (hc hy)).2
  have hn : x ∉ C := fun h => (lt_irrefl _ (hl x h).1)
  refine ⟨insert x C,insert_subset hx (hc.trans (filter_subset _ _)),
    ht.append_cell (mem_filter.mp hx).2.1 hl,by rw [card_insert_of_notMem hn,he]; rfl,?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|h
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨(hl _ h).1.le,(hl _ h).2.le⟩

/-- Cells in any one layer are an antichain. -/
theorem depth_antichain (W : RankWindow p) (S : Finset (LSite p)) (k : ℕ) :
    GridAntichain (fun i j => ∃ x ∈ W.cells S,
      x.tgt = i ∧ x.src = j ∧ W.depth S i j = k) := by
  rintro i j i' j' ⟨x,hx,rfl,rfl,rfl⟩ ⟨_,_,rfl,rfl,he⟩ hi
  by_contra! hj
  obtain ⟨C,hc,ht,hcard,hl⟩ := depth_succ hx
  apply Nat.not_succ_le_self (W.depth S x.tgt x.src)
  rw [Nat.succ_eq_add_one,← hcard,← he]
  apply Tours.le_longest _ ht (fun _ _ => Nat.zero_le _)
  intro z hz
  exact mem_filter.mpr ⟨hc hz,(hl _ hz).1.trans_lt hi,(hl _ hz).2.trans_lt hj⟩

/-- The antichain substitution applies to the actual variables in
the window of either block, with characteristic greater than p. -/
theorem Fits.avoids [Fact q.Prime] [Nonempty (NCoord p)] (h : W.Fits S) (hq : p < q) :
    let T := S.image (lineCoord true)
    AvoidsPlane (sqOrder T) T (W.relations (Matrix.of fun i j =>
      (X (sqCell W.t i j) : MvPolynomial (NCoord p) (ZMod q)))) := by
  intro T
  apply W.avoids (sqCell W.t) ((W.pr.trans W.hr).trans_lt hq)
    (fun _ _ _ _ he => (sqCell_eq.mp he).2) (sqOrder_degree T) (sqOrder_monge T W.t)
    (fun k i j => ∃ x ∈ W.cells S, x.tgt = i ∧ x.src = j ∧ W.depth S i j = k.val)
    (fun k => W.depth_antichain S k.val)
  intro i j hi hl hu he
  obtain ⟨x,hx,he⟩ := mem_image.mp he
  have he' : sqCell x.col x.tgt x.src = sqCell W.t i j :=
    (lineEntry_site true x).trans he
  obtain ⟨ht,rfl,rfl⟩ := sqCell_eq.mp he'
  have hm : x ∈ W.cells S := mem_filter.mpr ⟨hx,ht,hi,hl,hu⟩
  obtain ⟨C,hc,hch,hcard,_⟩ := depth_succ hm
  have hd : W.depth S x.tgt x.src < W.r := by have := h C hc hch; omega
  exact ⟨⟨_,hd⟩,x,hm,rfl,rfl,rfl⟩

end RankWindow

end SymFun.HookRibbon.Circular
