import StanleyConj.HookRibbonConnectedPaint

/-!
# Connectivity inside an adjacent contraction fibre

The direct contraction argument for Theorem S1 in §2 of the unpublished
`shelling.md` at `787214f`. Any two admissible cuts give either the same
partition or two splittings of one block into three successive nonempty
arcs. Intermediate cuts need not be admissible.
-/

namespace SymFun.HookRibbon.Circle

open Finset Relation

variable {A : Finset ℕ} {R : Finset ℕ → ℕ} {p q x y t : ℕ → ℕ} {k z c d n : ℕ}

/-- A line with the same two endpoints in reverse order is still a line. -/
theorem Step.symm (h : Step A k R t x y) : Step A k R t y x := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with e | ⟨U,e⟩
  · exact .inl e.symm
  exact .inr ⟨U,e.symm⟩

/-- The set of points of the identified block. -/
def rootSet (A : Finset ℕ) (p : ℕ → ℕ) := A.filter fun i => p i = p 0

/-- Each cut in the range gives exactly two names on the root set. -/
theorem Ready.root_two (h : Ready A z R p) (hn : Fresh A p n) (hc : c < z) :
    count (paint p c false n) (rootSet A p) = 2 := by
  have hz : 0 ∈ rootSet A p := mem_filter.mpr ⟨h.first,rfl⟩
  have hl : z ∈ rootSet A p := mem_filter.mpr ⟨h.last,h.eq⟩
  have eq : (rootSet A p).image (paint p c false n) = {p 0,n} := by
    ext i
    simp only [mem_image,mem_insert,mem_singleton]
    constructor
    · rintro ⟨a,ha,rfl⟩
      unfold paint
      split
      · exact .inr rfl
      · exact .inl (mem_filter.mp ha).2
    · rintro (rfl | rfl)
      · exact ⟨0,hz,by simp [paint,Side]⟩
      · exact ⟨z,hl,by simp [paint,Side,h.eq,hc]⟩
  rw [count,eq,card_pair (hn _ h.first)]

/-- A painted root set consists of whole blocks. -/
theorem painted_closed (hn : Fresh A p n) (c : ℕ) :
    Closed A (rootSet A p) (paint p c false n) := by
  intro i j hi hj e
  simp [rootSet,hi,hj,((paint_split hn c false hi hj).mp e).1]

/-- For ordered cuts, the common classes on the root set are the initial
segment, the segment between the cuts, and the final segment. -/
theorem Ready.cut_step (h : Ready A z R p) (hn : Fresh A p n) (le : c ≤ d) (hd : d < z) :
    Same A (paint p c false n) (paint p d false n) ∨
      ∃ U, Line A U (paint p c false n) (paint p d false n) := by
  let U := rootSet A p
  have sub : U ⊆ A := filter_subset _ _
  have hz : 0 ∈ U := mem_filter.mpr ⟨h.first,rfl⟩
  have hl : z ∈ U := mem_filter.mpr ⟨h.last,h.eq⟩
  have val (i : ℕ) (hi : i ∈ U) : p i = p 0 := (mem_filter.mp hi).2
  by_cases mid : ∃ a ∈ U, c < a ∧ a ≤ d
  · obtain ⟨a,ha,l,r⟩ := mid
    have off : SameOff A U (paint p c false n) (paint p d false n) := by
      refine ⟨painted_closed hn _,painted_closed hn _,?_⟩
      intro i hi hm
      have ne : p i ≠ p 0 := fun e => hm (mem_filter.mpr ⟨hi,e⟩)
      simp [paint,ne]
    have hc := le.trans_lt hd
    refine .inr ⟨U,⟨off,sub,h.root_two hn hc,h.root_two hn hd,?_⟩,?_⟩
    · have ne := hn _ h.first
      refine card_eq_three.mpr ⟨(p 0,p 0),(n,p 0),(n,n),by simp [ne],by simp [ne],
        by simp [ne],?_⟩
      ext j
      simp only [mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,hi,rfl⟩
        simp only [joint,paint,val i hi,Side,Bool.false_eq_true,ite_false,true_and]
        split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true, or_true, true_or]
        omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨0,hz,by simp [joint,paint,Side]⟩
        · exact ⟨a,ha,by simp [joint,paint,Side,val a ha,l,r.not_gt]⟩
        · exact ⟨z,hl,by simp [joint,paint,Side,h.eq,hc,hd]⟩
    · have between (i j u : ℕ) (hi : i ∈ U) (hj : j ∈ U) (hu : u ∈ U)
          (l : i < j) (r : j < u)
          (e : joint (paint p c false n) (paint p d false n) i =
            joint (paint p c false n) (paint p d false n) u) :
          joint (paint p c false n) (paint p d false n) j =
            joint (paint p c false n) (paint p d false n) i := by
        have eql (s : ℕ) (he : paint p s false n i = paint p s false n u) :
            paint p s false n j = paint p s false n i := by
          have cut := ((paint_split hn s false (sub hi) (sub hu)).mp he).2 (val _ hi)
          exact (paint_split hn s false (sub hj) (sub hi)).mpr
            ⟨(val _ hj).trans (val _ hi).symm,fun _ => by omega⟩
        exact Prod.ext (eql _ (Prod.mk.inj e).1) (eql _ (Prod.mk.inj e).2)
      intro i j u v hi hj hu hv l m r
      exact ⟨fun e => .inl (between _ _ _ hi hj hu l m e),
        fun e => .inr (between _ _ _ hj hu hv m r e)⟩
  · left
    have eq (i : ℕ) (hi : i ∈ A) : paint p c false n i = paint p d false n i := by
      have e : p i = p 0 → c < i → d < i :=
        fun g l => lt_of_not_ge fun u => mid ⟨i,mem_filter.mpr ⟨hi,g⟩,l,u⟩
      simp only [paint,Side,Bool.false_eq_true,ite_false]
      split_ifs <;> grind
    exact fun i j hi hj => by rw [eq i hi,eq j hj]

/-- All lifts of a fixed contracted partition are connected within the
family. Names may differ in both the contracted and the lifted partitions. -/
theorem split_path (h : Ready A z R p) (hc : c < z) (hd : d < z)
    (hp : Split A p c x) (hq : Split A q d y) (eq : Same A p q)
    (hx : Vertex A k R t x) (hy : Vertex A k R t y) :
    ReflTransGen (Step A k R t) x y := by
  obtain ⟨n,hn,_⟩ := exists_fresh A p p
  have ex := hp.same (paint_split hn c false)
  have ey := (hq.rename h.first eq.symm).same (paint_split hn d false)
  have vx := hx.rename ex
  have vy := hy.rename ey
  have s : Step A k R t (paint p c false n) (paint p d false n) := by
    rcases le_total c d with l | l
    · exact ⟨vx,vy,h.cut_step hn l hd⟩
    · exact Step.symm ⟨vy,vx,h.cut_step hn l hc⟩
  exact ((ReflTransGen.single (r := Step A k R t) ⟨hx,vx,.inl ex⟩).tail s).tail
    ⟨vy,hy,.inl ey.symm⟩

end SymFun.HookRibbon.Circle
