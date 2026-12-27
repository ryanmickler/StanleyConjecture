import StanleyConj.HookRibbonConnectedLeaf

/-!
# Inside a deletion fibre

Theorem S1, §2 of the unpublished `shelling.md` at `787214f`. If two
lifts insert 0 in different blocks, those two blocks cannot interlace or
enclose one another since each can receive 0. Together with 0 they are
the three arcs of a line.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {x y t : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- The moving points for two distinct lifts with identical old names. -/
def fibreSet (A : Finset ℕ) (x y : ℕ → ℕ) :=
  (insert 0 A).filter fun i => x i = x 0 ∨ x i = y 0

/-- On the moving set each old block occurs in a single run after 0. -/
theorem fibre_between (ha : 0 ∉ A) (nx : NC (insert 0 A) x) (ny : NC (insert 0 A) y)
    (he : ∀ i ∈ A, x i = y i) {a b c : ℕ} (h₁ : a ∈ A) (h₂ : b ∈ fibreSet A x y)
    (h₃ : c ∈ A) (hl : a < b) (hu : b < c) (eq : x a = x c) : x b = x a := by
  have hz : 0 < a := Nat.pos_of_ne_zero fun e => ha (e ▸ h₁)
  have sub := subset_insert 0 A
  obtain ⟨hb,hm⟩ := mem_filter.mp h₂
  have hb' := (mem_insert.mp hb).resolve_left (by omega)
  rcases hm with hm | hm
  · exact hm.trans (nx (mem_insert_self _ _) (sub h₁) hb (sub h₃) hz hl hu hm.symm eq)
  · have e : y a = y c := (he _ h₁).symm.trans (eq.trans (he _ h₃))
    have f : y 0 = y b := hm.symm.trans (he _ hb')
    exact hm.trans ((ny (mem_insert_self _ _) (sub h₁) hb (sub h₃) hz hl hu f e).trans
      (he _ h₁).symm)

/-- If two lifts with equal old names differ at 0, they are joined by a line. -/
theorem fibre_line (ha : 0 ∉ A) (nx : NC (insert 0 A) x) (ny : NC (insert 0 A) y)
    (he : ∀ i ∈ A, x i = y i) (hx : x 0 ∈ A.image x) (hy : y 0 ∈ A.image y)
    (hne : x 0 ≠ y 0) : Line (insert 0 A) (fibreSet A x y) x y := by
  let U := fibreSet A x y
  have sub : U ⊆ insert 0 A := filter_subset _ _
  have hz : 0 ∈ U := mem_filter.mpr ⟨mem_insert_self _ _,.inl rfl⟩
  have mem (i : ℕ) (hi : i ∈ insert 0 A) : i ∈ U ↔ x i = x 0 ∨ x i = y 0 :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
  have mem' (i : ℕ) (hi : i ∈ insert 0 A) : i ∈ U ↔ y i = x 0 ∨ y i = y 0 := by
    rcases mem_insert.mp hi with rfl | h
    · simp [hz]
    · exact (mem i hi).trans (by rw [he _ h])
  have off : SameOff (insert 0 A) U x y := by
    constructor
    · intro a b h₁ h₂ e
      rw [mem _ h₁,mem _ h₂,e]
    · intro a b h₁ h₂ e
      rw [mem' _ h₁,mem' _ h₂,e]
    · intro a h₁ hn
      exact he _ ((mem_insert.mp h₁).resolve_left fun e => hn (e ▸ hz))
  obtain ⟨a,h₁,ea⟩ := mem_image.mp hx
  obtain ⟨b,h₂,eb⟩ := mem_image.mp hy
  have ha' : a ∈ U := (mem _ (mem_insert_of_mem h₁)).mpr (.inl ea)
  have hb' : b ∈ U := (mem' _ (mem_insert_of_mem h₂)).mpr (.inr eb)
  have xx : U.image x = {x 0,y 0} := by
    ext z
    simp only [mem_image,mem_insert,mem_singleton]
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact (mem _ (sub hi)).mp hi,
      by rintro (rfl|rfl); exact ⟨_,hz,rfl⟩; exact ⟨_,hb',(he _ h₂).trans eb⟩⟩
  have yy : U.image y = {x 0,y 0} := by
    ext z
    simp only [mem_image,mem_insert,mem_singleton]
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact (mem' _ (sub hi)).mp hi,
      by rintro (rfl|rfl); exact ⟨_,ha',(he _ h₁).symm.trans ea⟩; exact ⟨_,hz,rfl⟩⟩
  have old (i : ℕ) (hi : i ∈ A) : joint x y i = (x i,x i) := Prod.ext rfl (he _ hi).symm
  have three : (U.image (joint x y)).card = 3 := by
    refine card_eq_three.mpr ⟨(x 0,y 0),(x 0,x 0),(y 0,y 0),
      fun e => hne (Prod.mk.inj e).2.symm,fun e => hne (Prod.mk.inj e).1,
      fun e => hne (Prod.mk.inj e).1,?_⟩
    ext z
    simp only [mem_image,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases mem_insert.mp (sub hi) with rfl | ho
      · exact .inl rfl
      rw [old _ ho]
      rcases (mem i (sub hi)).mp hi with h | h
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr (by rw [h]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨_,hz,rfl⟩
      · exact ⟨_,ha',by rw [old _ h₁,ea]⟩
      · exact ⟨_,hb',by rw [old _ h₂,he _ h₂,eb]⟩
  change Line (insert 0 A) U x y
  refine ⟨⟨off,sub,by rw [count,xx,card_pair hne],by rw [count,yy,card_pair hne],three⟩,?_⟩
  intro u v w z hu hv hw hh l m r
  have v' := (mem_insert.mp (sub hv)).resolve_left (by omega)
  have w' := (mem_insert.mp (sub hw)).resolve_left (by omega)
  have z' := (mem_insert.mp (sub hh)).resolve_left (by omega)
  constructor
  · intro e
    rcases mem_insert.mp (sub hu) with rfl | u'
    · rw [old _ w'] at e
      exact (hne ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm)).elim
    have f := fibre_between ha nx ny he u' hv w' l m (Prod.mk.inj e).1
    exact .inl (by rw [old _ v',old _ u',f])
  · intro e
    have f := fibre_between ha nx ny he v' hw z' m r (Prod.mk.inj e).1
    exact .inr (by rw [old _ w',old _ v',f])

/-- Two lifts with identical old names are adjacent or stationary. -/
theorem fibre_step (ha : 0 ∉ A) (hne : A.Nonempty) (ht : t 0 ∉ A.image t)
    (hx : Vertex (insert 0 A) k R t x) (hy : Vertex (insert 0 A) k R t y)
    (he : ∀ i ∈ A, x i = y i) : Step (insert 0 A) k R t x y := by
  refine ⟨hx,hy,?_⟩
  by_cases e : x 0 = y 0
  · have eq (i : ℕ) (hi : i ∈ insert 0 A) : x i = y i :=
      (mem_insert.mp hi).elim (fun h => by rwa [h]) (he i)
    exact .inl fun i j hi hj => by rw [eq _ hi,eq _ hj]
  exact .inr ⟨_,fibre_line ha hx.1.1 hy.1.1 he (hx.2.2.nonleaf ha hne ht)
    (hy.2.2.nonleaf ha hne ht) e⟩

end SymFun.HookRibbon.Circle
