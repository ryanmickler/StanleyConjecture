import StanleyConj.HookRibbonConnectedRotation

/-!
# Transport of the circle problem

For Theorem S1 in §2 of the unpublished `shelling.md` at `787214f`. A
change of starting point transports the cyclic interval basis test,
complementarity and individual line steps. Thus the two induction steps
apply at any cut.
-/

namespace SymFun.HookRibbon.Circle

open Finset Equiv Relation

variable {A B I U : Finset ℕ} {f : Perm ℕ} {x y t : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- Rank in transported coordinates. -/
def readRank (f : Perm ℕ) (R : Finset ℕ → ℕ) (S : Finset ℕ) := R (S.image f)

/-- Applying the inverse after the permutation recovers the point set. -/
@[simp] theorem image_back (A : Finset ℕ) (f : Perm ℕ) : (A.image f).image f.symm = A := by
  rw [image_image,show f.symm ∘ f = id from funext fun _ => f.symm_apply_apply _,image_id]

/-- Reversing a coordinate change recovers each block name. -/
@[simp] theorem names_back (x : ℕ → ℕ) (f : Perm ℕ) : (x ∘ f.symm) ∘ f = x := by
  funext
  simp

/-- A rank function is recovered after a pair of inverse coordinate changes. -/
@[simp] theorem readRank_back (R : Finset ℕ → ℕ) (f : Perm ℕ) :
    readRank f (readRank f.symm R) = R := by
  funext S
  simp [readRank]

/-- Changing the starting point preserves the positroid conditions. -/
theorem Turn.positroid (h : Turn A f) (hr : Positroid A k R) :
    Positroid (A.image f) k (readRank f.symm R) := by
  refine ⟨⟨fun _ _ e => hr.mono (image_mono _ e),?_⟩,?_,?_,?_,?_⟩
  · intro I J
    simp only [readRank,image_union,image_inter _ _ f.symm.injective]
    exact hr.sub _ _
  · rw [readRank,image_back,hr.full]
  · intro I J
    have e := hr.unit (I.image f.symm) (J.image f.symm)
    rw [← image_sdiff _ _ f.symm.injective,card_image_of_injective _ f.symm.injective] at e
    exact e
  · simp [readRank,hr.empty]
  · intro B hb hc test
    have sub : B.image f.symm ⊆ A := by
      rw [← image_back A f]
      exact image_mono _ hb
    apply hr.test _ sub (by rwa [card_image_of_injective _ f.symm.injective])
    intro I hi
    have e := test (I.image f) (h.cyclic hi)
    rw [readRank,image_back] at e
    have eq := card_image_of_injective (B ∩ I.image f) f.symm.injective
    rw [image_inter _ _ f.symm.injective,image_back] at eq
    rwa [eq]

/-- Reading the labels of the image set in the old coordinates preserves
the number of blocks. -/
theorem count_read (x : ℕ → ℕ) (f : Perm ℕ) (I : Finset ℕ) :
    count (x ∘ f) I = count x (I.image f) := by rw [count,count,image_image]

/-- Complementary family membership pulls back along a turn. -/
theorem Turn.vertex (h : Turn A f) (hx : Vertex (A.image f) k R t x) :
    Vertex A k (readRank f R) (t ∘ f) (x ∘ f) := by
  refine ⟨⟨h.nc hx.1.1,(count_read _ _ _).trans hx.1.2.1,?_⟩,?_,?_⟩
  · intro I hi
    exact (count_read _ _ _).le.trans (hx.1.2.2 _ (image_mono _ hi))
  · rw [count_read,hx.2.1,card_image_of_injective _ f.injective]
  · intro P pt px i hi j hj
    have inv (v : ℕ → ℕ) (e : Invariant A (v ∘ f) P) :
        Invariant (A.image f) v (P ∘ f.symm) := by
      intro a b ha hb eq
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      simp only [Function.comp_apply,symm_apply_apply]
      exact e hu hw eq
    simpa only [Function.comp_apply,symm_apply_apply] using
      hx.2.2 _ (inv t pt) (inv x px) (f i) (mem_image_of_mem f hi)
        (f j) (mem_image_of_mem f hj)

/-- The line with its moving points expressed in the old coordinates. -/
theorem Turn.line (h : Turn A f) (l : Line (A.image f) U x y) :
    Line A (U.image f.symm) (x ∘ f) (y ∘ f) := by
  let V := U.image f.symm
  have eq : V.image f = U := image_back U f.symm
  have sub : V ⊆ A := by
    rw [← image_back A f]
    exact image_mono _ l.1.sub
  have mem (i : ℕ) : i ∈ V ↔ f i ∈ U := by
    rw [← eq]
    exact ⟨mem_image_of_mem f,fun e => by
      obtain ⟨j,hj,he⟩ := mem_image.mp e
      rwa [← f.injective he]⟩
  have off : SameOff A V (x ∘ f) (y ∘ f) := by
    constructor
    · intro a b ha hb e
      exact (mem a).trans ((l.1.first (mem_image_of_mem f ha) (mem_image_of_mem f hb) e).trans
        (mem b).symm)
    · intro a b ha hb e
      exact (mem a).trans ((l.1.second (mem_image_of_mem f ha) (mem_image_of_mem f hb) e).trans
        (mem b).symm)
    · exact fun i hi hn => l.1.eq _ (mem_image_of_mem f hi) (mt (mem i).mpr hn)
  change Line A V _ _
  refine ⟨⟨off,sub,by rw [count_read,eq,l.1.two],by rw [count_read,eq,l.1.other],?_⟩,?_⟩
  · change (V.image (joint x y ∘ f)).card = 3
    rw [← image_image,eq,l.1.three]
  · obtain ⟨a,e⟩ := h
    have turn : Turn V f := ⟨a,fun i hi j hj => e _ (sub hi) _ (sub hj)⟩
    exact turn.arcs (g := joint x y) (eq.symm ▸ l.2)

/-- Each edge of the complementary graph pulls back along a turn. -/
theorem Turn.step (h : Turn A f) (s : Step (A.image f) k R t x y) :
    Step A k (readRank f R) (t ∘ f) (x ∘ f) (y ∘ f) := by
  refine ⟨h.vertex s.1,h.vertex s.2.1,?_⟩
  rcases s.2.2 with e | ⟨U,l⟩
  · exact .inl fun _ _ hi hj => e (mem_image_of_mem f hi) (mem_image_of_mem f hj)
  exact .inr ⟨_,h.line l⟩

/-- Proving S1 after rotating the starting point suffices in the original
coordinates. -/
theorem Turn.s1 (h : Turn A f) (g : Turn (A.image f) f.symm)
    (s : S1 (A.image f) k (readRank f.symm R) (t ∘ f.symm)) : S1 A k R t := by
  intro x y hx hy
  have go (p : ℕ → ℕ) (hp : Vertex A k R t p) :
      Vertex (A.image f) k (readRank f.symm R) (t ∘ f.symm) (p ∘ f.symm) :=
    g.vertex (by rwa [image_back])
  have path := s (go _ hx) (go _ hy)
  have res := ReflTransGen.lift (p := Step A k (readRank f (readRank f.symm R))
    ((t ∘ f.symm) ∘ f)) (fun p => p ∘ f) (fun _ _ e => h.step e) _ _ path
  simpa only [Function.onFun,readRank_back,names_back] using res

end SymFun.HookRibbon.Circle
