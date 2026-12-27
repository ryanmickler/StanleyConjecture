import StanleyConj.HookRibbonConnectedLine

/-!
# The two endpoints of the moving set

Lemma D2 of the circle model in §2 of the unpublished `shelling.md` at
`787214f`. If the moving set lies under an outside chord, its outer block
gives a common choice unless a witness avoids the moving set. Otherwise
the extreme moving points are visible in both partitions. Failure of a
common choice at an extreme gives a common witness missing that extreme
and meeting at most one common arc.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U G : Finset ℕ} {x y : ℕ → ℕ} {f e i a b : ℕ} {r : Finset ℕ → ℕ}

/-- An extreme point in the order from the deleted point. -/
def EndPoint (U : Finset ℕ) (i : ℕ) :=
  i ∈ U ∧ ((∀ j ∈ U, i ≤ j) ∨ (∀ j ∈ U, j ≤ i))

/-- A common choice outside the moving set or at one of its endpoints.
These are cases (A) and (B) of Lemma D2. -/
def LiftChoice (A U : Finset ℕ) (r : Finset ℕ → ℕ) (x y : ℕ → ℕ) : Prop :=
  ∃ j, (j ∉ U ∨ EndPoint U j) ∧ Choice A r x j ∧ Choice A r y j

/-- When the two choices of D2 both fail, a witness cannot avoid U. -/
theorem Splits.noGap (h : Splits A U x y) (hr : GapRank A r)
    (nx : NC A x) (ny : NC A y) (hx : Bounded A r x) (hy : Bounded A r y)
    (hn : ¬ LiftChoice A U r x y) (ht : Tight A r x G) : ¬ U ⊆ G := by
  intro hu
  obtain ⟨j,hj,_⟩ := h.third 0 0
  obtain ⟨w,hw,h₁,h₂⟩ := h.toSameOff.choose ⟨_,h.sub hj⟩ hr nx ny hx hy hu (.inr ht)
  exact hn ⟨w,.inl hw,h₁,h₂⟩

/-- No chord belonging to an outside block contains a point of U. -/
def Exposed (A U : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ⦃a b i⦄, a ∈ A → b ∈ A → i ∈ U → a ∉ U → a < i → i < b → x a ≠ x b

/-- The absence of common choices forces the moving points to be exposed.
A chord enclosing any one of them encloses all of them. Its visible outer
block would either work on both sides or give a witness avoiding U. -/
theorem Splits.exposed (h : Splits A U x y) (hr : GapRank A r)
    (nx : NC A x) (ny : NC A y) (hx : Bounded A r x) (hy : Bounded A r y)
    (hn : ¬ LiftChoice A U r x y) : Exposed A U x := by
  intro u w i hu hw hi hout hl hu' he
  have ha := h.sub hi
  obtain ⟨a,b,ho⟩ := nx.outer ha
  have hb := ho.covers hu hw hl.le hu'.le he
  have inside (j : ℕ) (hj : j ∈ U) : a < j ∧ j < b := by
    have := h.inside nx ny hu hw hout he hi hj ⟨hl,hu'⟩
    omega
  have hna : a ∉ U := fun hm => lt_irrefl a (inside a hm).1
  have hnb : b ∉ U := fun hm => lt_irrefl b (inside b hm).2
  have ye : y a = y b :=
    (h.eq a ho.left hna).symm.trans (ho.eq.trans (h.eq b ho.right hnb))
  have vis : Visible A y a := by
    intro c d hc hd l u e
    have hnc : c ∉ U := fun hm => (inside c hm).1.not_ge l.le
    have hnd := mt (h.second hc hd e).mpr hnc
    rw [← h.eq c hc hnc, ← h.eq d hd hnd] at e
    rw [← h.eq c hc hnc, ← h.eq a ho.left hna]
    exact ho.visible nx hc hd l u e
  have val (z : ℕ → ℕ) (ez : z a = z b) (hz : ∀ G, Tight A r z G → ¬ U ⊆ G) :
      Valid A r z a := by
    intro G ht
    by_contra hn'
    have l : a ∈ G := by
      by_contra hh
      exact hn' (mem_image_of_mem z (mem_sdiff.mpr ⟨ho.left,hh⟩))
    have u : b ∈ G := by
      by_contra hh
      exact hn' (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨ho.right,hh⟩,ez.symm⟩)
    exact hz G ht fun j hj =>
      ht.1.2 l u (h.sub hj) (inside j hj).1.le (inside j hj).2.le
  have vx := val x ho.eq (fun _ => h.noGap hr nx ny hx hy hn)
  have vy := val y ye (fun _ ht hu => h.noGap hr nx ny hx hy hn
    (h.toSameOff.symm.tight hu ht) hu)
  exact hn ⟨a,.inl hna,⟨ho.left,ho.visible nx,vx⟩,ho.left,vis,vy⟩

/-- If the moving points are exposed, either endpoint belongs to a visible block. -/
theorem Exposed.visible (h : Exposed A U x) (hc : Closed A U x) (hi : EndPoint U i) :
    Visible A x i := by
  intro a b ha hb l u e
  by_cases hm : a ∈ U
  · rcases hi.2 with h' | h'
    · exact (l.not_ge (h' _ hm)).elim
    · exact (u.not_ge (h' _ ((hc ha hb e).mp hm))).elim
  exact (h ha hb hi.1 hm l u e).elim

/-- Both partitions are tight. The gap contains the rejected endpoint and
the interval it complements meets at most one common class in U. -/
structure Rejection (A U : Finset ℕ) (r : Finset ℕ → ℕ)
    (x y : ℕ → ℕ) (i : ℕ) (G : Finset ℕ) : Prop where
  /-- Tightness for the first partition. -/
  first : Tight A r x G
  /-- Tightness for the second partition. -/
  second : Tight A r y G
  /-- The endpoint is in the gap. -/
  mem : i ∈ G
  /-- The interval cannot meet two different common classes. -/
  single : ∀ a ∈ U, a ∉ G → ∀ b ∈ U, b ∉ G → joint x y a = joint x y b
  /-- Every point of the endpoint's common class belongs to the gap. -/
  full : ∀ j ∈ U, joint x y j = joint x y i → j ∈ G

/-- Reversing the partitions leaves the rejection unchanged. -/
theorem Rejection.symm (h : Rejection A U r x y i G) : Rejection A U r y x i G :=
  ⟨h.second,h.first,h.mem,fun u hu hn v hv hm => congrArg Prod.swap (h.single u hu hn v hv hm),
    fun j hj he => h.full j hj (congrArg Prod.swap he)⟩

/-- Failure in one partition gives the common witness of D2. -/
theorem Splits.reject (h : Splits A U x y) (hy : Bounded A r y)
    (hi : i ∈ U) (hv : ¬ Valid A r x i) : ∃ G, Rejection A U r x y i G := by
  unfold Valid at hv
  push Not at hv
  obtain ⟨G,ht,hn⟩ := hv
  obtain ⟨ht',hs⟩ := h.common hy ht hi hn
  have full (j : ℕ) (hj : j ∈ U) (e : joint x y j = joint x y i) : j ∈ G := by
    by_contra hn'
    exact hn (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨h.sub hj,hn'⟩,(Prod.mk.inj e).1⟩)
  exact ⟨G,ht,ht',full i hi rfl,hs,full⟩

/-- In the absence of choices of type (A) or (B), each endpoint
has a common rejection witness. -/
theorem Splits.rejection (h : Splits A U x y) (hr : GapRank A r)
    (nx : NC A x) (ny : NC A y) (hx : Bounded A r x) (hy : Bounded A r y)
    (hn : ¬ LiftChoice A U r x y) (hi : EndPoint U i) :
    ∃ G, Rejection A U r x y i G := by
  have vx := (h.exposed hr nx ny hx hy hn).visible h.first hi
  have hn' : ¬ LiftChoice A U r y x := by
    rintro ⟨j,hj,h₁,h₂⟩
    exact hn ⟨j,hj,h₂,h₁⟩
  have vy := (h.symm.exposed hr ny nx hy hx hn').visible h.second hi
  by_cases h₁ : Valid A r x i
  · have h₂ : ¬ Valid A r y i := fun hh =>
      hn ⟨i,.inr hi,⟨h.sub hi.1,vx,h₁⟩,h.sub hi.1,vy,hh⟩
    obtain ⟨G,hG⟩ := h.symm.reject hx hi.1 h₂
    exact ⟨G,hG.symm⟩
  exact h.reject hy hi.1 h₁

end SymFun.HookRibbon.Circle
