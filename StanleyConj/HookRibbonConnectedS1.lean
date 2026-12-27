import StanleyConj.HookRibbonConnectedReduction

/-!
# Connectivity of complements in a positroid family

Theorem S1 of the circle model in §2 of the unpublished `shelling.md` at
`787214f`. The ground set is a finite set of points numbered in cyclic
order. A partition specifies a natural number for each block. A turn
permits starting at any point. The positroid is given by its submodular
rank and the cyclic interval basis test. The proof uses Lemmas D1 and D2
for singleton deletion and our adjacent contraction argument when there
is no singleton. It does not require a geometric realization or a
duality theorem.
-/

namespace SymFun.HookRibbon.Circle

open Finset Relation

variable {A : Finset ℕ} {t x y : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- The alternation test used for a line means exactly that each class
is a cyclic interval of the moving set, as in the source definition. -/
theorem arcs_iff_cyclic {α : Type*} [DecidableEq α] {U : Finset ℕ} {f : ℕ → α} :
    Arcs U f ↔ ∀ v, Cyclic U (U.filter fun i => f i = v) := by
  constructor
  · intro h v
    let S := U.filter fun i => f i = v
    have sub : S ⊆ U := filter_subset _ _
    refine ⟨sub,?_⟩
    by_cases gap : Gap U S
    · exact .inl gap
    have fail : ∃ a ∈ S, ∃ b ∈ U, ∃ c ∈ S, a < b ∧ b < c ∧ f b ≠ v := by
      by_contra! hn
      apply gap
      refine ⟨sub,?_⟩
      intro a c b ha hc hb l r
      rcases l.eq_or_lt with rfl | l
      · exact ha
      rcases r.eq_or_lt with rfl | r
      · exact hc
      exact mem_filter.mpr ⟨hb,hn a ha b hb c hc l r⟩
    obtain ⟨a,ha,b,hb,c,hc,l,r,ne⟩ := fail
    have ea : f a = v := (mem_filter.mp ha).2
    have ec : f c = v := (mem_filter.mp hc).2
    have diff (i : ℕ) (hi : i ∈ U \ S) : f i ≠ v :=
      fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    right
    refine ⟨sdiff_subset,?_⟩
    intro i j k hi hj hk u w
    have lt : a < i := by
      rcases lt_trichotomy a i with g | g | g
      · exact g
      · exact (diff _ hi (g ▸ ea)).elim
      rcases (h (mem_sdiff.mp hi).1 (sub ha) hb (sub hc) g l r).2 (ea.trans ec.symm) with e | e
      · exact (diff _ hi (e.trans ea)).elim
      · exact (ne (e.trans ea)).elim
    refine mem_sdiff.mpr ⟨hk,?_⟩
    intro hs
    have ek : f k = v := (mem_filter.mp hs).2
    have ik := lt_of_le_of_ne u (fun e => diff _ hi (e ▸ ek))
    have kj := lt_of_le_of_ne w (fun e => diff _ hj (e ▸ ek))
    rcases (h (sub ha) (mem_sdiff.mp hi).1 hk (mem_sdiff.mp hj).1 lt ik kj).1
        (ea.trans ek.symm) with e | e
    · exact diff _ hi (e.trans ea)
    · exact diff _ hj (e.trans ea)
  · intro h a b c d ha hb hc hd l m r
    constructor
    · intro e
      rcases (h (f a)).2 with g | g
      · exact .inl (mem_filter.mp (g.2 (mem_filter.mpr ⟨ha,rfl⟩) (mem_filter.mpr ⟨hc,e.symm⟩)
          hb l.le m.le)).2
      by_contra! hn
      have q := g.2 (mem_sdiff.mpr ⟨hb,by simp [hn.1]⟩) (mem_sdiff.mpr ⟨hd,by simp [hn.2]⟩)
        hc m.le r.le
      exact (mem_sdiff.mp q).2 (mem_filter.mpr ⟨hc,e.symm⟩)
    · intro e
      rcases (h (f b)).2 with g | g
      · exact .inr (mem_filter.mp (g.2 (mem_filter.mpr ⟨hb,rfl⟩) (mem_filter.mpr ⟨hd,e.symm⟩)
          hc m.le r.le)).2
      by_contra! hn
      have q := g.2 (mem_sdiff.mpr ⟨ha,by simp [hn.1]⟩) (mem_sdiff.mpr ⟨hc,by simp [hn.2]⟩)
        hb l.le m.le
      exact (mem_sdiff.mp q).2 (mem_filter.mpr ⟨hb,rfl⟩)

/-- **Theorem S1.** Among the noncrossing partitions in a positroid family,
the complements of a fixed noncrossing partition are connected by lines.
The block count condition is included in `Vertex`. The result is vacuous
when there are no vertices. -/
theorem theorem_S1 (hr : Positroid A k R) (ht : NC A t) : S1 A k R t := by
  suffices all : ∀ n, ∀ (B : Finset ℕ) (l : ℕ) (Q : Finset ℕ → ℕ) (u : ℕ → ℕ),
      B.card = n → Positroid B l Q → NC B u → S1 B l Q u from all _ A k R t rfl hr ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B l Q u size rank nc
    by_cases small : B.card ≤ 1
    · exact s1_small small
    obtain ⟨f,turn,back,case⟩ := nc.reduce (card_pos.mp (by omega))
    apply turn.s1 back
    have new := turn.positroid rank
    have opp : NC (B.image f) (u ∘ f.symm) := back.nc (by rwa [image_back])
    have less (i : ℕ) (hi : i ∈ B.image f) : ((B.image f).erase i).card < n := by
      have := card_erase_add_one hi
      rw [card_image_of_injective _ f.injective] at this
      omega
    rcases case with ⟨hz,leaf⟩ | ⟨z,hz,ends,same⟩
    · have h : Positroid (insert 0 ((B.image f).erase 0)) l (readRank f.symm Q) := by
        rwa [insert_erase hz]
      have res := s1_singleton h (notMem_erase _ _) leaf
        (fun hp => ih _ (less 0 hz) _ _ _ _ rfl hp (opp.restrict (erase_subset _ _)))
      rwa [insert_erase hz] at res
    · cases l with
      | zero =>
        intro a b ha _
        have pos : 0 < count a (B.image f) :=
          card_pos.mpr ⟨_,mem_image_of_mem a hz⟩
        exact (pos.ne' ha.1.2.1).elim
      | succ l =>
        have h : Positroid (insert z ((B.image f).erase z)) (l+1) (readRank f.symm Q) := by
          rwa [insert_erase hz]
        have res := s1_adjacent ends h same
          (fun hp => ih _ (less z hz) _ _ _ _ rfl hp (opp.restrict (erase_subset _ _)))
        rwa [insert_erase hz] at res

/-- Theorem S1 in the transversal formulation. The endpoints are
noncrossing k-block partitions, each transversal has rank k, and the
fixed partition has the complementary block count and generates the
indiscrete relation with each endpoint. Every nonstationary step joins
two members of this same complementary family by a line. -/
theorem connected_of_transversals (hr : Positroid A k R) (ht : NC A t)
    (hk : k + count t A = A.card + 1) (nx : NC A x) (ny : NC A y)
    (cx : count x A = k) (cy : count y A = k)
    (bx : ∀ B, Transversal A x B → k ≤ R B) (by' : ∀ B, Transversal A y B → k ≤ R B)
    (jx : Joined A t x) (jy : Joined A t y) :
    ReflTransGen (Step A k R t) x y :=
  theorem_S1 hr ht ⟨(family_iff_bases hr.unit).mpr ⟨nx,cx,bx⟩,hk,jx⟩
    ⟨(family_iff_bases hr.unit).mpr ⟨ny,cy,by'⟩,hk,jy⟩

end SymFun.HookRibbon.Circle
