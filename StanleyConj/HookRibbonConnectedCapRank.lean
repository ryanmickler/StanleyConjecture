import StanleyConj.HookRibbonConnectedCapExchange

/-!
# The rank of the interval bases

GPT Astra 6.3, *Ben Dali–D’Adderio positivity for every hook input*,
unpublished `bdd_circular_positroids.md` at `52e4bc7`, §2, Lemma 2 and
the rank defined before Corollary 3. We prove the combinatorial
positroid condition used in S1 directly from exchange. The proof uses no
representation by a plane.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I J : Finset ℕ} {H : Finset ℕ → ℤ → Prop} {k : ℕ} {x : ℕ → ℕ}

/-- A nonempty system of k-sets defined by cyclic interval bounds
with the local uncrossing property. -/
structure IntervalSystem (A : Finset ℕ) (k : ℕ) (H : Finset ℕ → ℤ → Prop) : Prop where
  /-- At least one feasible k-set exists. -/
  exists_base : ∃ U, Feasible A k H U
  /-- Every defining set is a cyclic interval in A. -/
  cyclic : ∀ I r, H I r → Cyclic A I
  /-- The bounds uncross away from a common omitted point. -/
  uncross : Uncross A H

/-- All feasible bases of a system of upper bounds. -/
noncomputable def capBases (A : Finset ℕ) (k : ℕ) (H : Finset ℕ → ℤ → Prop) := by
  classical
  exact A.powerset.filter (Feasible A k H)

/-- Membership in the finite list of bases is just feasibility. -/
theorem mem_capBases {U : Finset ℕ} : U ∈ capBases A k H ↔ Feasible A k H U := by
  classical
  exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mpr h.1,h⟩⟩

/-- The maximum number of points of I in one feasible base. -/
noncomputable def capRank (A : Finset ℕ) (k : ℕ) (H : Finset ℕ → ℤ → Prop) (I : Finset ℕ) :=
  (capBases A k H).sup fun U => (U ∩ I).card

/-- A feasible base gives a lower bound on rank. -/
theorem Feasible.le_rank {U : Finset ℕ} (f : Feasible A k H U) (I : Finset ℕ) :
    (U ∩ I).card ≤ capRank A k H I :=
  le_sup (f := fun B => (B ∩ I).card) (mem_capBases.mpr f)

/-- Some base attains rank on every given set. -/
theorem IntervalSystem.max_base (h : IntervalSystem A k H) (I : Finset ℕ) :
    ∃ U, Feasible A k H U ∧ capRank A k H I = (U ∩ I).card := by
  obtain ⟨V,f⟩ := h.exists_base
  obtain ⟨U,m,e⟩ := exists_mem_eq_sup (capBases A k H) ⟨V,mem_capBases.mpr f⟩
    (fun B => (B ∩ I).card)
  exact ⟨U,mem_capBases.mp m,e⟩

/-- For nested sets a single base attains both ranks. Among the
maximizers for the smaller set choose one with largest intersection
with a fixed maximizer for the larger set. -/
theorem IntervalSystem.nested (h : IntervalSystem A k H) (sub : I ⊆ J) :
    ∃ U, Feasible A k H U ∧ capRank A k H I = (U ∩ I).card ∧
      capRank A k H J = (U ∩ J).card := by
  obtain ⟨V,g,ev⟩ := h.max_base J
  obtain ⟨W,w,ew⟩ := h.max_base I
  let F := (capBases A k H).filter fun U => capRank A k H I = (U ∩ I).card
  obtain ⟨U,hu,best⟩ := exists_max_image F (fun B => (B ∩ V).card)
    ⟨W,mem_filter.mpr ⟨mem_capBases.mpr w,ew⟩⟩
  obtain ⟨m,eq⟩ := mem_filter.mp hu
  have f := mem_capBases.mp m
  refine ⟨U,f,eq,le_antisymm ?_ (f.le_rank J)⟩
  by_contra! lt
  have bad : ¬ U \ J ⊆ V \ J := by
    intro le
    have := card_le_card le
    have := card_sdiff_add_card_inter U J
    have := card_sdiff_add_card_inter V J
    have := f.2.1
    have := g.2.1
    omega
  obtain ⟨u,um,nu⟩ := not_subset.mp bad
  obtain ⟨ui,uj⟩ := mem_sdiff.mp um
  have uv : u ∉ V := fun a => nu (mem_sdiff.mpr ⟨a,uj⟩)
  obtain ⟨v,vv,vu,ex⟩ := h.uncross.exchange (fun _ _ he => (h.cyclic _ _ he).1) f g ui uv
  have opt : insert v (U.erase u) ∈ F := by
    refine mem_filter.mpr ⟨mem_capBases.mpr ex,le_antisymm ?_ (ex.le_rank I)⟩
    rw [eq]
    apply card_le_card
    intro i hi
    obtain ⟨iu,ii⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => uj (e ▸ sub ii),iu⟩),ii⟩
  have b := best _ opt
  rw [insert_inter_of_mem vv,erase_inter,erase_eq_of_notMem (fun e => uv (mem_inter.mp e).2),
    card_insert_of_notMem (fun e => vu (mem_inter.mp e).1)] at b
  omega

/-- The maximum-intersection rank is monotone and submodular. -/
theorem IntervalSystem.rank (h : IntervalSystem A k H) : Rank (capRank A k H) := by
  constructor
  · intro S T sub
    obtain ⟨U,f,e⟩ := h.max_base S
    rw [e]
    exact (card_le_card (inter_subset_inter (Subset.refl U) sub)).trans (f.le_rank T)
  · intro S T
    obtain ⟨U,f,e,d⟩ := h.nested
      (show S ∩ T ⊆ S ∪ T from inter_subset_left.trans subset_union_left)
    have sum : (U ∩ (S ∪ T)).card + (U ∩ (S ∩ T)).card =
        (U ∩ S).card + (U ∩ T).card := by
      rw [inter_union_distrib_left,← card_union_add_card_inter (U ∩ S) (U ∩ T)]
      simp [inter_left_comm,inter_assoc]
    rw [d,e,sum]
    exact Nat.add_le_add (f.le_rank _) (f.le_rank _)

/-- Each original inequality bounds the rank of its defining interval. -/
theorem IntervalSystem.bound (h : IntervalSystem A k H) {r : ℤ} (e : H I r) :
    (capRank A k H I : ℤ) ≤ r := by
  obtain ⟨U,f,eq⟩ := h.max_base I
  rw [eq]
  exact f.2.2 I r e

/-- The rank obeys all axioms used by S1, including the cyclic interval test. -/
theorem IntervalSystem.positroid (h : IntervalSystem A k H) :
    Positroid A k (capRank A k H) := by
  refine ⟨h.rank,?_,?_,?_,?_⟩
  · obtain ⟨U,f,e⟩ := h.max_base A
    rw [e,inter_eq_left.mpr f.1,f.2.1]
  · intro I B
    obtain ⟨U,f,e⟩ := h.max_base B
    have := card_le_card (show (U ∩ B) \ I ⊆ B \ I from
      fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hi).1).2,(mem_sdiff.mp hi).2⟩)
    have := card_le_card (show (U ∩ B) ∩ I ⊆ U ∩ I from
      inter_subset_inter inter_subset_left (Subset.refl _)) |>.trans (f.le_rank I)
    have := card_sdiff_add_card_inter (U ∩ B) I
    omega
  · obtain ⟨U,_,e⟩ := h.max_base ∅
    simp [e]
  · intro B sub card test
    have f : Feasible A k H B := by
      refine ⟨sub,card,fun I r he => ?_⟩
      have := test _ (h.cyclic _ _ he)
      have := h.bound he
      omega
    simpa [card] using f.le_rank B

/-- A partition belongs to the positroid family precisely when it
satisfies the original upper bounds on the numbers of blocks met. -/
theorem IntervalSystem.family_iff (h : IntervalSystem A k H) :
    Family A k (capRank A k H) x ↔ NC A x ∧ count x A = k ∧
      ∀ I r, H I r → (count x I : ℤ) ≤ r := by
  constructor
  · rintro ⟨n,c,b⟩
    refine ⟨n,c,fun I r hi => ?_⟩
    have := b I (h.cyclic I r hi).1
    have := h.bound hi
    omega
  · rintro ⟨n,c,b⟩
    refine ⟨n,c,fun I hi => ?_⟩
    obtain ⟨U,t,e⟩ := exists_transversal x hi
    have f : Feasible A k H U := by
      refine ⟨t.1,t.card.trans c,fun J r hj => ?_⟩
      have := t.le J
      have := b J r hj
      omega
    exact e.trans (f.le_rank I)

end SymFun.HookRibbon.Circle
