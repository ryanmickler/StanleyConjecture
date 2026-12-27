import StanleyConj.HookRibbonConnectedDeletion

/-!
# Basis exchange from local interval inequalities

GPT Astra 6.3, *Ben Dali–D’Adderio positivity for every hook input*, unpublished
`bdd_circular_positroids.md` at `52e4bc7`, §2, Lemma 2. We allow several upper
bounds on a set, one per grid threshold. For uncrossing it suffices to find
bounds of no greater total cost.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U V I J : Finset ℕ} {k u v : ℕ} {H : Finset ℕ → ℤ → Prop}

/-- A k-set in A satisfying all the upper bounds H. -/
def Feasible (A : Finset ℕ) (k : ℕ) (H : Finset ℕ → ℤ → Prop) (U : Finset ℕ) : Prop :=
  U ⊆ A ∧ U.card = k ∧ ∀ I r, H I r → ((U ∩ I).card : ℤ) ≤ r

/-- Local submodularity of the bounds on intersecting sets avoiding
one point of the circle. -/
def Uncross (A : Finset ℕ) (H : Finset ℕ → ℤ → Prop) : Prop :=
  ∀ ⦃I J r s u⦄, H I r → H J s → u ∈ A → u ∉ I → u ∉ J → (I ∩ J).Nonempty →
    ∃ b c, H (I ∪ J) b ∧ H (I ∩ J) c ∧ b + c ≤ r + s

/-- A tight constraint on the set U. -/
def Saturated (H : Finset ℕ → ℤ → Prop) (U I : Finset ℕ) : Prop :=
  H I ((U ∩ I).card : ℤ)

/-- Intersecting tight constraints missing u have tight union. -/
theorem Uncross.union (h : Uncross A H) (f : Feasible A k H U)
    (hi : Saturated H U I) (hj : Saturated H U J) (hu : u ∈ A)
    (a : u ∉ I) (b : u ∉ J) (ne : (I ∩ J).Nonempty) : Saturated H U (I ∪ J) := by
  obtain ⟨m,n,hm,hn,le⟩ := h hi hj hu a b ne
  have := f.2.2 _ _ hn
  have := f.2.2 _ _ hm
  have sum : (U ∩ (I ∪ J)).card + (U ∩ (I ∩ J)).card =
      (U ∩ I).card + (U ∩ J).card := by
    rw [inter_union_distrib_left,← card_union_add_card_inter (U ∩ I) (U ∩ J)]
    simp [inter_left_comm,inter_assoc]
  unfold Saturated
  rwa [show ((U ∩ (I ∪ J)).card : ℤ) = m by omega]

/-- Splitting a comparison of occupancies into its part in I and its remainder. -/
theorem inter_split_card (sub : I ⊆ A) (U : Finset ℕ) :
    (U ∩ (A \ I)).card + (U ∩ I).card = (U ∩ A).card := by
  have e := card_sdiff_add_card_inter (U ∩ A) I
  rwa [inter_sdiff_assoc,inter_assoc,inter_eq_right.mpr sub] at e

/-- If tight constraints inside B cover every new point of V there,
then V uses no more points of B than U. Remove one maximal tight set
at a time. -/
theorem Uncross.cover (h : Uncross A H) (f : Feasible A k H U) (g : Feasible A k H V)
    (hu : u ∈ A) (B : Finset ℕ) (out : u ∉ B)
    (cover : ∀ v ∈ V ∩ B, v ∉ U → ∃ I, I ⊆ B ∧ v ∈ I ∧ Saturated H U I) :
    (V ∩ B).card ≤ (U ∩ B).card := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases sub : V ∩ B ⊆ U
    · exact card_le_card (subset_inter sub inter_subset_right)
    obtain ⟨v,hv,nv⟩ := not_subset.mp sub
    obtain ⟨D,db,vd,sd⟩ := cover v hv nv
    let F := B.powerset.filter fun I => v ∈ I ∧ Saturated H U I
    obtain ⟨I,hi,maxi⟩ := exists_max_image F card
      ⟨D,mem_filter.mpr ⟨mem_powerset.mpr db,vd,sd⟩⟩
    obtain ⟨ib,vi,si⟩ := mem_filter.mp hi
    have sb := mem_powerset.mp ib
    have le := g.2.2 _ _ si
    have rest : (V ∩ (B \ I)).card ≤ (U ∩ (B \ I)).card := by
      apply ih _ (sdiff_ssubset sb ⟨v,vi⟩) (fun e => out (mem_sdiff.mp e).1)
      intro w hw nw
      obtain ⟨wv,wb⟩ := mem_inter.mp hw
      obtain ⟨ab,ni⟩ := mem_sdiff.mp wb
      obtain ⟨J,sj,wj,tj⟩ := cover w (mem_inter.mpr ⟨wv,ab⟩) nw
      refine ⟨J,fun z hz => mem_sdiff.mpr ⟨sj hz,fun zi => ?_⟩,wj,tj⟩
      have sat := h.union f si tj hu (fun e => out (sb e)) (fun e => out (sj e))
        ⟨_,mem_inter.mpr ⟨zi,hz⟩⟩
      have ub := maxi (I ∪ J) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset sb sj),
        mem_union_left _ vi,sat⟩)
      exact (card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
        ⟨w,mem_union_right _ wj,ni⟩)).not_ge ub
    have := inter_split_card sb U
    have := inter_split_card sb V
    omega

/-- If no tight constraint omitting u contains v then u can be
replaced by v without violating any upper bound. -/
theorem Feasible.replace (h : Feasible A k H U) (hu : u ∈ U) (hv : v ∈ A) (nv : v ∉ U)
    (free : ∀ I, Saturated H U I → u ∉ I → v ∉ I) :
    Feasible A k H (insert v (U.erase u)) := by
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,hu⟩)
  refine ⟨insert_subset hv ((erase_subset _ _).trans h.1),?_,?_⟩
  · rw [card_insert_of_notMem (fun e => nv (mem_erase.mp e).2),card_erase_of_mem hu]
    have := h.2.1
    omega
  intro I r hr
  have le := h.2.2 I r hr
  by_cases vi : v ∈ I
  · rw [insert_inter_of_mem vi,card_insert_of_notMem
      (fun e => nv (mem_erase.mp (mem_inter.mp e).1).2),erase_inter]
    by_cases ui : u ∈ I
    · have m := mem_inter.mpr ⟨hu,ui⟩
      rw [card_erase_of_mem m]
      have := card_pos.mpr (show (U ∩ I).Nonempty from ⟨_,m⟩)
      omega
    · rw [erase_eq_of_notMem (fun e => ui (mem_inter.mp e).2)]
      have ne : ((U ∩ I).card : ℤ) ≠ r :=
        fun e => free I (by unfold Saturated; rwa [e]) ui vi
      omega
  · rw [insert_inter_of_notMem vi,erase_inter]
    have := card_le_card (erase_subset u (U ∩ I))
    omega

/-- **Basis exchange**, Lemma 2. The new points cannot all be in
tight sets avoiding u, since V would then have fewer than k points. -/
theorem Uncross.exchange (h : Uncross A H) (sub : ∀ I r, H I r → I ⊆ A)
    (f : Feasible A k H U) (g : Feasible A k H V) (hu : u ∈ U) (nu : u ∉ V) :
    ∃ v ∈ V, v ∉ U ∧ Feasible A k H (insert v (U.erase u)) := by
  by_contra! no
  have le : (V ∩ A.erase u).card ≤ (U ∩ A.erase u).card := by
    apply h.cover f g (f.1 hu) _ (notMem_erase _ _)
    intro v hv nv
    have vv := (mem_inter.mp hv).1
    by_contra! bad
    exact no v vv nv (f.replace hu (g.1 vv) nv (fun I sat ni vi =>
      bad I (subset_erase.mpr ⟨sub _ _ sat,ni⟩) vi sat))
  rw [inter_eq_left.mpr (subset_erase.mpr ⟨g.1,nu⟩),inter_comm,erase_inter,
    inter_eq_right.mpr f.1,card_erase_of_mem hu,g.2.1,f.2.1] at le
  have := card_pos.mpr (show U.Nonempty from ⟨_,hu⟩)
  have := f.2.1
  omega

end SymFun.HookRibbon.Circle
