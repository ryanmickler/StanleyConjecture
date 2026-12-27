import StanleyConj.HookRibbonConnectedPin

/-!
# The interval basis test after adjacent identification

Our direct contraction argument for the no-singleton case of Theorem S1,
§2 of the unpublished `shelling.md` at `787214f`. A candidate basis in
the smaller circle can be extended at 0 or z. If both extensions failed,
the two obstructing intervals would be a prefix and a suffix.
Submodularity on their union and intersection contradicts the extra unit
reserved for the pair.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I J : Finset ℕ} {z i k : ℕ} {R : Finset ℕ → ℕ}

/-- A cyclic interval missing at least one endpoint is a linear interval
unless it wraps around the cut, in which case it contains both endpoints.
In particular it is convex whenever an endpoint is missing. -/
theorem Cyclic.linear (hi : Cyclic (insert z A) I) (h : Ends A z) (hn : 0 ∉ I ∨ z ∉ I) :
    Gap (insert z A) I := by
  rcases hi.2 with e | e
  · exact e
  refine ⟨hi.1,?_⟩
  intro a b c ha hb hc l u
  by_contra he
  have hm := mem_sdiff.mpr ⟨hc,he⟩
  rcases hn with hn | hn
  · exact (mem_sdiff.mp (e.2 (mem_sdiff.mpr ⟨h.zero,hn⟩) hm (hi.1 ha) (Nat.zero_le _) l)).2 ha
  · exact (mem_sdiff.mp (e.2 hm (mem_sdiff.mpr ⟨mem_insert_self _ _,hn⟩) (hi.1 hb)
      u (h.le (hi.1 hb)))).2 hb

/-- The union and intersection of a prefix and a suffix are cyclic intervals. -/
theorem Ends.intervals (h : Ends A z) (hi : Cyclic (insert z A) I) (hj : Cyclic (insert z A) J)
    (hi₀ : 0 ∈ I) (hi' : z ∉ I) (hj' : 0 ∉ J) (hjz : z ∈ J) :
    Cyclic (insert z A) (I ∪ J) ∧ Cyclic (insert z A) (I ∩ J) := by
  have gi := hi.linear h (.inr hi')
  have gj := hj.linear h (.inl hj')
  have sub : I ∩ J ⊆ insert z A := inter_subset_left.trans hi.1
  refine ⟨⟨union_subset hi.1 hj.1,.inr ⟨sdiff_subset,?_⟩⟩,⟨sub,.inl ⟨sub,?_⟩⟩⟩
  · intro a b c ha hb hc l u
    refine mem_sdiff.mpr ⟨hc,fun e => ?_⟩
    rcases mem_union.mp e with e | e
    · exact (mem_sdiff.mp ha).2 (mem_union_left _ (gi.2 hi₀ e (mem_sdiff.mp ha).1
        (Nat.zero_le _) l))
    · exact (mem_sdiff.mp hb).2 (mem_union_right _ (gj.2 e hjz (mem_sdiff.mp hb).1
        u (h.le (mem_sdiff.mp hb).1)))
  · intro a b c ha hb hc l u
    exact mem_inter.mpr ⟨gi.2 (mem_inter.mp ha).1 (mem_inter.mp hb).1 hc l u,
      gj.2 (mem_inter.mp ha).2 (mem_inter.mp hb).2 hc l u⟩

/-- The smaller-circle bounds on a candidate set, expressed back on
the old intervals. One unit remains available on any interval containing
both endpoints. -/
theorem pin_bounds (hr : Rank R) (hp : 0 < R {0,z}) (hb : B ⊆ A)
    (test : ∀ I, Cyclic A I → (B ∩ I).card ≤ pin z R I)
    (hi : Cyclic (insert z A) I) :
    (B ∩ I).card ≤ R I ∧ (0 ∈ I → z ∈ I → (B ∩ I).card < R I) := by
  have e := test _ (hi.restrict (subset_insert z A))
  have eq : B ∩ (I ∩ A) = B ∩ I := by
    ext j
    simp only [mem_inter]
    exact ⟨fun g => ⟨g.1,g.2.1⟩,fun g => ⟨g.1,g.2,hb g.1⟩⟩
  rw [eq,pin] at e
  refine ⟨((le_min_iff.mp e).1.trans (hr.mono inter_subset_left)),fun hi₀ hiz => ?_⟩
  have sub : both z (I ∩ A) ⊆ I := insert_subset hi₀ (insert_subset hiz inter_subset_left)
  have := hr.mono sub
  have := hr.both_pos hp (I ∩ A)
  omega

/-- Failure to extend a candidate by an endpoint yields a tight interval
containing it, even if the candidate already contains that endpoint. -/
theorem extension_failure (hr : Positroid (insert z A) (k+1) R)
    (hp : 0 < R {0,z}) (hb : B ⊆ A) (hc : B.card = k)
    (test : ∀ I, Cyclic A I → (B ∩ I).card ≤ pin z R I) (hi : i ∈ insert z A)
    (hn : R (insert i B) < k+1) :
    ∃ I, Cyclic (insert z A) I ∧ i ∈ I ∧ R I ≤ (B ∩ I).card := by
  by_cases h : i ∈ B
  · refine ⟨{i},⟨singleton_subset_iff.mpr hi,.inl ⟨singleton_subset_iff.mpr hi,?_⟩⟩,
      mem_singleton_self _,?_⟩
    · intro a b c ha hb _ l u
      simp only [mem_singleton] at ha hb ⊢
      omega
    · have := hr.unit.insert_le ∅ i
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton]
      simpa [hr.empty] using this
  by_contra! bad
  apply hn.not_ge
  apply hr.test _ (insert_subset hi (hb.trans (subset_insert _ _))) (by rw [card_insert_of_notMem h,hc])
  intro I hI
  by_cases hm : i ∈ I
  · have he : insert i B ∩ I = insert i (B ∩ I) := by
      ext u
      by_cases e : u = i <;> simp [e,hm]
    rw [he]
    exact (card_insert_le _ _).trans (bad I hI hm)
  · have he : insert i B ∩ I = B ∩ I := by
      ext u
      simp only [mem_inter,mem_insert]
      by_cases e : u = i
      · simp [e,hm]
      simp [e]
    rw [he]
    exact (pin_bounds hr.toRank hp hb test hI).1

/-- Identification of the adjacent pair preserves the positroid rank
conditions, provided the pair has positive rank. -/
theorem Positroid.pin (hr : Positroid (insert z A) (k+1) R) (h : Ends A z)
    (hp : 0 < R {0,z}) : Positroid A k (pin z R) := by
  refine ⟨hr.pin_rank hp,hr.pin_full h,hr.unit.pin_unit _,by simp [Circle.pin,hr.empty],?_⟩
  intro B hb hc test
  have bound := fun {I} => pin_bounds (I := I) hr.toRank hp hb test
  have fails (u : R (insert 0 B) < k+1) (v : R (insert z B) < k+1) : False := by
    obtain ⟨I,hi,a,b⟩ := extension_failure hr hp hb hc test h.zero u
    obtain ⟨J,hj,c,d⟩ := extension_failure hr hp hb hc test (mem_insert_self z A) v
    obtain ⟨hu,hs⟩ := h.intervals hi hj a (fun he => b.not_gt ((bound hi).2 a he))
      (fun he => d.not_gt ((bound hj).2 he c)) c
    have := (bound hu).2 (mem_union_left _ a) (mem_union_right _ c)
    have := (bound hs).1
    have := hr.sub I J
    have eq := card_union_add_card_inter (B ∩ I) (B ∩ J)
    rw [← inter_union_distrib_left, ← inter_inter_distrib_left] at eq
    omega
  change k ≤ min _ _
  apply le_min
  · have := hr.unit.insert_le B 0
    have := hr.unit.insert_le B z
    by_contra! e
    have u : R (insert 0 B) < k+1 := by omega
    have v : R (insert z B) < k+1 := by omega
    exact fails u v
  · have u := hr.mono (show insert 0 B ⊆ both z B from insert_subset_insert _ (subset_insert _ _))
    have v := hr.mono (show insert z B ⊆ both z B from subset_insert _ _)
    by_contra! e
    exact fails (by omega) (by omega)

end SymFun.HookRibbon.Circle
