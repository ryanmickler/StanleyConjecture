import StanleyConj.HookRibbonToursExtraCycle
import StanleyConj.HookRibbonToursTriangleShared
import StanleyConj.HookRibbonToursInteriorRepairs
import StanleyConj.HookRibbonResidualConnectivity

/-!
# The positive contacts form an interior face in every ordinary rank

We complete the first assertion of Theorem 3 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`,
§§3–4. A proposed repair on one line can fail the ordinary support
test by pairing the extra endpoints. The alternative that restores a
single cycle passes this test, since the two switches leave all fixed
blank exits unchanged.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p a b : ℕ} {F : Finset (Site p)} {x : Site p}

/-- A switch involving only nonfixed inputs preserves the exit
of each fixed blank, whether the site is removed or restored. -/
theorem fixed_exit_erase {l k : ℕ} {s : Bool}
    (hx : x ∈ F) (hs : side x = s) (he : changeAt (F.erase x) x = swap l k)
    (hl : onLine p (if s then b else a) l) (hk : onLine p (if s then b else a) k)
    {t : Bool} {i : ℕ} (hi : i < p) (ne : i ≠ (if t then b else a)) :
    pos F t (length p) i = pos (F.erase x) t (length p) i := by
  rw [repair_position hx rfl hs he]
  split
  next h =>
    subst t
    have n₁ : i ≠ l := by rintro rfl; exact ne (hl.2 hi)
    have n₂ : i ≠ k := by rintro rfl; exact ne (hk.2 hi)
    rw [swap_apply_of_ne_of_ne n₁ n₂]
  next => rfl

/-- **Nonfixed contacts in ordinary ranks.** The full cycle selects
a switch that avoids pairing the two extra endpoints. Hence the
one-line alternative actually produces another ordinary facet. -/
theorem nonfixedShared_holds (a b : ℕ) : NonfixedShared (a+b+1) a b := by
  intro F hf x hx hn
  let p := a+b+1
  let s := side x
  let R := F.erase x
  let u := if s then b else a
  let v := if s then a else b
  have sum : p = u+v+1 := by unfold p u v; split <;> omega
  by_cases same : LineRepair u v F x
  · exact shared_of_lineRepair hf hx same
  obtain ⟨k,hk,ki,kj,sw⟩ := nonfixed_switches sum.le (paired_line hf _) hx hn same
  have line (c : Bool) : onLine p u (entry R x c) := by
    unfold R
    rw [erase_entry]
    exact hn c
  apply shared_of_cycle_switches (circuitRule a b) hf hx (entry_bound R x false)
    (entry_bound R x true) hk.1 (entries_ne R x) ki.symm kj.symm rfl
  intro l hl ρ z w hr hz hw cy
  obtain ⟨c,rfl⟩ : ∃ c : Bool, l = entry R x c := by
    rcases hl with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨y,sy,miss,he,valid⟩ := sw c
  refine ⟨y,sy,miss,valid ?_,he⟩
  intro _
  let G := insert y R
  have ey : G.erase y = R := erase_insert miss
  have gy : y ∈ G := mem_insert_self _ _
  have read : ReadsSlots (connect a b) G (ρ * swap z w) := by
    apply (readsSlots_repair_iff gy ey sy he hz hw).mpr
    simpa [mul_assoc] using hr
  have fix (t : Bool) (i : ℕ) (hi : i < p) (ne : i ≠ (if t then b else a)) :
      pos G t (length p) i = p+i := by
    have step := fixed_exit_erase gy sy (ey.symm ▸ he) (line c) hk hi ne
    rw [step,ey,← fixed_exit_erase hx rfl rfl (line false) (line true) hi ne]
    exact fixed_end (paired_line hf t) hi ne
  have stop := extra_unpaired read cy fix s
  rw [repair_position gy ey sy he,ite_eq_left rfl] at stop
  exact stop

/-- **Theorem 3, interiority.** Every ridge containing all the positive
contacts of an ordinary facet has a second completion. -/
theorem interiorContacts_holds (a b : ℕ) : InteriorContacts a b :=
  interiorContacts_of_nonfixed (nonfixedShared_holds a b)

end SymFun.HookRibbon.Circular.Tours

namespace SymFun.HookRibbon.Circular

open Tours

/-- **Ordinary shelling from connectivity and the large link test.** In
strictly positive ranks the order needs connectivity of label pairs over
prescribed faces and the sign test for large interior links. When
either rank is zero we use the unconditional end-rank shelling. The
theorem without hypotheses is `circularShelling_holds`. -/
theorem circularShelling_of_connectivity_and_signs {a b : ℕ}
    (conn : 0 < a → 0 < b → LabelPairsConnected (a+b+1) a b)
    (hl : 0 < a → 0 < b → LargeLinkSigns a b) :
    CircularShelling a b := by
  by_cases hz : a = 0 ∨ b = 0
  · exact circularShelling_of_zero hz
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  exact circularShelling_of_tours (circularConnected_iff_labels.mpr (conn ha hb))
    (facetCircuits_holds a b) (ridgeEntries_holds a b) (interiorContacts_holds a b) (hl ha hb)

end SymFun.HookRibbon.Circular
