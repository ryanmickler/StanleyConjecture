import StanleyConj.HoneycombLeaf

/-!
# Nesting of the recursively calculated relations

Increasing the arm enlarges H. Shortening the leg maps H to H by
increasing each row index by one. These two assertions imply each other
at a transpose node. This proves nesting without an analytic coordinate
change as in §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md` (6d4d077).
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


variable {n a l : ℕ} {T : Triple} (K : Type) [Field K]

/-- Shift each entry from index `i` to `i + 1`, inserting zero at index zero.
This shifts the stored list down one position and the French diagram up one row. -/
def down (n : ℕ) : Rows K n →ₗ[K] Rows K n where
  toFun u r := if h : 0 < r.2.val then u (r.1, ⟨r.2.val-1, by omega⟩) else 0
  map_add' u v := by ext r; by_cases h : 0 < r.2.val <;> simp [h]
  map_smul' c u := by ext r; by_cases h : 0 < r.2.val <;> simp [h]

/-- Increasing the arm can only add kept rows. -/
theorem kept_succ : eligible K n T a l ≤ eligible K n T (a+1) l :=
  fun _ hu i hi => hu i (fun h => hi (Nat.le_succ_of_le h))

/-- When the leg is shortened by one, shifting the rows preserves the
kept space. -/
theorem kept_down {u : Rows K n} (hu : u ∈ eligible K n T a (l+1)) :
    down K n u ∈ eligible K n T a l := by
  rintro ⟨s,i⟩ hi
  simp only [down, LinearMap.coe_mk, AddHom.coe_mk]
  split
  · rename_i h
    apply hu
    intro he
    apply hi
    unfold Kept at *
    simp only at he ⊢
    rw [show i.val-1+(l+1) = i.val+l by omega] at he
    have := T.anti s (Nat.sub_le i.val 1)
    omega
  · rfl

/-- The pairing interchanges its two arguments upon transposition. -/
theorem pairing_flip (T : Triple) (a l : ℕ) (u v : Rows K n) :
    pairing K T a l u v = pairing K T.dual l a v u := by
  simp only [pairing, rowForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨s,i⟩ := i
  obtain ⟨t,j⟩ := j
  by_cases h : s = t
  · subst t
    have h₁ : i.val+l < (T.part s).colLen j ↔ j.val < T.d s (i.val+l) :=
      mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
    have h₂ : i.val < (T.part s).colLen (j.val+a) ↔ j.val+a < T.d s i :=
      mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
    simp only [entry, show ∀ k, T.dual.d s k = (T.part s).colLen k by
      intro k; simp [Triple.d], h₁, h₂, true_and, and_comm]
    ring
  · simp [entry,h,Ne.symm h]

/-- On a kept column, increasing the row index by one has the same effect as
requiring a leg one unit longer. -/
theorem entry_down (T : Triple) (a l : ℕ) (s : Fin 3) (i k : Fin n)
    (hk : k.val = i.val+1) (j : Row n) (hj : Kept T.dual l a j) :
    entry K T a l (s,k) j = entry K T a (l+1) (s,i) j := by
  obtain ⟨t,j⟩ := j
  by_cases h : s = t
  · subst t
    have hc : (T.part s).colLen j - (T.part s).colLen (j.val+a) ≤ l := by
      simpa only [Kept, Triple.d, Triple.part_dual, rowLen_transpose] using hj
    have he : (j.val+a < T.d s k ∧ j.val < T.d s (k.val+l)) ↔
        (j.val+a < T.d s i ∧ j.val < T.d s (i.val+(l+1))) := by
      rw [show i.val+(l+1) = k.val+l by omega]
      refine ⟨fun h => ⟨h.1.trans_le (T.anti s (by omega)),h.2⟩,fun h => ⟨?_,h.2⟩⟩
      have hh := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
        (show j.val < (T.part s).rowLen (k.val+l) from h.2))
      exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr
        (show k.val < (T.part s).colLen (j.val+a) by omega))
    simp only [entry, true_and, he]
  · simp [entry,h]

/-- The final padded row contributes zero to the longer leg. -/
theorem pairing_down (fit : T.Fits n) (u : Rows K n) {v : Rows K n}
    (hv : v ∈ eligible K n T.dual l a) :
    pairing K T a l (down K n u) v = pairing K T a (l+1) u v := by
  cases n with
  | zero => simp [pairing]
  | succ n =>
    unfold pairing
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i =>
      u (s,i) * rowForm K T a (l+1) v (s,i))]
    have hz : down K (n+1) u (s,0) = 0 := by simp [down]
    have ht : rowForm K T a (l+1) v (s,Fin.last n) = 0 := by
      have h := (fit s (n+(l+1)) (by omega)).1
      simp [rowForm, entry, h]
    rw [hz, zero_mul, zero_add, ht, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : down K (n+1) u (s,i.succ) = u (s,i.castSucc) := by simp [down]; rfl
    rw [hi]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Kept T.dual l a j
    · rw [entry_down K T a l s i.castSucc i.succ rfl j hj]
    · simp [hv j hj]

/-- Interchanging the axes twice restores all three boundaries. -/
@[simp] theorem Triple.dual_dual (T : Triple) : T.dual.dual = T := by
  simp [Triple.dual]

/-- A common square also fits the dual triple. -/
theorem Triple.Fits.dual (h : T.Fits n) : T.dual.Fits n := by
  intro s i hi
  exact ⟨(h s i hi).2,by rw [Triple.dual_dual]; exact (h s i hi).1⟩

/-- Row relations are nested in the arm. Decreasing the leg by one
instead sends the relations into the new space by the index shift `down`.
Transposition exchanges the two inclusions. -/
theorem nested (t : Tree n T) (a l : ℕ) :
    relations K t a l ≤ relations K t (a+1) l ∧
    relations K t a (l+1) ≤ (relations K t a l).comap (down K n) := by
  induction t generalizing a l with
  | @leaf T hc fit small =>
    constructor
    · have h := (relations_le K (Tree.leaf hc fit small) a l).trans (kept_succ K)
      simpa only [relations, leafSpace, Nat.succ_ne_zero, false_and, if_false] using h
    · intro u hu
      change down K n u ∈ relations K (Tree.leaf hc fit small) a l
      rw [relations, leafSpace]
      split
      · rw [LinearMap.mem_ker, LinearMap.sum_apply]
        apply Finset.sum_eq_zero
        rintro ⟨s,i⟩ _
        by_cases hi : i.val = 0
        · simp [down, hi]
        · have hs : T.μ.size + T.ν.size = T.lam.size := lrCoeff_eq_one_size hc
          have hsize : (T.part s).size ≤ 1 := by unfold Triple.part; split_ifs <;> omega
          have hz : T.d s i = 0 :=
            Nat.eq_zero_of_not_pos fun h => hi ((tiny_width hsize i).2 h)
          simp [hz]
      · exact kept_down K (relations_le K _ _ _ hu)
  | @split T A B hc fit cut x y hx hy =>
    simp only [relations, convolution]
    constructor
    · refine iSup_le fun i => le_iSup_of_le (⟨i,by omega⟩ : Fin (a+2)) ?_
      change _ ≤ relations K x i.val l ⊓ relations K y (a+1-i.val) l
      rw [show a+1-i.val = (a-i.val)+1 by omega]
      exact inf_le_inf_left _ (hy _ _).1
    · refine iSup_le fun i u hu => Submodule.mem_iSup_of_mem i ?_
      exact ⟨(hx _ _).2 hu.1, (hy _ _).2 hu.2⟩
  | @dual T hc fit x hx =>
    simp only [relations]
    constructor
    · intro u hu
      refine ⟨kept_succ K hu.1, fun v hv => ?_⟩
      have hu' : u ∈ eligible K n T.dual.dual a l := by rw [Triple.dual_dual]; exact hu.1
      rw [pairing_flip, ← pairing_down K fit.dual v hu', ← pairing_flip]
      exact hu.2 _ ((hx l a).2 hv)
    · intro u hu
      refine ⟨kept_down K hu.1, fun v hv => ?_⟩
      rw [pairing_down K fit u (relations_le K x l a hv)]
      exact hu.2 _ ((hx l a).1 hv)

/-- The recursive annihilator is an increasing filtration in the arm. -/
theorem relations_mono (t : Tree n T) (l : ℕ) : Monotone (fun a => relations K t a l) :=
  monotone_nat_of_le_succ fun a => (nested K t a l).1

end UnionCorr.StanleySmooth.Honeycomb
end
