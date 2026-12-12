import StanleyConj.ShiftedCorner
import StanleyConj.ShiftedMolev

/-!
# Deleting the common corner in Molev's rule

Column j is forced on both sides of a cut. Before deletion its labels
are t through zero, and afterwards t−1 through zero. The label t cannot
be barred in any column. All other bars remain on the same labels.
This gives a direct Schur proof independent of Jack specialization.
-/

open YoungDiagram Finset
open scoped Classical

namespace ShiftedJack.Molev
variable {μ ν lam η β γ : YoungDiagram} {t j e d a k : ℕ} {T : Filling}

/-- The replacement column has the full decreasing list of its new height.
The designated row of every intermediate partition is fixed. -/
def replace (t j d : ℕ) (T : Filling) : Filling :=
  ⟨fun a k => if k = j then t+d-(a+1) else T.e a k,
   fun k s => if s = t then j+d else T.r k s⟩

/-- The reverse column inequalities bound a label from both sides. -/
theorem bounds (h : Valid μ ν lam T) (ha : (a,k) ∈ μ) :
    μ.colLen k ≤ T.e a k + a + 1 ∧ T.e a k + a < lam.colLen k := by
  have aux (i p : ℕ) (hip : i ≤ p) (hp : (p,k) ∈ μ) : T.e p k + p ≤ T.e i k + i := by
    induction p, hip using Nat.le_induction with
    | base => exact le_rfl
    | succ p _ ih =>
      have := h.cols p (p+1) k (Nat.lt_succ_self _) hp
      specialize ih (μ.up_left_mem (Nat.le_succ _) le_rfl hp)
      omega
  have he := mem_iff_lt_colLen.mp ha
  have := aux a (μ.colLen k-1) (by omega) (mem_iff_lt_colLen.mpr (by omega))
  have := aux 0 a (by omega) ha
  have := mem_iff_lt_colLen.mp (h.bound k (μ.up_left_mem (Nat.zero_le _) le_rfl ha))
  omega

/-- Restoring a full column and the fixed row at the same height has
no effect, including outside the diagram. -/
theorem restore (h : Valid μ ν lam T)
    (hm : Site μ t j e) (hn : Site ν t j e) (hl : Site lam t j e) (d : ℕ) :
    replace t j e (replace t j d T) = T := by
  have he : (replace t j e (replace t j d T)).e = T.e := by
    funext i k
    by_cases hk : k = j
    · subst k
      simp only [replace, if_true]
      by_cases hi : (i,j) ∈ μ
      · have := bounds h hi; have := hm.col; have := hl.col; omega
      · have := mt mem_iff_lt_colLen.mpr hi
        rw [h.empty _ _ hi, ← hm.col]; omega
    simp [replace,hk]
  have hr : (replace t j e (replace t j d T)).r = T.r := by
    funext k s
    by_cases hs : s = t
    · subst s
      have hu := h.le k t
      have hz : T.r 0 t ≤ T.r k t := h.mono _ (Nat.zero_le _)
      rw [h.start, hn.row] at hz
      rw [hl.row] at hu
      simp [replace, le_antisymm hz hu]
    simp [replace,hs]
  exact congrArg₂ Filling.mk he hr

/-- Away from the distinguished column the two diagrams agree. -/
def Away (μ η : YoungDiagram) (t j : ℕ) : Prop :=
  (∀ s, s ≠ t → μ.rowLen s = η.rowLen s) ∧
    ∀ k, k ≠ j → μ.colLen k = η.colLen k

/-- Reversing the comparison preserves agreement. -/
theorem Away.symm (h : Away μ η t j) : Away η μ t j :=
  ⟨fun s hs => (h.1 s hs).symm,fun k hk => (h.2 k hk).symm⟩

/-- Membership transfers in every unmodified column. -/
theorem Away.mem (h : Away μ η t j) (hk : k ≠ j) : (a,k) ∈ μ ↔ (a,k) ∈ η := by
  rw [mem_iff_lt_colLen,mem_iff_lt_colLen,h.2 k hk]

/-- Replacing the full column preserves row and column inequalities.
Neighbouring columns have height at least t on the left and at most t
on the right, with the sharper bounds from the target diagram. -/
theorem reverse_replace (h : Valid μ ν lam T)
    (m : Away μ η t j) (l : Away lam γ t j)
    (hm : Site η t j d) (hl : Site γ t j d) :
    Reverse η γ (replace t j d T).e := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i k he
    by_cases hk : k = j
    · subst k
      have := mt mem_iff_lt_colLen.mpr he
      simp only [replace, if_true, ← hm.col]; omega
    simp [replace,hk,h.empty i k (mt (m.mem hk).mp he)]
  · intro i k q hk hi
    by_cases hq : q = j
    · subst q
      rcases hk.eq_or_lt with rfl|hkj
      · exact le_rfl
      have hi' := η.up_left_mem le_rfl hk hi
      have hb := (bounds h ((m.mem hkj.ne).mpr hi')).1
      rw [m.2 k hkj.ne] at hb
      have := η.colLen_anti _ _ hk
      have := hm.col
      simp only [replace, if_true, if_neg hkj.ne]; omega
    have hμ := (m.mem hq).mpr hi
    by_cases hj : k = j
    · subst k
      have hb := (bounds h hμ).2
      rw [l.2 q hq] at hb
      have := γ.colLen_anti _ _ hk
      have := hl.col
      simp only [replace, if_true, if_neg hq]; omega
    simpa [replace,hq,hj] using h.rows i k q hk hμ
  · intro a b k hab hb
    by_cases hk : k = j
    · subst k
      have := mem_iff_lt_colLen.mp hb
      simp only [replace, if_true, ← hm.col]; omega
    simpa [replace,hk] using h.cols a b k hab ((m.mem hk).mpr hb)
  · intro k hk
    by_cases hj : k = j
    · subst k
      have := mem_iff_lt_colLen.mp hk
      have := hm.col
      simp only [replace, if_true, mem_iff_lt_colLen, hl.col]; omega
    simpa [replace,hj] using (l.mem hj).mp (h.bound k ((m.mem hj).mpr hk))

/-- The replacement leaves the set of barred labels in each column
unchanged. No label equal to t can be barred. -/
theorem replace_step (h : Valid μ ν lam T) (m : Away μ η t j)
    (h0 : Site lam t j e) (hm : Site η t j d) (k s : ℕ) :
    let U := replace t j d T
    U.r (k+1) s = U.r k s ∨ U.r (k+1) s = U.r k s + 1 ∧
      ∃ a, (a,k) ∈ η ∧ U.e a k = s := by
  by_cases hs : s = t
  · simp [replace,hs]
  rcases h.step k s with he|⟨he,a,ha,he'⟩
  · simp [replace,hs,he]
  refine Or.inr ⟨by simp [replace,hs,he],?_⟩
  by_cases hk : k = j
  · subst k
    have hu := (bounds h ha).2
    have := h0.col
    have := h0.small
    have := hm.col
    refine ⟨t+d-(s+1),mem_iff_lt_colLen.mpr (by omega),?_⟩
    simp only [replace, if_true]; omega
  exact ⟨a,(m.mem hk).mp ha,by simp [replace,hk,he']⟩

/-- The endpoints in the modified row give partitions: the rows above
are bounded below by the initial shape and those below are bounded
above by the final shape. -/
theorem valid_replace (h : Valid μ ν lam T)
    (m : Away μ η t j) (n : Away ν β t j) (l : Away lam γ t j)
    (h0 : Site lam t j e) (hm : Site η t j d) (hn : Site β t j d)
    (hl : Site γ t j d) : Valid η β γ (replace t j d T) := by
  let U := replace t j d T
  have step := replace_step h m h0 hm
  have hs (s : ℕ) : U.r 0 s = β.rowLen s := by
    by_cases hst : s = t
    · simp [U,replace,hst,hn.row]
    simp [U,replace,hst,h.start,n.1 s hst]
  have lo (k s : ℕ) : β.rowLen s ≤ U.r k s := by
    by_cases hst : s = t
    · simp [U,replace,hst,hn.row]
    simp only [U,replace,if_neg hst,← n.1 s hst,← h.start]
    exact h.mono _ (Nat.zero_le _)
  have hi (k s : ℕ) : U.r k s ≤ γ.rowLen s := by
    by_cases hst : s = t
    · simp [U,replace,hst,hl.row]
    simp [U,replace,hst,← l.1 s hst,h.le]
  refine ⟨reverse_replace h m l hm hl,hs,?_,?_,step⟩
  · intro k s hk
    have aux (p : ℕ) : U.r (k+p) s = U.r k s := by
      induction p with
      | zero => rfl
      | succ p ih =>
        rcases step (k+p) s with he|⟨_,a,ha,_⟩
        · exact he.trans ih
        have := mem_iff_lt_rowLen.mp (η.up_left_mem (Nat.zero_le _) le_rfl ha)
        omega
    change U.r k s = _
    rw [← aux (μ.rowLen 0)]
    by_cases he : s = t
    · simp [U,replace,he,hl.row]
    simp [U,replace,he,h.finish _ _ (show μ.rowLen 0 ≤ k + μ.rowLen 0 by omega),l.1 s he]
  · intro k s
    by_cases hst : s = t
    · subst s
      exact (hi k _).trans ((γ.rowLen_anti t (t+1) (by omega)).trans
        (by simp [replace,hl.row]))
    by_cases hst' : s+1 = t
    · exact le_trans (by simp [replace,hst',hn.row]) ((β.rowLen_anti s (s+1)
        (by omega)).trans (lo k _))
    simpa [replace,hst,hst'] using h.part k s

/-- The tableau bijection changes only the full column and fixed row. -/
theorem card_cut (m : Cut μ η (t,j)) (n : Cut ν β (t,j)) (l : Cut lam γ (t,j)) :
    (tabs μ ν lam).card = (tabs η β γ).card := by
  have M : Away μ η t j := ⟨fun _ => m.row_eq,fun _ => m.col_eq⟩
  have N : Away ν β t j := ⟨fun _ => n.row_eq,fun _ => n.col_eq⟩
  have L : Away lam γ t j := ⟨fun _ => l.row_eq,fun _ => l.col_eq⟩
  apply card_bij (fun T _ => replace t j 0 T)
  · intro U hu
    exact mem_tabs.mpr (valid_replace (mem_tabs.mp hu) M N L l.before m.after n.after l.after)
  · intro U hu V hv he
    have hh := congrArg (replace t j 1) he
    rwa [restore (mem_tabs.mp hu) m.before n.before l.before,
      restore (mem_tabs.mp hv) m.before n.before l.before] at hh
  · intro U hu
    exact ⟨replace t j 1 U,mem_tabs.mpr (valid_replace (mem_tabs.mp hu)
      M.symm N.symm L.symm l.after m.before n.before l.before),
      restore (mem_tabs.mp hu) m.after n.after l.after 1⟩

/-- In defect zero all factors are absent. -/
theorem value_top (he : μ.size + ν.size = lam.size) :
    shiftedLR μ ν lam = (tabs μ ν lam).card := by
  unfold shiftedLR doubleLR total
  have H : ∀ T ∈ tabs μ ν lam, wt μ T (fun k => -k) = 1 := by
    intro U hu
    have := balance (mem_tabs.mp hu)
    rw [wt,card_eq_zero.mp (show (loose μ U).card = 0 by omega),prod_empty]
  rw [sum_congr rfl H]; simp

/-- A common removable corner in defect one forces exactly one
unbarred cell, even when the coefficient exceeds one. -/
theorem value_one (hs : Shared μ ν lam (t,j))
    (hd : μ.size + ν.size = lam.size+1) (z : ℤ → ℤ) :
    doubleLR μ ν lam z = (tabs μ ν lam).card * root z (t,j) := by
  have H : ∀ T ∈ tabs μ ν lam, wt μ T z = root z (t,j) := by
    intro U hu
    have h := mem_tabs.mp hu
    obtain ⟨ha,he⟩ := packed h hs (Nat.zero_le t)
    rw [Nat.add_zero] at he
    have hf : Free U 0 j := fixed_label h (by
      rw [he]; exact hs.2.1.1.trans hs.2.2.1.symm)
    have hv := balance h
    have hb : (0,j) ∈ loose μ U := mem_filter.mpr ⟨ha,hf⟩
    have heq : loose μ U = {(0,j)} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by rw [card_singleton]; omega)
        |>.symm
    have hlo : U.r 0 t ≤ U.r j t := h.mono _ (Nat.zero_le _)
    rw [h.start, show ν.rowLen t = j+1 from hs.2.1.1] at hlo
    have hhi := h.le j t
    rw [show lam.rowLen t = j+1 from hs.2.2.1] at hhi
    rw [wt,heq,prod_singleton]
    simp only [left, right, root, he, le_antisymm hhi hlo]
    congr 2 <;> omega
  rw [doubleLR,total,sum_congr rfl H]; simp

/-- Deleting the common corner identifies the shifted coefficient with
the ordinary LR coefficient of the three smaller shapes. -/
theorem deletion {b : ℕ × ℕ} (m : Cut μ η b) (n : Cut ν β b) (l : Cut lam γ b)
    (hd : μ.size + ν.size = lam.size+1) :
    (shiftedLR μ ν lam : ℚ) = _root_.lrCoeff η β γ := by
  rcases b with ⟨s,q⟩
  have hd' : η.size + β.size = γ.size := by
    rw [m.size,n.size,l.size] at hd; omega
  rw [← top_eq hd',value_top hd',shiftedLR,
    value_one ⟨m.corner,n.corner,l.corner⟩ hd,card_cut m n l]
  have hr : root (fun k => -k) (s,q) = 1 := by simp only [root]; omega
  rw [hr,mul_one]

/-- In positive defect, multiplicity one is equivalent to defect one
and a common corner whose deletion gives ordinary multiplicity one. -/
theorem strict_iff (hd : lam.size < μ.size + ν.size) :
    shiftedLR μ ν lam = 1 ↔ μ.size + ν.size = lam.size+1 ∧
      ∃ b η β γ, Cut μ η b ∧ Cut ν β b ∧ Cut lam γ b ∧ _root_.lrCoeff η β γ = 1 := by
  constructor
  · intro hc
    obtain ⟨hs,b,hb,_⟩ := strict hc hd
    obtain ⟨η,m⟩ := hb.1.exists_cut
    obtain ⟨β,n⟩ := hb.2.1.exists_cut
    obtain ⟨γ,l⟩ := hb.2.2.exists_cut
    exact ⟨hs,b,η,β,γ,m,n,l,by rw [← deletion m n l hs, hc]; norm_num⟩
  · rintro ⟨hs,b,η,β,γ,m,n,l,hc⟩
    rw [← deletion m n l hs] at hc
    exact_mod_cast hc

end ShiftedJack.Molev
