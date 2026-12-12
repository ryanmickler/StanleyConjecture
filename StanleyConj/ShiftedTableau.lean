import StanleyConj.Partition
import Mathlib.Data.Finset.Card

/-!
# Column endpoints in Molev's rule

In A. I. Molev, *Littlewood–Richardson polynomials*,
[arXiv:0704.0065v3](https://arxiv.org/pdf/0704.0065v3#page=7), §2,
(2.1)–(2.2), pp. 6–7, a barred entry adds a box to the row it labels.
Here the labels, rows and columns all start at zero. Strict column decrease
means that the bottom-to-top word adds rows in increasing index order.
Consequently a column gives a legal chain precisely when its endpoint is
a partition and each added row occurs in that column.
-/

namespace ShiftedJack

open YoungDiagram Finset

/-- A box at both the row end and the column end. -/
def Corner (ρ : YoungDiagram) (b : ℕ × ℕ) : Prop :=
  ρ.rowLen b.1 = b.2 + 1 ∧ ρ.colLen b.2 = b.1 + 1

/-- A removable box at the same coordinates in the two inputs and the output. -/
def Shared (μ ν lam : YoungDiagram) (b : ℕ × ℕ) : Prop :=
  Corner μ b ∧ Corner ν b ∧ Corner lam b

namespace Molev

/-- The entry at (a,j) and the length of row t after j complete columns.
Entries outside the shape are zero. -/
structure Filling where
  e : ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℕ

/-- The reverse tableau of shape μ is bounded by the output. -/
structure Reverse (μ lam : YoungDiagram) (E : ℕ → ℕ → ℕ) : Prop where
  empty : ∀ a j, (a,j) ∉ μ → E a j = 0
  rows : ∀ a j k, j ≤ k → (a,k) ∈ μ → E a k ≤ E a j
  cols : ∀ a b j, a < b → (b,j) ∈ μ → E b j < E a j
  bound : ∀ j, (0,j) ∈ μ → (E 0 j,j) ∈ lam

/-- A chain of vertical strips recording the bars. An increase in row t
requires a cell labelled t. The endpoints are constant after the last column. -/
structure Valid (μ ν lam : YoungDiagram) (T : Filling) : Prop extends Reverse μ lam T.e where
  start : ∀ t, T.r 0 t = ν.rowLen t
  finish : ∀ k t, μ.rowLen 0 ≤ k → T.r k t = lam.rowLen t
  part : ∀ k t, T.r k (t+1) ≤ T.r k t
  step : ∀ j t, T.r (j+1) t = T.r j t ∨
    T.r (j+1) t = T.r j t + 1 ∧ ∃ a, (a,j) ∈ μ ∧ T.e a j = t

variable {μ ν lam : YoungDiagram} {T : Filling} {j a t : ℕ}

/-- An unbarred label is exactly a row unchanged in that column. -/
def Free (T : Filling) (a j : ℕ) : Prop :=
  T.r (j+1) (T.e a j) = T.r j (T.e a j)

instance (T : Filling) (a j : ℕ) : Decidable (Free T a j) :=
  by unfold Free; infer_instance

/-- Positions indexing the factors of (2.2). -/
def loose (μ : YoungDiagram) (T : Filling) :=
  μ.cells.filter fun b => Free T b.1 b.2

/-- The lengths in each row increase weakly. -/
theorem Valid.mono (h : Valid μ ν lam T) (t : ℕ) : Monotone (fun j => T.r j t) := by
  apply monotone_nat_of_le_succ
  intro k
  rcases h.step k t with e | ⟨e,_⟩ <;> omega

/-- Every intermediate row is bounded by the output. -/
theorem Valid.le (h : Valid μ ν lam T) (k t : ℕ) : T.r k t ≤ lam.rowLen t :=
  (h.mono t (Nat.le_max_left k (μ.rowLen 0))).trans_eq (h.finish _ _ (Nat.le_max_right ..))

/-- The row in which any entry can add a box reaches its column in the output. -/
theorem Valid.bound_cell (h : Valid μ ν lam T) (ha : (a,j) ∈ μ) :
    j < lam.rowLen (T.e a j) := by
  have ht := h.bound j (μ.up_left_mem (Nat.zero_le _) le_rfl ha)
  apply mem_iff_lt_rowLen.mp
  cases a with
  | zero => exact ht
  | succ b => exact lam.up_left_mem (h.cols _ _ _ (Nat.succ_pos b) ha).le le_rfl ht

/-- Trace a row back from its final length. Boundedness forces it to
reach column j no later than the end of column j. -/
theorem Valid.reach (h : Valid μ ν lam T) (hj : j < lam.rowLen t) :
    j < T.r (j+1) t := by
  suffices ∀ n k, μ.rowLen 0 ≤ k + n → min k (lam.rowLen t) ≤ T.r k t by
    have := this (μ.rowLen 0) (j+1) (by omega)
    omega
  intro n
  induction n with
  | zero => intro k hk; rw [h.finish k t (by omega)]; omega
  | succ n ih =>
    intro k hk
    have H := ih (k+1) (by omega)
    rcases h.step k t with e | ⟨e,a,ha,he⟩
    · omega
    have hb := h.bound_cell ha
    rw [he] at hb
    omega

/-- Unit specialization of every unbarred factor. -/
def Units (μ : YoungDiagram) (T : Filling) : Prop :=
  ∀ a j, (a,j) ∈ μ → Free T a j → T.r j (T.e a j) + a = j+1

/-- Unit factors force each unbarred entry to lie at the top of its column. -/
theorem Valid.top (h : Valid μ ν lam T) (u : Units μ T) (ha : (a,j) ∈ μ)
    (hf : Free T a j) : a = 0 ∧ T.r j (T.e a j) = j+1 := by
  have H := h.reach (h.bound_cell ha)
  have := u _ _ ha hf
  unfold Free at hf
  omega

/-- There is only one compatible filling with its barred column steps. -/
def Unique (μ ν lam : YoungDiagram) (T : Filling) : Prop :=
  ∀ U, Valid μ ν lam U → T = U

/-- A bar in column p can be delayed to column j if row t is constant
between them and the next row remains strictly shorter. -/
theorem no_delay (h : Valid μ ν lam T) (uniq : Unique μ ν lam T)
    {p : ℕ} (hp : p < j) (hj : (0,j) ∈ μ) (ht : T.e 0 j = t)
    (hs : T.r p t = j) (he : T.r (p+1) t = j+1) (hf : T.r (j+1) t = j+1)
    (hb : T.r j (t+1) ≤ j) : False := by
  let U : Filling := ⟨T.e, fun k s =>
    if s = t ∧ p < k ∧ k ≤ j then j else T.r k s⟩
  have hu : Valid μ ν lam U := by
    refine ⟨h.toReverse, ?_, ?_, ?_, ?_⟩
    · intro s; simp [U, h.start]
    · intro k s hk
      have := mem_iff_lt_rowLen.mp hj
      simp [U, show ¬ k ≤ j by omega, h.finish k s hk]
    · intro k s
      have hh := h.part k s
      change (if _ then _ else _) ≤ (if _ then _ else _)
      split_ifs with hi _ hjk
      · omega
      · have := h.mono (s+1) (show p+1 ≤ k by omega)
        dsimp only at this
        rw [hi.1, he] at this
        rw [hi.1] at hh
        omega
      · have := h.mono (s+1) (show k ≤ j by omega)
        dsimp only at this
        rw [hjk.1] at this ⊢
        omega
      · exact hh
    · intro k s
      by_cases st : s = t
      · subst s
        by_cases kp : k = p
        · subst k; left; simp [U, show p+1 ≤ j by omega, hs]
        by_cases kj : k = j
        · subst k; right
          refine ⟨?_,0,hj,ht⟩
          simp [U, hp, hf]
        by_cases hk : p < k ∧ k ≤ j
        · left; simp [U, hk.1, hk.2, show p < k+1 by omega, show k+1 ≤ j by omega]
        have hk' : ¬(p < k+1 ∧ k+1 ≤ j) := by omega
        simpa [U, hk, hk'] using h.step k t
      · simpa [U, st] using h.step k s
  have hx := congrArg (fun F : Filling => F.r (p+1) t) (uniq U hu)
  simp [U, he, show p+1 ≤ j by omega] at hx

/-- Raising the first entry of column j changes no bar if the old
entry was unbarred. Only equality with its left neighbour can prevent it. -/
theorem no_raise (h : Valid μ ν lam T) (uniq : Unique μ ν lam T)
    (hj : (0,j) ∈ μ) (ht : T.e 0 j = t) (hf : Free T 0 j)
    (hb : (t+1,j) ∈ lam) (hl : ∀ k, k < j → t < T.e 0 k) : False := by
  let U : Filling := ⟨fun a k => if a = 0 ∧ k = j then t+1 else T.e a k, T.r⟩
  have hu : Valid μ ν lam U := by
    refine ⟨⟨?_,?_,?_,?_⟩, h.start, h.finish, h.part, ?_⟩
    · intro a k hne
      have : ¬ (a = 0 ∧ k = j) := by rintro ⟨rfl,rfl⟩; contradiction
      simp [U, this, h.empty _ _ hne]
    · intro a k m hkm hm
      have := h.rows a k m hkm hm
      dsimp [U]
      split_ifs with e _ e₂
      · omega
      · obtain ⟨rfl,rfl⟩ := e
        exact hl k (by omega)
      · obtain ⟨rfl,rfl⟩ := e₂
        omega
      · assumption
    · intro a b k hab hbk
      have := h.cols a b k hab hbk
      simp only [U, show b ≠ 0 by omega, false_and, ↓reduceIte]
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; omega
      · assumption
    · intro k hk
      by_cases hk' : k = j
      · subst k; simpa [U] using hb
      simpa [U, hk'] using h.bound k hk
    · intro k s
      rcases h.step k s with e | ⟨e,a,ha,rfl⟩
      · exact Or.inl e
      have hh : ¬ (a = 0 ∧ k = j) := by
        rintro ⟨rfl,rfl⟩
        unfold Free at hf
        omega
      exact Or.inr ⟨e,a,ha,by simp [U, hh]⟩
  have hx := congrArg (fun F : Filling => F.e 0 j) (uniq U hu)
  simp [U, ht] at hx

/-- A unit unbarred cell with a left neighbour of equal value would
permit delaying that neighbour's bar. Hence its label is maximal. -/
theorem full_height (h : Valid μ ν lam T) (uniq : Unique μ ν lam T) (u : Units μ T)
    (hj : (0,j) ∈ μ) (hf : Free T 0 j) :
    lam.colLen j = T.e 0 j + 1 := by
  let t := T.e 0 j
  have hl : T.r j t = j+1 := (h.top u hj hf).2
  have hr : T.r (j+1) t = j+1 := hf.trans hl
  have hb := mem_iff_lt_colLen.mp (h.bound j hj)
  by_contra hn
  apply no_raise h uniq hj rfl hf (mem_iff_lt_colLen.mpr (by omega))
  intro k hk
  cases j with
  | zero => omega
  | succ p =>
    have ha := μ.up_left_mem le_rfl (Nat.le_succ p) hj
    have he := h.rows 0 p (p+1) (by omega) hj
    have he' := h.rows 0 k p (by omega) ha
    by_contra! hn'
    have ee : T.e 0 p = T.e 0 (p+1) := by omega
    subst t
    rcases h.step p (T.e 0 (p+1)) with hs | ⟨hs,_⟩
    · have hu := u 0 p ha (by unfold Free; rw [ee]; exact hs)
      rw [ee] at hu
      omega
    · have heq : T.r (p+1) (T.e 0 (p+1) + 1) = T.r p (T.e 0 (p+1) + 1) := by
        rcases h.step p (T.e 0 (p+1) + 1) with hh | ⟨_,a,ha',he''⟩
        · exact hh
        cases a with
        | zero => omega
        | succ a => have := h.cols 0 _ p (Nat.succ_pos a) ha'; rw [he'', ee] at this; omega
      have := h.part p (T.e 0 (p+1))
      have hh : T.r p (T.e 0 (p+1)) = p+1 := Nat.succ.inj (hs.symm.trans hl)
      exact no_delay (t := T.e 0 (p+1)) h uniq (Nat.lt_succ_self p) hj rfl hh hl hr
        (heq.le.trans (this.trans hh.le))

/-- Boundedness and unit weight exclude a bar before the chosen column
once the output column has its maximal permitted label. -/
theorem initial (h : Valid μ ν lam T) (uniq : Unique μ ν lam T) (u : Units μ T)
    (hj : (0,j) ∈ μ) (hf : Free T 0 j) :
    ν.rowLen (T.e 0 j) = j+1 := by
  let t := T.e 0 j
  have hl : T.r j t = j+1 := (h.top u hj hf).2
  have hr : T.r (j+1) t = j+1 := hf.trans hl
  have hb : T.r j (t+1) ≤ j := by
    by_contra! hn
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (hn.trans_le (h.le j (t+1))))
    rw [full_height h uniq u hj hf] at this
    exact lt_irrefl _ this
  have H : ∀ k, k ≤ j → T.r k t = j+1 → T.r 0 t = j+1 := by
    intro k
    induction k with
    | zero => exact fun _ he => he
    | succ p ih =>
      intro hp hq
      rcases h.step p t with he | ⟨he,_⟩
      · exact ih (by omega) (he.symm.trans hq)
      exact (no_delay (t := t) h uniq (show p < j by omega) hj rfl (by omega) hq hr hb).elim
  exact (h.start t).symm.trans (H j le_rfl hl)

/-- If a bar can be moved one column earlier without overtaking the
preceding row, the tableau is not unique. -/
theorem no_advance (h : Valid μ ν lam T) (uniq : Unique μ ν lam T)
    (hj : (0,j) ∈ μ) (ht : T.e 0 j = t) (hl : T.r j t = j+1)
    (hm : T.r (j+1) t = j+1) (hr : T.r (j+1+1) t = j+2)
    (hb : ∀ s, t = s+1 → j+2 ≤ T.r (j+1) s) : False := by
  let U : Filling := ⟨T.e, fun k s =>
    if s = t ∧ k = j+1 then j+2 else T.r k s⟩
  have hu : Valid μ ν lam U := by
    refine ⟨h.toReverse, ?_, ?_, ?_, ?_⟩
    · intro s; simp [U, h.start]
    · intro k s hk
      have hne : k ≠ j+1 := by
        rintro rfl
        have := h.finish _ t hk
        have := h.finish (j+1+1) t (by omega)
        omega
      simp [U, hne, h.finish k s hk]
    · intro k s
      have hh := h.part k s
      change (if _ then _ else _) ≤ (if _ then _ else _)
      split_ifs with hi _ hi'
      · omega
      · rw [hi.2]; exact hb s hi.1.symm
      · rw [hi'.1, hi'.2] at hh ⊢; exact hh.trans (hm.le.trans (Nat.le_succ _))
      · exact hh
    · intro k s
      by_cases st : s = t
      · subst s
        by_cases kj : k = j
        · subst k; right; exact ⟨by simp [U, hl],0,hj,ht⟩
        by_cases km : k = j+1
        · subst k; left; simp [U, hr]
        simpa [U, kj, km] using h.step k t
      · simpa [U, st] using h.step k s
  have hx := congrArg (fun F : Filling => F.r (j+1) t) (uniq U hu)
  simp [U, hm] at hx

/-- Any later addition in the same row would permit advancing the next
bar. If a preceding row must grow first, strictness forces its bar
in the second cell of both consecutive columns. -/
theorem terminal (h : Valid μ ν lam T) (uniq : Unique μ ν lam T) (u : Units μ T)
    (hj : (0,j) ∈ μ) (hf : Free T 0 j) :
    lam.rowLen (T.e 0 j) = j+1 := by
  let t := T.e 0 j
  have hl : T.r j t = j+1 := (h.top u hj hf).2
  have hm : T.r (j+1) t = j+1 := hf.trans hl
  have hle := h.le j t
  change lam.rowLen t = _
  by_contra hn
  have ht := h.reach (show j+1 < lam.rowLen t by omega)
  have hr : T.r (j+1+1) t = j+2 := by
    rcases h.step (j+1) t with h' | ⟨h',_⟩ <;> omega
  apply no_advance h uniq hj rfl hl hm hr
  intro s hs
  have h1 := h.part (j+1+1) s
  have h2 := h.part j s
  rw [← hs, hr] at h1
  rw [← hs, hl] at h2
  rcases h.step (j+1) s with e | ⟨_,a,ha,he⟩
  · omega
  have ha0 : a ≠ 0 := by
    rcases h.step (j+1) t with e | ⟨_,b,hb,hb'⟩
    · omega
    rintro rfl
    cases b with
    | zero => omega
    | succ b => have := h.cols 0 _ _ (Nat.succ_pos b) hb; rw [hb', he] at this; change t = s+1 at hs; omega
  have hx := μ.up_left_mem le_rfl (Nat.le_succ j) ha
  have hy := h.rows a j (j+1) (by omega) ha
  have hz : T.e a j < t := h.cols 0 _ j (by omega) hx
  have hag : T.e a j = s := by omega
  rcases h.step j s with e | ⟨e,_⟩
  · exact (ha0 (h.top u hx (by unfold Free; rw [hag]; exact e)).1).elim
  omega

/-- A corner of the output remains a corner in a subdiagram that
contains it. -/
theorem restrict_corner {ρ : YoungDiagram} {b : ℕ × ℕ}
    (h : Corner lam b) (hsub : ρ ≤ lam) (hb : b ∈ ρ) : Corner ρ b := by
  rcases b with ⟨s,k⟩
  obtain ⟨hr,hc⟩ := h
  change lam.rowLen s = k+1 at hr
  change lam.colLen k = s+1 at hc
  have hs := mem_iff_lt_rowLen.mp hb
  have hk := mem_iff_lt_colLen.mp hb
  constructor
  · by_contra hn
    change ρ.rowLen s ≠ k+1 at hn
    have := mem_iff_lt_rowLen.mp (hsub
      (mem_iff_lt_rowLen.mpr (show k+1 < ρ.rowLen s by omega)))
    omega
  · by_contra hn
    change ρ.colLen k ≠ s+1 at hn
    have := mem_iff_lt_colLen.mp (hsub
      (mem_iff_lt_colLen.mpr (show s+1 < ρ.colLen k by omega)))
    omega

/-- The chain witnesses containment of the second input. -/
theorem Valid.sub (h : Valid μ ν lam T) : ν ≤ lam := by
  rintro ⟨s,k⟩ hb
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hb).trans_le
    ((h.start s).symm.le.trans (h.le 0 s)))

/-- The position attached to an unbarred label is removable from
both ends of the barred chain. -/
theorem corners (h : Valid μ ν lam T) (uniq : Unique μ ν lam T) (u : Units μ T)
    (hj : (0,j) ∈ μ) (hf : Free T 0 j) :
    Corner ν (T.e 0 j,j) ∧ Corner lam (T.e 0 j,j) := by
  have hl : Corner lam (T.e 0 j,j) :=
    ⟨terminal h uniq u hj hf, full_height h uniq u hj hf⟩
  exact ⟨restrict_corner hl h.sub (mem_iff_lt_rowLen.mpr
    ((initial h uniq u hj hf).symm ▸ Nat.lt_succ_self j)), hl⟩

/-- The label in a full column of height t+1 is t−a in row a. -/
theorem packed (h : Valid μ ν lam T) (hs : Shared μ ν lam (t,j)) (ha : a ≤ t) :
    (a,j) ∈ μ ∧ T.e a j + a = t := by
  have hm : μ.colLen j = t+1 := hs.1.2
  have hl : lam.colLen j = t+1 := hs.2.2.2
  have mem (i : ℕ) (hi : i ≤ t) : (i,j) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  have aux (i k : ℕ) (hik : i ≤ k) (hk : k ≤ t) : T.e k j + k ≤ T.e i j + i := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := h.cols k (k+1) j (Nat.lt_succ_self _) (mem _ hk)
      specialize ih (by omega)
      omega
  have := aux 0 a (by omega) ha
  have := aux a t ha le_rfl
  have := mem_iff_lt_colLen.mp (h.bound j (mem _ (Nat.zero_le _)))
  exact ⟨mem a ha, by omega⟩

/-- Equality of a row at the two endpoints forbids bars on its label. -/
theorem fixed_label (h : Valid μ ν lam T) (he : ν.rowLen (T.e a j) = lam.rowLen (T.e a j)) :
    Free T a j := by
  apply le_antisymm _ (h.mono _ (Nat.le_succ _))
  exact (h.le _ _).trans (he.symm.le.trans ((h.start _).symm.le.trans
    (h.mono _ (Nat.zero_le _))))

/-- Two shared corners would force the smaller row label below the top
in a full column. Such an entry cannot be barred or unbarred. -/
theorem shared_unique (h : Valid μ ν lam T) (u : Units μ T) {b c : ℕ × ℕ}
    (hb : Shared μ ν lam b) (hc : Shared μ ν lam c) : b = c := by
  have aux : ∀ {s t i j : ℕ}, Shared μ ν lam (t,j) → Shared μ ν lam (s,i) → t ≤ s := by
    intro s t i j ht hs
    by_contra! hn
    obtain ⟨hm,he⟩ := packed h ht (Nat.sub_le t s)
    have hts : T.e (t-s) j = s := by omega
    have hf : Free T (t-s) j := fixed_label h (by
      rw [hts]; exact hs.2.1.1.trans hs.2.2.1.symm)
    have := (h.top u hm hf).1
    omega
  obtain ⟨t,j⟩ := b
  obtain ⟨s,i⟩ := c
  have e := le_antisymm (aux hb hc) (aux hc hb)
  subst s
  exact Prod.ext rfl (Nat.succ.inj (hb.1.1.symm.trans hc.1.1))

end Molev
end ShiftedJack
