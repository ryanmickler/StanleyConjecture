import StanleyConj.WindowDMain

/-!
# Proposition 65.2: `Γ = E · F` for a skew diagram with several pieces

The product `Γ(S) := E(T) F(T)` of a skew diagram `S = λ/μ` is determined by the pieces of `S`.
Let `S_1, …, S_k` be the components of `S` from the top right to the bottom left. Then
`Γ(S) = ∏_i Γ(S_i) · ∏_{i<j} X(S_i, S_j)`, where for `S_i` above and to the right of `S_j`
`X(S_i, S_j) = ∏_{rows r of S_i} ∏_{columns c of S_j}
  (d(s⁺) - d(t⁻))(d(s⁻) - d(t⁺)) / ((d(s⁻) - d(t⁻) - ε₁)(d(s⁻) - d(t⁻) + ε₂))`,
`s⁻, s⁺` the first and last box of `S_i` in the row `r`, `t⁻, t⁺` the first and last box of
`S_j` in the column `c`.

Here the pieces are given by diagrams `L_1, …, L_k ≥ μ`, with `S_i = L_i/μ`, `λ = μ ⊔ L_1 ⊔ ⋯ ⊔ L_k`,
and the only hypothesis is that `S_i` lies above and to the right of `S_j` for `i < j`
(`Sep`): the pieces need not be connected. The components of a skew diagram, from the top
right to the bottom left, satisfy this hypothesis.

As in `F`, the first factor of the numerator and of the denominator of `X` enter with the
opposite sign, `d(t⁻) - d(s⁺)` over `d(t⁻) - d(s⁻) + ε₁`; this gives the same quotient.

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026),
§65.7 ("The gap in (W), closed"), Proposition 65.2. `E` and `F` are defined in
`WindowDDefs.lean`.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

/-- `A` lies above and to the right of `B`: every box of `A` is in a row above and in a column
to the right of every box of `B`. -/
def Sep (A B : Finset (ℕ × ℕ)) : Prop := ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1 ∧ b.2 < a.2

/-- `Γ(T) = E(T) F(T)`; by (D) it depends only on the translation class of the skew diagram. -/
def Gamma (μ lam : YoungDiagram) : Ratio := E μ lam * F μ lam

/-- The factor of `X(S_a, S_b)` for the row `r` of `S_a = L_a/μ` and the column `c` of
`S_b = L_b/μ`, with `s⁻ = (r, μ_r)`, `s⁺ = (r, (L_a)_r - 1)` the first and last box of `S_a`
in the row `r`, and `t⁻ = (μ'_c, c)`, `t⁺ = ((L_b)'_c - 1, c)` the first and last box of `S_b`
in the column `c`: `(d(t⁻) - d(s⁺))(d(s⁻) - d(t⁺)) / ((d(t⁻) - d(s⁻) + ε₁)(d(s⁻) - d(t⁻) + ε₂))`. -/
def Xfac (μ La Lb : YoungDiagram) (r c : ℕ) : Ratio :=
  ⟨{-(deg (r, La.rowLen r - 1) - deg (μ.colLen c, c)),
      deg (r, μ.rowLen r) - deg (Lb.colLen c - 1, c)},
    {-(deg (r, μ.rowLen r) - deg (μ.colLen c, c) - eps1),
      deg (r, μ.rowLen r) - deg (μ.colLen c, c) + eps2}⟩

/-- `X(S_a, S_b) = ∏_{rows r of S_a} ∏_{columns c of S_b}` of the factors `Xfac`. -/
def Xpair (μ La Lb : YoungDiagram) : Ratio :=
  ∏ r ∈ rowsOf (skew μ La), ∏ c ∈ colsOf (skew μ Lb), Xfac μ La Lb r c

section Two

variable {μ la lb : YoungDiagram}

lemma rowLen_sup (la lb : YoungDiagram) (r : ℕ) :
    (la ⊔ lb).rowLen r = max (la.rowLen r) (lb.rowLen r) := by
  apply rowLen_eq_of_iff; intro j
  rw [mem_sup, mem_iff_lt_rowLen, mem_iff_lt_rowLen, lt_max_iff]

lemma colLen_sup (la lb : YoungDiagram) (c : ℕ) :
    (la ⊔ lb).colLen c = max (la.colLen c) (lb.colLen c) := by
  apply colLen_eq_of_iff; intro i
  rw [mem_sup, mem_iff_lt_colLen, mem_iff_lt_colLen, lt_max_iff]

lemma skew_sup : skew μ (la ⊔ lb) = skew μ la ∪ skew μ lb := by
  ext x; simp only [mem_skew, mem_union, mem_sup]; tauto

lemma Sep.disjoint {A B : Finset (ℕ × ℕ)} (h : Sep A B) : Disjoint A B := by
  rw [disjoint_left]; intro a ha hb; have := h a ha a hb; omega

/-- If `A` lies above and to the right of `B`, no row meets both `A` and `B`. -/
lemma Sep.rows {A B : Finset (ℕ × ℕ)} (h : Sep A B) {r : ℕ} (hA : r ∈ rowsOf A)
    (hB : r ∈ rowsOf B) : False := by
  obtain ⟨j, hj⟩ := mem_rowsOf.1 hA
  obtain ⟨j', hj'⟩ := mem_rowsOf.1 hB
  have := h _ hj _ hj'
  simp at this

/-- If `A` lies above and to the right of `B`, no column meets both `A` and `B`. -/
lemma Sep.cols {A B : Finset (ℕ × ℕ)} (h : Sep A B) {c : ℕ} (hA : c ∈ colsOf A)
    (hB : c ∈ colsOf B) : False := by
  obtain ⟨i, hi⟩ := mem_colsOf.1 hA
  obtain ⟨i', hi'⟩ := mem_colsOf.1 hB
  have := h _ hi _ hi'
  simp at this

lemma rowsOf_union (A B : Finset (ℕ × ℕ)) : rowsOf (A ∪ B) = rowsOf A ∪ rowsOf B :=
  image_union _ _

lemma colsOf_union (A B : Finset (ℕ × ℕ)) : colsOf (A ∪ B) = colsOf A ∪ colsOf B :=
  image_union _ _

lemma row_cases (ha : μ ≤ la) (hb : μ ≤ lb) (hsep : Sep (skew μ la) (skew μ lb)) (r : ℕ) :
    (r ∈ rowsOf (skew μ la) ∧ r ∉ rowsOf (skew μ lb) ∧
        la.rowLen r = (la ⊔ lb).rowLen r ∧ lb.rowLen r = μ.rowLen r) ∨
      (r ∉ rowsOf (skew μ la) ∧ r ∈ rowsOf (skew μ lb) ∧
        la.rowLen r = μ.rowLen r ∧ lb.rowLen r = (la ⊔ lb).rowLen r) ∨
      (r ∉ rowsOf (skew μ la) ∧ r ∉ rowsOf (skew μ lb) ∧
        la.rowLen r = μ.rowLen r ∧ lb.rowLen r = μ.rowLen r ∧
          (la ⊔ lb).rowLen r = μ.rowLen r) := by
  have h1 := rowLen_mono ha r
  have h2 := rowLen_mono hb r
  have hs := rowLen_sup la lb r
  by_cases hA : r ∈ rowsOf (skew μ la)
  · have hB : r ∉ rowsOf (skew μ lb) := fun h => hsep.rows hA h
    have e := rowLen_eq_of_not_mem_rowsOf hb hB
    left; refine ⟨hA, hB, ?_, e.symm⟩; rw [hs]; omega
  · have e := rowLen_eq_of_not_mem_rowsOf ha hA
    by_cases hB : r ∈ rowsOf (skew μ lb)
    · right; left; refine ⟨hA, hB, e.symm, ?_⟩; rw [hs]; omega
    · have e' := rowLen_eq_of_not_mem_rowsOf hb hB
      right; right; refine ⟨hA, hB, e.symm, e'.symm, ?_⟩; rw [hs]; omega

lemma col_cases (ha : μ ≤ la) (hb : μ ≤ lb) (hsep : Sep (skew μ la) (skew μ lb)) (c : ℕ) :
    (c ∈ colsOf (skew μ la) ∧ c ∉ colsOf (skew μ lb) ∧
        la.colLen c = (la ⊔ lb).colLen c ∧ lb.colLen c = μ.colLen c) ∨
      (c ∉ colsOf (skew μ la) ∧ c ∈ colsOf (skew μ lb) ∧
        la.colLen c = μ.colLen c ∧ lb.colLen c = (la ⊔ lb).colLen c) ∨
      (c ∉ colsOf (skew μ la) ∧ c ∉ colsOf (skew μ lb) ∧
        la.colLen c = μ.colLen c ∧ lb.colLen c = μ.colLen c ∧
          (la ⊔ lb).colLen c = μ.colLen c) := by
  have h1 := colLen_mono ha c
  have h2 := colLen_mono hb c
  have hs := colLen_sup la lb c
  by_cases hA : c ∈ colsOf (skew μ la)
  · have hB : c ∉ colsOf (skew μ lb) := fun h => hsep.cols hA h
    have e := colLen_eq_of_not_mem_colsOf hb hB
    left; refine ⟨hA, hB, ?_, e.symm⟩; rw [hs]; omega
  · have e := colLen_eq_of_not_mem_colsOf ha hA
    by_cases hB : c ∈ colsOf (skew μ lb)
    · right; left; refine ⟨hA, hB, e.symm, ?_⟩; rw [hs]; omega
    · have e' := colLen_eq_of_not_mem_colsOf hb hB
      right; right; refine ⟨hA, hB, e.symm, e'.symm, ?_⟩; rw [hs]; omega

/-- The divisor of the factor of `X` at a box `b` of `μ` whose row meets `S_a` and whose
column meets `S_b`: `L_{L_a}(b) U_{L_b}(b) / (L_μ(b) U_μ(b))`. -/
def Xterm (μ la lb : YoungDiagram) (b : ℕ × ℕ) : Div :=
  if b.1 ∈ rowsOf (skew μ la) ∧ b.2 ∈ colsOf (skew μ lb) then
    dirac (hL la b) + dirac (hU lb b) - dirac (hL μ b) - dirac (hU μ b)
  else 0

lemma Fd_split (ha : μ ≤ la) (hb : μ ≤ lb) (hsep : Sep (skew μ la) (skew μ lb)) {x : ℕ × ℕ}
    (hx : x ∈ μ) : Fd μ (la ⊔ lb) x = Fd μ la x + Fd μ lb x + Xterm μ la lb x := by
  obtain ⟨r, c⟩ := x
  have hnot : ¬ (r ∈ rowsOf (skew μ lb) ∧ c ∈ colsOf (skew μ la)) := by
    rintro ⟨hB, hA⟩
    obtain ⟨j, hj⟩ := mem_rowsOf.1 hB
    obtain ⟨i, hi⟩ := mem_colsOf.1 hA
    have := hsep _ hi _ hj
    simp only at this
    exact (mem_skew.1 hi).2 (μ.up_left_mem (by omega) le_rfl hx)
  simp only [Fd, Xterm, skew_sup, rowsOf_union, colsOf_union, mem_union]
  rcases row_cases ha hb hsep r with ⟨h1, h2, e1, e2⟩ | ⟨h1, h2, e1, e2⟩ | ⟨h1, h2, e1, e2, e3⟩ <;>
  rcases col_cases ha hb hsep c with ⟨h3, h4, f1, f2⟩ | ⟨h3, h4, f1, f2⟩ | ⟨h3, h4, f1, f2, f3⟩
  all_goals try (exfalso; apply hnot; constructor <;> assumption)
  all_goals simp only [h1, h2, h3, h4, true_or, or_true, false_or, or_false, true_and, and_true,
    false_and, and_false, ite_true, ite_false, dL, dU, hL, hU, e1, e2, f1, f2]
  all_goals try simp only [e3]
  all_goals try simp only [f3]
  all_goals abel

lemma sum_Xterm (ha : μ ≤ la) (hb : μ ≤ lb) (hsep : Sep (skew μ la) (skew μ lb)) :
    ∑ x ∈ μ.cells, Xterm μ la lb x = (Xpair μ la lb).toDiv := by
  have hfil : μ.cells.filter
      (fun x => x.1 ∈ rowsOf (skew μ la) ∧ x.2 ∈ colsOf (skew μ lb)) =
      rowsOf (skew μ la) ×ˢ colsOf (skew μ lb) := by
    ext ⟨r, c⟩
    simp only [mem_filter, mem_product, mem_cells]
    constructor
    · exact fun h => h.2
    · rintro ⟨hA, hB⟩
      refine ⟨?_, hA, hB⟩
      obtain ⟨j, hj⟩ := mem_rowsOf.1 hA
      obtain ⟨i, hi⟩ := mem_colsOf.1 hB
      have hs := hsep _ hj _ hi
      simp only at hs
      by_contra hrc
      have hrcla : (r, c) ∈ la := la.up_left_mem le_rfl (by omega) (mem_skew.1 hj).1
      have := hsep _ (mem_skew.2 ⟨hrcla, hrc⟩) _ hi
      simp at this
  rw [Xpair, Ratio.toDiv_prod]
  simp only [Ratio.toDiv_prod]
  unfold Xterm
  rw [← sum_filter, hfil, sum_product]
  apply sum_congr rfl; intro r hr; apply sum_congr rfl; intro c hc
  have hcA : c ∉ colsOf (skew μ la) := fun h => hsep.cols h hc
  have hrB : r ∉ rowsOf (skew μ lb) := fun h => hsep.rows hr h
  have e1 := colLen_eq_of_not_mem_colsOf ha hcA
  have e2 := rowLen_eq_of_not_mem_rowsOf hb hrB
  have hla1 : 1 ≤ la.rowLen r := by have := mem_rowsOf_skew.1 hr; omega
  have hlb1 : 1 ≤ lb.colLen c := by have := mem_colsOf_skew.1 hc; omega
  simp only [Xfac, Ratio.toDiv_mk, cnt_pair, hL, hU, deg, eps1, eps2, ← e1, ← e2,
    Prod.mk_sub_mk, Prod.neg_mk, Prod.mk_add_mk]
  push_cast [Nat.cast_sub hla1, Nat.cast_sub hlb1]
  ring_nf

/- Proof (source). Proposition 65.2 of `positivity_notes.md` §65.7, the step for two pieces.
Let $S = S_a \sqcup S_b$ with $S_a$ above and to the right of $S_b$, $T_a = (\mu, \mu\sqcup S_a)$,
$T_b = (\mu, \mu \sqcup S_b)$. Then $E(T) = E(T_a)E(T_b)$, because $E$ is a product over the
boxes of $S$ of values of $P_\mu$. A box $b$ of $\mu$ has a factor in $F(T_a)F(T_b)$ and not in
$F(T)$, or the reverse, only if its row meets $S_a$ and its column meets $S_b$ (a box whose
row meets $S_b$ and whose column meets $S_a$ is not in $\mu$); the other boxes have the same
factor on both sides (`Fd_split`, by the nine cases of the row and the column of $b$). For a
box $b = (r, c)$ with $r$ a row of $S_a$ and $c$ a column of $S_b$: it is in $R$, so it has
no factor in $F(T)$; in $F(T_a)$ it has $L_\mu(b)/L_{\mu\sqcup S_a}(b)$, in $F(T_b)$ it has
$U_\mu(b)/U_{\mu\sqcup S_b}(b)$, and $U_\mu(b) = d(s^-) - d(t^-) + \varepsilon_2$,
$L_\mu(b) = d(s^-) - d(t^-) - \varepsilon_1$, $L_{\mu\sqcup S_a}(b) = d(s^+) - d(t^-)$,
$U_{\mu\sqcup S_b}(b) = d(s^-) - d(t^+)$ (`sum_Xterm`). So
$\Gamma(S) = \Gamma(S_a)\Gamma(S_b)X(S_a, S_b)$. -/
/-- **Proposition 65.2** (`positivity_notes.md` §65.7) for two pieces: if `S_a = L_a/μ` lies
above and to the right of `S_b = L_b/μ`, then
`Γ(μ, L_a ⊔ L_b) = Γ(μ, L_a) · Γ(μ, L_b) · X(S_a, S_b)`. -/
theorem gamma_split (ha : μ ≤ la) (hb : μ ≤ lb) (hsep : Sep (skew μ la) (skew μ lb)) :
    Gamma μ (la ⊔ lb) ≈ Gamma μ la * Gamma μ lb * Xpair μ la lb := by
  have hab : μ ≤ la ⊔ lb := le_sup_of_le_left ha
  have hE : E μ (la ⊔ lb) = E μ la * E μ lb := by
    rw [E, E, E, skew_sup, prod_union hsep.disjoint]
  rw [Ratio.equiv_iff_toDiv]
  simp only [Gamma, Ratio.toDiv_mul, hE, toDiv_F hab, toDiv_F ha, toDiv_F hb,
    ← sum_Xterm ha hb hsep]
  rw [sum_congr rfl (fun x hx => Fd_split ha hb hsep hx), sum_add_distrib, sum_add_distrib]
  abel

end Two

/-! ### Several pieces -/

/-- The diagram `μ ⊔ L_1 ⊔ ⋯ ⊔ L_k`. -/
def supList (μ : YoungDiagram) (Ls : List YoungDiagram) : YoungDiagram := Ls.foldr (· ⊔ ·) μ

/-- `∏_{i<j} X(S_i, S_j)` for the pieces `S_i = L_i/μ`, in the order of the list. -/
def pairX (μ : YoungDiagram) : List YoungDiagram → Ratio
  | [] => 1
  | L :: rest => (rest.map (Xpair μ L)).prod * pairX μ rest

lemma le_supList (μ : YoungDiagram) (Ls : List YoungDiagram) : μ ≤ supList μ Ls := by
  induction Ls with
  | nil => exact le_rfl
  | cons L rest ih => exact le_sup_of_le_right ih

lemma supList_cons (μ L : YoungDiagram) (rest : List YoungDiagram) :
    supList μ (L :: rest) = L ⊔ supList μ rest := rfl

lemma mem_skew_supList {μ : YoungDiagram} {Ls : List YoungDiagram} {x : ℕ × ℕ} :
    x ∈ skew μ (supList μ Ls) ↔ ∃ L ∈ Ls, x ∈ skew μ L := by
  induction Ls with
  | nil => simp [supList, mem_skew]
  | cons L rest ih =>
    rw [supList_cons, skew_sup, mem_union, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

lemma Sep_supList {μ : YoungDiagram} {A : Finset (ℕ × ℕ)} {Ls : List YoungDiagram}
    (h : ∀ L ∈ Ls, Sep A (skew μ L)) : Sep A (skew μ (supList μ Ls)) := by
  intro a ha b hb
  obtain ⟨L, hL, hb'⟩ := mem_skew_supList.1 hb
  exact h L hL a ha b hb'

lemma Xpair_sup {μ L L' L'' : YoungDiagram} (h' : μ ≤ L') (h'' : μ ≤ L'')
    (hsep : Sep (skew μ L') (skew μ L'')) :
    Xpair μ L (L' ⊔ L'') = Xpair μ L L' * Xpair μ L L'' := by
  unfold Xpair
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro r _
  have hdisj : Disjoint (colsOf (skew μ L')) (colsOf (skew μ L'')) := by
    rw [disjoint_left]; intro c hA hB; exact hsep.cols hA hB
  rw [skew_sup, colsOf_union, prod_union hdisj]
  congr 1
  · apply prod_congr rfl
    intro c hc
    have e := colLen_eq_of_not_mem_colsOf h'' (fun h => hsep.cols hc h)
    have : (L' ⊔ L'').colLen c = L'.colLen c := by
      rw [colLen_sup, ← e]; exact max_eq_left (colLen_mono h' c)
    simp only [Xfac, this]
  · apply prod_congr rfl
    intro c hc
    have e := colLen_eq_of_not_mem_colsOf h' (fun h => hsep.cols h hc)
    have : (L' ⊔ L'').colLen c = L''.colLen c := by
      rw [colLen_sup, ← e]; exact max_eq_right (colLen_mono h'' c)
    simp only [Xfac, this]

lemma Xpair_supList {μ L : YoungDiagram} {Ls : List YoungDiagram} (hle : ∀ L' ∈ Ls, μ ≤ L')
    (hsep : Ls.Pairwise (fun L₁ L₂ => Sep (skew μ L₁) (skew μ L₂))) :
    Xpair μ L (supList μ Ls) = (Ls.map (Xpair μ L)).prod := by
  induction Ls with
  | nil =>
    have hS : skew μ μ = ∅ := by simp [skew]
    simp only [supList, List.foldr_nil, List.map_nil, List.prod_nil, Xpair, hS, colsOf,
      image_empty, prod_empty, prod_const_one]
  | cons L' rest ih =>
    rw [List.pairwise_cons] at hsep
    have hL' := hle L' List.mem_cons_self
    have hrest : ∀ L₂ ∈ rest, μ ≤ L₂ := fun L₂ h => hle L₂ (List.mem_cons_of_mem _ h)
    rw [supList_cons, Xpair_sup hL' (le_supList μ rest) (Sep_supList hsep.1), ih hrest hsep.2,
      List.map_cons, List.prod_cons]

lemma Gamma_self (μ : YoungDiagram) : Gamma μ μ ≈ 1 := by
  rw [Ratio.equiv_iff_toDiv, Gamma, Ratio.toDiv_mul, toDiv_F le_rfl, E, Ratio.toDiv_prod]
  have hS : skew μ μ = ∅ := by simp [skew]
  simp only [hS, sum_empty, zero_add, Ratio.toDiv_one]
  apply sum_eq_zero
  intro x _
  simp [Fd, dL, dU]

/- Proof (source). Proposition 65.2 of `positivity_notes.md` §65.7: with
$S' = S_2 \sqcup \dots \sqcup S_k$, the step for two pieces gives
$\Gamma(S) = \Gamma(S_1)\Gamma(S')X(S_1, S')$, and $X(S_1, S') = \prod_{j \ge 2} X(S_1, S_j)$
since the columns of $S'$ are those of the $S_j$ and the last box of $S'$ in a column of
$S_j$ is that of $S_j$ (`Xpair_supList`); then induction on $k$. -/
/-- **Proposition 65.2** (`positivity_notes.md` §65.7): for pieces `S_i = L_i/μ`
(`i = 1, …, k`, in the order of the list) with `S_i` above and to the right of `S_j` for
`i < j`, and `λ = μ ⊔ L_1 ⊔ ⋯ ⊔ L_k`,
`Γ(μ, λ) = ∏_i Γ(μ, L_i) · ∏_{i<j} X(S_i, S_j)`. -/
theorem prop65_2 (μ : YoungDiagram) (Ls : List YoungDiagram) (hle : ∀ L ∈ Ls, μ ≤ L)
    (hsep : Ls.Pairwise (fun L L' => Sep (skew μ L) (skew μ L'))) :
    Gamma μ (supList μ Ls) ≈ (Ls.map (Gamma μ)).prod * pairX μ Ls := by
  induction Ls with
  | nil =>
    simp only [supList, List.foldr_nil, List.map_nil, List.prod_nil, pairX, mul_one]
    exact Gamma_self μ
  | cons L rest ih =>
    rw [List.pairwise_cons] at hsep
    have hleL := hle L List.mem_cons_self
    have hrest : ∀ L' ∈ rest, μ ≤ L' := fun L' h => hle L' (List.mem_cons_of_mem _ h)
    have h1 := gamma_split hleL (le_supList μ rest) (Sep_supList hsep.1)
    have h2 := ih hrest hsep.2
    have h3 := Xpair_supList (L := L) hrest hsep.2
    rw [supList_cons, List.map_cons, List.prod_cons, pairX]
    rw [Ratio.equiv_iff_toDiv] at h1 h2 ⊢
    rw [h1, h3]
    simp only [Ratio.toDiv_mul] at h2 ⊢
    rw [h2]
    abel

end UnionCorr.Windowing
