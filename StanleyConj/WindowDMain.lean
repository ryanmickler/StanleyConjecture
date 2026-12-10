import StanleyConj.WindowDSteps

/-!
# Lemma C, the identity (D), and the connected case (§65.6)

This file proves the identity (D), that `E(T) F(T)` depends only on the skew diagram `λ/μ` up
to a translation, and its consequence for a connected skew diagram. The quotients `E`, `F` and
the operations of the steps E1, E2, E2ᵗ are defined in `WindowDDefs.lean`, and the identities of
the steps are proved in `WindowDSteps.lean`.

* `Step`: one step E1, E2 or E2ᵗ between pairs `(μ, λ)` with `μ ≤ λ`.
* `lemmaC`: if the skew diagram of `(μ', λ')` is a translate of that of `(μ, λ)`, the two
  pairs are connected by steps E1, E2, E2ᵗ and their inverses.
* `ef_translation_invariant`, the identity **(D)**: `E(T) F(T)` depends only on the translation
  class of the skew diagram `S`.
* `windowE_connected`: for connected `S`, `E(T_R)/E(T) = F(T)`, with `T_R` the windowed pair
  (the rows and columns that do not meet `S` removed); `F(T_R) = 1` (`windowF_eq_one`).

**Sources.**
* `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026): the steps E1,
  E2, E2ᵗ and Lemma C in §65.6 (with the repair of §65.7), (D) in §65.3 and §65.6, the connected
  case at the end of §65.6, and the dictionary with Bravi–Gandini in §65.9.
* R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3, Theorem 2.10 (Locality):
  for `λ/μ` inside a rectangular window `R`, `g^λ_{μν} = F^λ_{μ,R} g^{λ_R}_{μ_R ν}`. Its proof
  derives this from Bravi–Gandini, box by box.
* P. Bravi, J. Gandini, *Some combinatorial properties of skew Jack symmetric functions*,
  Electron. J. Combin. 29(2) (2022), Theorem 10 and Corollary 11 (arXiv:2107.00453v1: Theorem 6
  and Corollary 7): if `λ̃/μ̃` is a translate of `λ/μ`, then
  `c_{μ,λ} c'_{λ,μ} J_{λ̃/μ̃} = c_{μ̃,λ̃} c'_{λ̃,μ̃} J_{λ/μ}`. Their proof is combinatorial, from
  Stanley's formula for skew Jack functions (Stanley 1989, Theorem 6.3). The journal version
  corrects the definition of "coincide up to translation".

(D) and the connected case are identities of multisets of linear forms. With the window germ
statement (A) of `positivity_notes.md` they give `𝔤(T) = F(T) 𝔤(T_R)` for connected `S`, and that
`𝔤(T)/F(T)` depends only on `ν` and on the translation class of `S`. These Jack statements are
published in the two papers listed in the Sources paragraph. Not in either paper: (A), (D) as an
identity of linear forms, and Proposition 65.2 for components that move separately.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

/-! ### The moves -/

/-- One step E1, E2 or E2ᵗ of §65.6 between pairs `(μ, λ)` with `μ ≤ λ`: adding a box
`(r, w) ∉ λ` that can be added to `μ` and to `λ` (so `λ_r = μ_r = w`); a new first row of
length `w₀ ≥ λ_0`; a new first column of length `h₀ ≥ ℓ(λ)`. -/
inductive Step : YoungDiagram × YoungDiagram → YoungDiagram × YoungDiagram → Prop
  | e1 {μ lam : YoungDiagram} (hle : μ ≤ lam) (r w : ℕ) (hb : (r, w) ∉ lam)
      (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
      (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
      Step (μ, lam) (addCell μ (r, w) hμ, addCell lam (r, w) hla)
  | e2 {μ lam : YoungDiagram} (hle : μ ≤ lam) (w0 : ℕ) (h : lam.rowLen 0 ≤ w0) :
      Step (μ, lam) (newRow μ w0 (le_trans (rowLen_mono hle 0) h), newRow lam w0 h)
  | e2t {μ lam : YoungDiagram} (hle : μ ≤ lam) (h0 : ℕ) (h : lam.colLen 0 ≤ h0) :
      Step (μ, lam) (newCol μ h0 (le_trans (colLen_mono hle 0) h), newCol lam h0 h)

lemma step_EF {p q : YoungDiagram × YoungDiagram} (h : Step p q) :
    E q.1 q.2 * F q.1 q.2 ≈ E p.1 p.2 * F p.1 p.2 := by
  cases h with
  | e1 hle r w hb hμ hla => exact e1_EF hle hb hμ hla
  | e2 hle w0 h => exact e2_EF hle w0 h
  | e2t hle h0 h => exact e2t_EF hle h0 h

lemma eqvGen_EF {p q : YoungDiagram × YoungDiagram} (h : Relation.EqvGen Step p q) :
    E p.1 p.2 * F p.1 p.2 ≈ E q.1 q.2 * F q.1 q.2 := by
  induction h with
  | rel _ _ h => exact Ratio.equiv_symm (step_EF h)
  | refl => exact Ratio.equiv_refl _
  | symm _ _ _ ih => exact Ratio.equiv_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact Ratio.equiv_trans ih1 ih2

/-! ### Translates -/

/-- The integer coordinates `(row, column)` of a box. -/
def toZ (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

lemma toZ_injective : Function.Injective toZ := by
  intro p q h
  simp only [toZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- `S'` is a translate of `S`: there is `v ∈ ℤ²` with `S' = S + v` as sets of boxes of `ℤ²`. -/
def IsTranslate (S S' : Finset (ℕ × ℕ)) : Prop :=
  ∃ v : ℤ × ℤ, S'.image toZ = S.image (fun p => toZ p + v)

lemma image_toZ_shift (S : Finset (ℕ × ℕ)) (a b : ℕ) :
    (S.image (fun s => (s.1 + a, s.2 + b))).image toZ =
      S.image (fun p => toZ p + ((a : ℤ), (b : ℤ))) := by
  rw [image_image]
  apply image_congr
  intro p _
  simp [toZ]

lemma cells_eq_union {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    lam.cells = μ.cells ∪ skew μ lam :=
  (union_sdiff_of_subset hle).symm

/-! ### Lemma C -/

/-- Two pairs with the same skew diagram and `μ₁ ≤ μ₂` are connected by steps E1: the boxes
of `μ₂ ∖ μ₁` are added one at a time, each time a box minimal in `μ₂ ∖ μ₁`. -/
lemma connect_of_le (S : Finset (ℕ × ℕ)) (n : ℕ) :
    ∀ μ₁ l₁ μ₂ l₂ : YoungDiagram, μ₁ ≤ l₁ → μ₂ ≤ l₂ → skew μ₁ l₁ = S → skew μ₂ l₂ = S →
      μ₁ ≤ μ₂ → (μ₂.cells \ μ₁.cells).card = n → Relation.EqvGen Step (μ₁, l₁) (μ₂, l₂) := by
  induction n with
  | zero =>
    intro μ₁ l₁ μ₂ l₂ h1 h2 hS1 hS2 h12 hc
    have hsub : μ₂.cells ⊆ μ₁.cells := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hc; exact hc
    have hμ : μ₁ = μ₂ := le_antisymm h12 hsub
    subst hμ
    have hlam : l₁ = l₂ := by
      apply YoungDiagram.ext
      rw [cells_eq_union h1, cells_eq_union h2, hS1, hS2]
    subst hlam
    exact Relation.EqvGen.refl _
  | succ n ih =>
    intro μ₁ l₁ μ₂ l₂ h1 h2 hS1 hS2 h12 hc
    have hne : (μ₂.cells \ μ₁.cells).Nonempty := by
      rw [← card_pos, hc]; exact Nat.succ_pos n
    obtain ⟨⟨r, w⟩, hbD, hmin⟩ := exists_min_image (μ₂.cells \ μ₁.cells) (fun b => b.1 + b.2) hne
    have hbD' := mem_sdiff.1 hbD
    obtain ⟨hb2, hb1⟩ := hbD'
    have hlow : IsLowerSet (↑(insert (r, w) μ₁.cells) : Set (ℕ × ℕ)) := by
      rintro y ⟨i, j⟩ hxy hy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_cells] at hy ⊢
      rcases hy with rfl | hy
      · by_cases hx : (i, j) = (r, w)
        · exact Or.inl hx
        · right
          by_contra hx1
          have hx2 : (i, j) ∈ μ₂ := μ₂.isLowerSet hxy hb2
          have := hmin (i, j) (mem_sdiff.2 ⟨hx2, hx1⟩)
          obtain ⟨h1', h2'⟩ := Prod.mk_le_mk.1 hxy
          simp only at this
          exact hx (by rw [Prod.mk.injEq]; omega)
      · exact Or.inr (μ₁.isLowerSet hxy hy)
    have hblam : (r, w) ∉ l₁ := by
      intro h
      have : (r, w) ∈ skew μ₁ l₁ := mem_skew.2 ⟨h, hb1⟩
      rw [hS1, ← hS2] at this
      exact (mem_skew.1 this).2 hb2
    have hla := e1_lowerSet h1 hlow
    refine Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Step.e1 h1 r w hblam hlow hla)) ?_
    apply ih _ _ _ _ (addCell_le h1 hlow hla) h2 (by rw [skew_addCell hblam hlow hla, hS1]) hS2
    · intro x hx
      have hx' : x ∈ addCell μ₁ (r, w) hlow := hx
      rw [mem_addCell] at hx'
      rcases hx' with rfl | hx'
      · exact hb2
      · exact h12 hx'
    · show (μ₂.cells \ insert (r, w) μ₁.cells).card = n
      rw [sdiff_insert, card_erase_of_mem hbD, hc]
      rfl

/-- Two pairs with the same skew diagram `S` are connected by steps E1 and their inverses,
through `(μ ∩ μ', λ ∩ λ')`, whose skew diagram is `S`. -/
lemma connect_of_skew_eq {μ lam μ' lam' : YoungDiagram} (hle : μ ≤ lam) (hle' : μ' ≤ lam')
    (hS : skew μ lam = skew μ' lam') : Relation.EqvGen Step (μ, lam) (μ', lam') := by
  have hinf : μ ⊓ μ' ≤ lam ⊓ lam' := inf_le_inf hle hle'
  have hSinf : skew (μ ⊓ μ') (lam ⊓ lam') = skew μ lam := by
    ext x
    simp only [mem_skew, mem_inf]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      by_cases hxμ : x ∈ μ
      · have hxμ' : x ∉ μ' := fun h => hx3 ⟨hxμ, h⟩
        have : x ∈ skew μ' lam' := mem_skew.2 ⟨hx2, hxμ'⟩
        rw [← hS] at this
        exact mem_skew.1 this
      · exact ⟨hx1, hxμ⟩
    · rintro ⟨hx1, hx2⟩
      have : x ∈ skew μ' lam' := by rw [← hS]; exact mem_skew.2 ⟨hx1, hx2⟩
      exact ⟨⟨hx1, (mem_skew.1 this).1⟩, fun h => hx2 h.1⟩
  have c1 := connect_of_le (skew μ lam) _ _ _ _ _ hinf hle hSinf rfl inf_le_left rfl
  have c2 := connect_of_le (skew μ lam) _ _ _ _ _ hinf hle' hSinf hS.symm inf_le_right rfl
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ c1) c2

/-- `k` steps E2 move the skew diagram down by `k` rows. -/
lemma exists_shift_rows (k : ℕ) : ∀ μ lam : YoungDiagram, μ ≤ lam →
    ∃ μ' lam' : YoungDiagram, μ' ≤ lam' ∧
      skew μ' lam' = (skew μ lam).image (fun s => (s.1 + k, s.2)) ∧
      Relation.EqvGen Step (μ, lam) (μ', lam') := by
  induction k with
  | zero => intro μ lam hle; exact ⟨μ, lam, hle, by simp, Relation.EqvGen.refl _⟩
  | succ k ih =>
    intro μ lam hle
    obtain ⟨μ', lam', hle', hS, hE⟩ := ih μ lam hle
    refine ⟨newRow μ' (lam'.rowLen 0) (le_trans (rowLen_mono hle' 0) le_rfl),
      newRow lam' (lam'.rowLen 0) le_rfl, newRow_le hle', ?_, ?_⟩
    · rw [skew_newRow, hS, image_image]
      apply image_congr
      intro s _
      simp [add_assoc]
    · exact Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.rel _ _ (Step.e2 hle' _ le_rfl))

/-- `k` steps E2ᵗ move the skew diagram right by `k` columns. -/
lemma exists_shift_cols (k : ℕ) : ∀ μ lam : YoungDiagram, μ ≤ lam →
    ∃ μ' lam' : YoungDiagram, μ' ≤ lam' ∧
      skew μ' lam' = (skew μ lam).image (fun s => (s.1, s.2 + k)) ∧
      Relation.EqvGen Step (μ, lam) (μ', lam') := by
  induction k with
  | zero => intro μ lam hle; exact ⟨μ, lam, hle, by simp, Relation.EqvGen.refl _⟩
  | succ k ih =>
    intro μ lam hle
    obtain ⟨μ', lam', hle', hS, hE⟩ := ih μ lam hle
    refine ⟨newCol μ' (lam'.colLen 0) (le_trans (colLen_mono hle' 0) le_rfl),
      newCol lam' (lam'.colLen 0) le_rfl, newCol_le hle', ?_, ?_⟩
    · rw [skew_newCol, hS, image_image]
      apply image_congr
      intro s _
      simp [add_assoc]
    · exact Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.rel _ _ (Step.e2t hle' _ le_rfl))

/-- For `μ ≤ λ` and `a, b ∈ ℕ`, there is a pair `μ' ≤ λ'` whose skew diagram is that of
`(μ, λ)` translated by `a` rows down and `b` columns right, and which is connected to `(μ, λ)`
by steps E1, E2, E2ᵗ and their inverses. -/
lemma exists_shift (a b : ℕ) (μ lam : YoungDiagram) (hle : μ ≤ lam) :
    ∃ μ' lam' : YoungDiagram, μ' ≤ lam' ∧
      skew μ' lam' = (skew μ lam).image (fun s => (s.1 + a, s.2 + b)) ∧
      Relation.EqvGen Step (μ, lam) (μ', lam') := by
  obtain ⟨μ₁, l₁, h1, hS1, hE1⟩ := exists_shift_rows a μ lam hle
  obtain ⟨μ₂, l₂, h2, hS2, hE2⟩ := exists_shift_cols b μ₁ l₁ h1
  refine ⟨μ₂, l₂, h2, ?_, Relation.EqvGen.trans _ _ _ hE1 hE2⟩
  rw [hS2, hS1, image_image]
  rfl

/- Proof (source). Lemma C of `positivity_notes.md` §65.6 (with the repair of §65.7: the steps
E2 and E2ᵗ are applied to one pair or the other, as needed, since they move $S$ only down and
to the right). Let $\tilde S = S + v$, $v = (v_1, v_2) \in \mathbb{Z}^2$, and
$a = \max(v_1, 0)$, $a' = \max(-v_1, 0)$, $b = \max(v_2, 0)$, $b' = \max(-v_2, 0)$. Applying
E2 $a$ times and E2ᵗ $b$ times to $(\mu, \lambda)$, and E2 $a'$ times and E2ᵗ $b'$ times to
$(\tilde\mu, \tilde\lambda)$, gives two pairs with the diagrams $S + (a, b)$ and
$\tilde S + (a', b') = S + (a, b)$, equal as sets. For two pairs $(\mu, \lambda)$,
$(\tilde\mu, \tilde\lambda)$ with the same diagram $S$, put $\hat\mu = \mu \cap \tilde\mu$,
$\hat\lambda = \lambda\cap\tilde\lambda = \hat\mu \sqcup S$. Add the boxes of
$\mu \setminus \hat\mu$ to $\hat\mu$ one at a time, each time a box $b$ minimal (smallest
$r + c$) among the boxes not yet added; then $\mu^i \cup \{b\}$ is a partition,
$\lambda^i = \mu^i \sqcup S$, $b \notin \lambda^i$ (as $b \in \mu$ and $b \notin \hat\mu$), so
each step is E1. The same from $(\hat\mu, \hat\lambda)$ to $(\tilde\mu, \tilde\lambda)$. -/
/-- **Lemma C** (`positivity_notes.md` §65.6, with the repair of §65.7): if the skew diagram of
`(μ', λ')` is a translate of that of `(μ, λ)`, then `(μ', λ')` is obtained from `(μ, λ)` by
steps E1, E2, E2ᵗ and their inverses. -/
theorem lemmaC {μ lam μ' lam' : YoungDiagram} (hle : μ ≤ lam) (hle' : μ' ≤ lam')
    (ht : IsTranslate (skew μ lam) (skew μ' lam')) :
    Relation.EqvGen Step (μ, lam) (μ', lam') := by
  obtain ⟨v, hv⟩ := ht
  obtain ⟨μ₁, l₁, h1, hS1, hE1⟩ := exists_shift v.1.toNat v.2.toNat μ lam hle
  obtain ⟨μ₂, l₂, h2, hS2, hE2⟩ := exists_shift (-v.1).toNat (-v.2).toNat μ' lam' hle'
  have e1 : (skew μ₁ l₁).image toZ =
      (skew μ lam).image (fun p => toZ p + ((v.1.toNat : ℤ), (v.2.toNat : ℤ))) := by
    rw [hS1, image_toZ_shift]
  have e2 : (skew μ₂ l₂).image toZ =
      (skew μ lam).image (fun p => toZ p + ((v.1.toNat : ℤ), (v.2.toNat : ℤ))) := by
    rw [hS2, image_toZ_shift]
    rw [show (fun p => toZ p + (((-v.1).toNat : ℤ), ((-v.2).toNat : ℤ))) =
      (fun x => x + (((-v.1).toNat : ℤ), ((-v.2).toNat : ℤ))) ∘ toZ from rfl,
      ← image_image, hv, image_image]
    apply image_congr
    intro p _
    simp only [Function.comp, toZ]
    ext <;> simp <;> omega
  have hS : skew μ₁ l₁ = skew μ₂ l₂ := image_injective toZ_injective (e1.trans e2.symm)
  exact Relation.EqvGen.trans _ _ _ hE1 (Relation.EqvGen.trans _ _ _
    (connect_of_skew_eq h1 h2 hS) (Relation.EqvGen.symm _ _ hE2))

/- Proof (source). The identity (D) of `positivity_notes.md` §65.3, proved in §65.6. By E1,
E2 and E2ᵗ, $E(T^+)/E(T) = F(T)/F(T^+)$ for each step, so each step leaves $E \cdot F$
unchanged (`e1_EF`, `e2_EF`, `e2t_EF`), and by Lemma C two pairs whose diagrams are
translates are connected by steps and their inverses. -/
/-- **(D)** (`positivity_notes.md` §65.3, §65.6): `E(T) F(T)` depends only on the translation
class of the skew diagram `S = λ/μ`, as an identity of multisets of linear forms in `ε₁, ε₂`
after cross-multiplication. -/
theorem ef_translation_invariant {μ lam μ' lam' : YoungDiagram} (hle : μ ≤ lam)
    (hle' : μ' ≤ lam') (ht : IsTranslate (skew μ lam) (skew μ' lam')) :
    E μ lam * F μ lam ≈ E μ' lam' * F μ' lam' :=
  eqvGen_EF (p := (μ, lam)) (q := (μ', lam')) (lemmaC hle hle' ht)

/-! ### Connected skew diagrams and the windowed pair -/

/-- Two boxes are adjacent when they have a common side. -/
def Adj (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- A finite set of boxes is connected when it is nonempty and every nonempty proper subset
`A` has a box adjacent to a box of `S ∖ A`. -/
def IsConnected (S : Finset (ℕ × ℕ)) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ a ∈ A, ∃ b ∈ S, b ∉ A ∧ Adj a b

/-- A finite set of naturals is an interval when it contains every number between two of its
elements. -/
def IsInterval (A : Finset ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z, x ≤ z → z ≤ y → z ∈ A

/-- The rows that meet a connected set of boxes form an interval. -/
lemma IsConnected.rows {S : Finset (ℕ × ℕ)} (h : IsConnected S) : IsInterval (rowsOf S) := by
  intro x hx y hy z hxz hzy
  by_contra hz
  obtain ⟨jx, hjx⟩ := mem_rowsOf.1 hx
  obtain ⟨jy, hjy⟩ := mem_rowsOf.1 hy
  have hxz' : x < z := lt_of_le_of_ne hxz (by rintro rfl; exact hz hx)
  have hzy' : z < y := lt_of_le_of_ne hzy (by rintro rfl; exact hz hy)
  obtain ⟨a, ha, b, hb, hbA, hab⟩ := h.2 (S.filter (fun s => s.1 < z)) (filter_subset _ _)
    ⟨(x, jx), mem_filter.2 ⟨hjx, hxz'⟩⟩
    (fun he => by
      have : (y, jy) ∈ S.filter (fun s => s.1 < z) := by rw [he]; exact hjy
      simp at this; omega)
  have ha' := (mem_filter.1 ha).2
  have hb' : ¬ b.1 < z := fun hlt => hbA (mem_filter.2 ⟨hb, hlt⟩)
  have hbz : b.1 ≠ z := fun he => hz (mem_rowsOf.2 ⟨b.2, by rw [← he]; exact hb⟩)
  rcases hab with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega

/-- The columns that meet a connected set of boxes form an interval. -/
lemma IsConnected.cols {S : Finset (ℕ × ℕ)} (h : IsConnected S) : IsInterval (colsOf S) := by
  intro x hx y hy z hxz hzy
  by_contra hz
  obtain ⟨ix, hix⟩ := mem_colsOf.1 hx
  obtain ⟨iy, hiy⟩ := mem_colsOf.1 hy
  have hxz' : x < z := lt_of_le_of_ne hxz (by rintro rfl; exact hz hx)
  have hzy' : z < y := lt_of_le_of_ne hzy (by rintro rfl; exact hz hy)
  obtain ⟨a, ha, b, hb, hbA, hab⟩ := h.2 (S.filter (fun s => s.2 < z)) (filter_subset _ _)
    ⟨(ix, x), mem_filter.2 ⟨hix, hxz'⟩⟩
    (fun he => by
      have : (iy, y) ∈ S.filter (fun s => s.2 < z) := by rw [he]; exact hiy
      simp at this; omega)
  have ha' := (mem_filter.1 ha).2
  have hb' : ¬ b.2 < z := fun hlt => hbA (mem_filter.2 ⟨hb, hlt⟩)
  have hbz : b.2 ≠ z := fun he => hz (mem_colsOf.2 ⟨b.1, by rw [← he]; exact hb⟩)
  rcases hab with ⟨_, h1 | h1⟩ | ⟨h2, _⟩ <;> omega

/-- The `k`-th element (counted from `0`, in increasing order) of a finite set `A` of
naturals, and `0` for `k ≥ |A|`. -/
def nthOf (A : Finset ℕ) (k : ℕ) : ℕ :=
  if h : k < A.card then A.orderEmbOfFin rfl ⟨k, h⟩ else 0

lemma nthOf_mem {A : Finset ℕ} {k : ℕ} (hk : k < A.card) : nthOf A k ∈ A := by
  rw [nthOf, dif_pos hk]; exact orderEmbOfFin_mem _ _ _

lemma nthOf_mono {A : Finset ℕ} {k k' : ℕ} (h : k ≤ k') (hk' : k' < A.card) :
    nthOf A k ≤ nthOf A k' := by
  rw [nthOf, nthOf, dif_pos (lt_of_le_of_lt h hk'), dif_pos hk']
  exact (A.orderEmbOfFin rfl).le_iff_le.2 (Fin.mk_le_mk.2 h)

lemma exists_nthOf_eq {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : ∃ k < A.card, nthOf A k = x := by
  have : x ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
  obtain ⟨⟨k, hk⟩, hkx⟩ := this
  exact ⟨k, hk, by rw [nthOf, dif_pos hk, hkx]⟩

lemma nthOf_Icc {a b k : ℕ} (hk : k < (Icc a b).card) : nthOf (Icc a b) k = a + k := by
  have hcard : (Icc a b).card = b + 1 - a := Nat.card_Icc a b
  have hu := orderEmbOfFin_unique (s := Icc a b) rfl (f := fun i => a + (i : ℕ))
    (fun i => by
      have h2 := i.2
      show a + (i : ℕ) ∈ Icc a b
      rw [mem_Icc]; omega)
    (fun i j hij => by simp only; exact Nat.add_lt_add_left hij a)
  rw [nthOf, dif_pos hk, ← hu]

lemma IsInterval.eq_Icc {A : Finset ℕ} (h : IsInterval A) (hne : A.Nonempty) :
    A = Icc (A.min' hne) (A.max' hne) := by
  ext z
  rw [mem_Icc]
  constructor
  · intro hz; exact ⟨min'_le A z hz, le_max' A z hz⟩
  · rintro ⟨h1, h2⟩; exact h _ (min'_mem A hne) _ (max'_mem A hne) z h1 h2

/-- The diagram obtained from `ρ` by keeping only the rows in `A` and the columns in `B`, and
numbering them again in increasing order. -/
def restrict (ρ : YoungDiagram) (A B : Finset ℕ) : YoungDiagram where
  cells := ((range A.card) ×ˢ (range B.card)).filter (fun p => (nthOf A p.1, nthOf B p.2) ∈ ρ)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hm
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_product, mem_range] at hm ⊢
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hle
    obtain ⟨⟨hiA, hjB⟩, hρ⟩ := hm
    exact ⟨⟨by omega, by omega⟩,
      ρ.up_left_mem (nthOf_mono hi hiA) (nthOf_mono hj hjB) hρ⟩

lemma mem_restrict {ρ : YoungDiagram} {A B : Finset ℕ} {i j : ℕ} :
    (i, j) ∈ restrict ρ A B ↔ i < A.card ∧ j < B.card ∧ (nthOf A i, nthOf B j) ∈ ρ := by
  show (i, j) ∈ ((range A.card) ×ˢ (range B.card)).filter _ ↔ _
  simp [and_assoc]

lemma restrict_mono {μ lam : YoungDiagram} (hle : μ ≤ lam) (A B : Finset ℕ) :
    restrict μ A B ≤ restrict lam A B := by
  rintro ⟨i, j⟩ hx
  have hx' : (i, j) ∈ restrict μ A B := hx
  show (i, j) ∈ restrict lam A B
  rw [mem_restrict] at hx' ⊢
  exact ⟨hx'.1, hx'.2.1, hle hx'.2.2⟩

/-- The windowed pair `T_R = (μ_R, λ_R)`: the rows and the columns that do not meet `S`
removed from `μ` and from `λ`. -/
def windowPair (μ lam : YoungDiagram) : YoungDiagram × YoungDiagram :=
  (restrict μ (rowsOf (skew μ lam)) (colsOf (skew μ lam)),
    restrict lam (rowsOf (skew μ lam)) (colsOf (skew μ lam)))

lemma windowPair_le {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    (windowPair μ lam).1 ≤ (windowPair μ lam).2 :=
  restrict_mono hle _ _

lemma mem_skew_windowPair {μ lam : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ skew (windowPair μ lam).1 (windowPair μ lam).2 ↔
      i < (rowsOf (skew μ lam)).card ∧ j < (colsOf (skew μ lam)).card ∧
        (nthOf (rowsOf (skew μ lam)) i, nthOf (colsOf (skew μ lam)) j) ∈ skew μ lam := by
  simp only [windowPair, mem_skew, mem_restrict]
  tauto

/- Proof (source). §65.6: "every row and column of $T_R$ meets $S$". A row $i$ of $\mu_R$ is
the row $r$ of $\mu$ in position $i$ among the rows meeting $S$; a box $(r, c)$ of $S$ in
that row has its column $c$ among the columns meeting $S$, in some position $k$, and then
$(i, k)$ is a box of the diagram of $T_R$. The same for the columns. So no box of $\mu_R$ has
a factor in $F(T_R)$. -/
/-- `F(T_R) = 1`: every row and every column of the windowed pair meets its skew diagram. -/
theorem windowF_eq_one {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    F (windowPair μ lam).1 (windowPair μ lam).2 ≈ 1 := by
  rw [Ratio.equiv_iff_toDiv, toDiv_F (windowPair_le hle), Ratio.toDiv_one]
  apply sum_eq_zero
  rintro ⟨i, j⟩ hx
  have hx' : (i, j) ∈ (windowPair μ lam).1 := hx
  simp only [windowPair, mem_restrict] at hx'
  obtain ⟨hi, hj, -⟩ := hx'
  have hr : i ∈ rowsOf (skew (windowPair μ lam).1 (windowPair μ lam).2) := by
    obtain ⟨c, hc⟩ := mem_rowsOf.1 (nthOf_mem hi)
    have hcB : c ∈ colsOf (skew μ lam) := mem_colsOf.2 ⟨_, hc⟩
    obtain ⟨k, hk, hkc⟩ := exists_nthOf_eq hcB
    exact mem_rowsOf.2 ⟨k, mem_skew_windowPair.2 ⟨hi, hk, by rw [hkc]; exact hc⟩⟩
  have hc : j ∈ colsOf (skew (windowPair μ lam).1 (windowPair μ lam).2) := by
    obtain ⟨r, hr'⟩ := mem_colsOf.1 (nthOf_mem hj)
    have hrA : r ∈ rowsOf (skew μ lam) := mem_rowsOf.2 ⟨_, hr'⟩
    obtain ⟨k, hk, hkr⟩ := exists_nthOf_eq hrA
    exact mem_colsOf.2 ⟨k, mem_skew_windowPair.2 ⟨hk, hj, by rw [hkr]; exact hr'⟩⟩
  simp [Fd, hr, hc]

/-- When the rows and the columns that meet `S` form intervals, the skew diagram of the
windowed pair is a translate of `S`. -/
lemma isTranslate_windowPair {μ lam : YoungDiagram} (hne : (skew μ lam).Nonempty)
    (hrows : IsInterval (rowsOf (skew μ lam))) (hcols : IsInterval (colsOf (skew μ lam))) :
    IsTranslate (skew μ lam) (skew (windowPair μ lam).1 (windowPair μ lam).2) := by
  set S := skew μ lam with hSdef
  have hA : (rowsOf S).Nonempty := hne.image _
  have hB : (colsOf S).Nonempty := hne.image _
  set r0 := (rowsOf S).min' hA
  set r1 := (rowsOf S).max' hA
  set c0 := (colsOf S).min' hB
  set c1 := (colsOf S).max' hB
  have eA : rowsOf S = Icc r0 r1 := hrows.eq_Icc hA
  have eB : colsOf S = Icc c0 c1 := hcols.eq_Icc hB
  refine ⟨(-(r0 : ℤ), -(c0 : ℤ)), ?_⟩
  ext ⟨x, y⟩
  simp only [mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, he⟩
    rw [mem_skew_windowPair, eA, eB] at hij
    obtain ⟨hi, hj, hs⟩ := hij
    rw [nthOf_Icc hi, nthOf_Icc hj] at hs
    refine ⟨(r0 + i, c0 + j), hs, ?_⟩
    rw [← he]
    simp only [toZ, Prod.mk_add_mk, Prod.mk.injEq]
    push_cast; constructor <;> ring
  · rintro ⟨⟨a, b⟩, hab, he⟩
    have ha : a ∈ Icc r0 r1 := by rw [← eA]; exact mem_rowsOf.2 ⟨b, hab⟩
    have hb : b ∈ Icc c0 c1 := by rw [← eB]; exact mem_colsOf.2 ⟨a, hab⟩
    rw [mem_Icc] at ha hb
    have hi : a - r0 < (Icc r0 r1).card := by rw [Nat.card_Icc]; omega
    have hj : b - c0 < (Icc c0 c1).card := by rw [Nat.card_Icc]; omega
    refine ⟨(a - r0, b - c0), ?_, ?_⟩
    · rw [mem_skew_windowPair, eA, eB, nthOf_Icc hi, nthOf_Icc hj]
      refine ⟨hi, hj, ?_⟩
      rw [show r0 + (a - r0) = a by omega, show c0 + (b - c0) = b by omega]
      exact hab
    · rw [← he]
      simp only [toZ, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> omega

/-- When the rows and the columns that meet `S` form intervals: `E(T_R)/E(T) = F(T)`. -/
theorem windowE_of_intervals {μ lam : YoungDiagram} (hle : μ ≤ lam) (hne : (skew μ lam).Nonempty)
    (hrows : IsInterval (rowsOf (skew μ lam))) (hcols : IsInterval (colsOf (skew μ lam))) :
    E (windowPair μ lam).1 (windowPair μ lam).2 ≈ E μ lam * F μ lam := by
  have hD := ef_translation_invariant hle (windowPair_le hle)
    (isTranslate_windowPair hne hrows hcols)
  have hF := windowF_eq_one hle
  rw [Ratio.equiv_iff_toDiv] at hD hF ⊢
  rw [Ratio.toDiv_mul, Ratio.toDiv_mul, hF, Ratio.toDiv_one, add_zero] at hD
  rw [Ratio.toDiv_mul, hD]

/- Proof (source). §65.6, "So (D) holds", with the repair of §65.7. For connected $S$ the
rows that meet $S$ form an interval, and so do the columns (a missing row between two rows
of $S$ would split $S$ into the boxes above it and the boxes below it, with no adjacent pair
between the two parts). So the diagram of $T_R$ is a translate of $S$, and by (D)
$E(T_R)F(T_R) = E(T)F(T)$. Every row and column of $T_R$ meets its diagram, so
$F(T_R) = 1$, and $E(T_R)/E(T) = F(T)$. -/
/-- **The connected case** (`positivity_notes.md` §65.6): for a connected skew diagram `S`,
`E(T_R)/E(T) = F(T)`, where `T_R` is the windowed pair. -/
theorem windowE_connected {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hS : IsConnected (skew μ lam)) :
    E (windowPair μ lam).1 (windowPair μ lam).2 ≈ E μ lam * F μ lam :=
  windowE_of_intervals hle hS.1 hS.rows hS.cols

end UnionCorr.Windowing
