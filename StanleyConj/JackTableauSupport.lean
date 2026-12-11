import StanleyConj.AugmentedMonomial
import StanleyConj.JackPieri
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Dominance and the support of the Jack tableau sum

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), §5, pp. 12–13, defines the
admissible fillings and critical-cell weights of Theorem 5.1. For partition shapes we deduce
the dominance bound from column injectivity. Counting fillings with squarefree content also
gives the initial value for the Pieri argument.
-/

noncomputable section
open scoped Classical
open Finset YoungDiagram
namespace SymFun.KnopSahi

/-- A labeling of the cells of `λ` by the indices of the positive parts of `μ`. The
multiplicity of each label is specified separately by `HasContent`. -/
abbrev Filling (lam μ : YoungDiagram) := lam.cells → Fin μ.rowLens.length

/-- Labels differ down each column and from labels strictly above in the preceding column, as
in Knop–Sahi §5(a,b), p. 12. -/
def Admissible {lam μ : YoungDiagram} (T : Filling lam μ) : Prop :=
  ∀ s t, (s.val.1 < t.val.1 ∧ s.val.2 = t.val.2 ∨
    t.val.1 < s.val.1 ∧ s.val.2 = t.val.2 + 1) → T s ≠ T t

/-- Label `i` occurs as many times as the length of row `i` of `μ`. -/
def HasContent {lam μ : YoungDiagram} (T : Filling lam μ) : Prop :=
  ∀ i, (Finset.univ.filter (fun s => T s = i)).card = μ.rowLens.get i

/-- Admissible tableaux of shape `λ` and content `μ`. -/
abbrev Tableau (lam μ : YoungDiagram) := {T : Filling lam μ // Admissible T ∧ HasContent T}

/-- A cell outside the first column is critical when its label agrees with its left neighbor's
label (Knop–Sahi §5, p. 12). First-column cells are never critical. -/
def Critical {lam μ : YoungDiagram} (T : Filling lam μ) (s : lam.cells) : Prop :=
  ∃ t : lam.cells, t.val.1 = s.val.1 ∧ t.val.2 + 1 = s.val.2 ∧ T t = T s

/-- The polynomial `d_T` of Knop–Sahi Theorem 5.1. Each critical box contributes
`(a(s)+1)α + l(s)+1`, so the product has natural coefficients. -/
def weight {lam μ : YoungDiagram} (T : Filling lam μ) : Polynomial ℕ :=
  ∏ s ∈ Finset.univ.filter (Critical T),
    (Polynomial.C (lam.arm s.val + 1) * Polynomial.X + Polynomial.C (lam.leg s.val + 1))

/-- The content counts the boxes carrying any of the first `k` labels. -/
private theorem card_first_labels {lam μ : YoungDiagram} (T : Tableau lam μ) (k : ℕ) :
    (univ.filter fun s : lam.cells => (T.val s).val < k).card =
      ∑ i ∈ range k, μ.rowLen i := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun s : lam.cells => (T.val s).val) (t := range k)
    (fun s hs => mem_range.mpr (mem_filter.mp hs).2)]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i < μ.rowLens.length
  · let j : Fin μ.rowLens.length := ⟨i, h⟩
    have he : (univ.filter fun s : lam.cells => (T.val s).val < k).filter (fun s => (T.val s).val = i) =
        univ.filter (fun s => T.val s = j) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
      exact ⟨And.right, fun he => ⟨he.symm ▸ mem_range.mp hi, he⟩⟩
    rw [he, T.prop.2]
    simp [j, List.get_eq_getElem]
  · rw [rowLen_eq_zero_of_length_le (by simpa [YoungDiagram.length] using Nat.le_of_not_gt h)]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact h ((mem_filter.mp hs).2 ▸ (T.val s).isLt)

/-- An admissible tableau has `|μ| = |λ|` because the multiplicities count every cell exactly
once. The count uses only `HasContent`. -/
theorem Tableau.size_eq {lam μ : YoungDiagram} (T : Tableau lam μ) : μ.size = lam.size := by
  have he := card_first_labels T μ.rowLens.length
  have hlen : μ.rowLens.length = μ.length := YoungDiagram.length_rowLens
  rw [Finset.filter_true_of_mem (fun s _ => (T.val s).isLt), hlen, ← size_eq_sum_rowLen] at he
  simpa [YoungDiagram.size] using he.symm

/-- Column injectivity forces the content of an admissible tableau to lie below
its shape in dominance. In each column the first `k` labels occupy at most
`min k (λ.colLen j)` cells. -/
theorem Tableau.content_domLE {lam μ : YoungDiagram} (T : Tableau lam μ) : μ.DomLE lam := by
  classical
  refine ⟨T.size_eq, fun k => ?_⟩
  let A := univ.filter fun s : lam.cells => (T.val s).val < k
  let B := univ.filter fun s : lam.cells => s.val.1 < k
  have hcount : B.card = ∑ i ∈ range k, lam.rowLen i := by
    rw [card_eq_sum_card_fiberwise (f := fun s : lam.cells => s.val.1) (t := range k)
      (fun s hs => mem_range.mpr (mem_filter.mp hs).2)]
    apply sum_congr rfl
    intro i hi
    rw [lam.rowLen_eq_card]
    apply Finset.card_bij (fun s _ => s.val)
    · intro s hs
      exact mem_filter.mpr ⟨s.prop, (mem_filter.mp hs).2⟩
    · exact fun _ _ _ _ => Subtype.ext
    · rintro s hs
      obtain ⟨hs, hrow⟩ := mem_filter.mp hs
      exact ⟨⟨s, hs⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, show s.1 < k by rw [hrow]; exact mem_range.mp hi⟩, hrow⟩, rfl⟩
  rw [← card_first_labels T k, ← hcount]
  change A.card ≤ B.card
  let col := fun s : lam.cells => s.val.2
  have hcol (s : lam.cells) : col s < lam.rowLen 0 :=
    mem_iff_lt_rowLen.mp (lam.up_left_mem (Nat.zero_le _) le_rfl s.prop)
  rw [card_eq_sum_card_fiberwise (f := col) (t := range (lam.rowLen 0)) (s := A)
    (fun s _ => mem_range.mpr (hcol s)), card_eq_sum_card_fiberwise (f := col)
    (t := range (lam.rowLen 0)) (s := B) (fun s _ => mem_range.mpr (hcol s))]
  apply sum_le_sum
  intro j _
  by_cases hj : lam.colLen j ≤ k
  · apply card_le_card
    intro s hs
    obtain ⟨_, hs⟩ := mem_filter.mp hs
    have hr : s.val.1 < lam.colLen j := hs ▸ mem_iff_lt_colLen.mp s.prop
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hr.trans_le hj⟩, hs⟩
  · let f (s : lam.cells) : ↥lam.cells :=
      if h : (T.val s).val < lam.colLen j then ⟨((T.val s).val, j), mem_iff_lt_colLen.mpr h⟩ else s
    have hf (s : lam.cells) (hs : s ∈ A) : (f s).val = ((T.val s).val, j) := by
      simp only [f, dif_pos ((mem_filter.mp hs).2.trans (Nat.lt_of_not_ge hj))]
    apply card_le_card_of_injOn f
    · intro s hs
      obtain ⟨hs, _⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [hf s hs]; exact (mem_filter.mp hs).2⟩,
        by change (f s).val.2 = j; rw [hf s hs]⟩
    · intro s hs t ht he
      obtain ⟨hs, hsj⟩ := mem_filter.mp hs
      obtain ⟨ht, htj⟩ := mem_filter.mp ht
      have hi := congrArg (fun x : lam.cells => x.val.1) he
      change (f s).val.1 = (f t).val.1 at hi
      rw [hf s hs, hf t ht] at hi
      have hst : T.val s = T.val t := Fin.ext hi
      have hcolst : s.val.2 = t.val.2 := hsj.trans htj.symm
      apply Subtype.ext
      apply Prod.ext _ hcolst
      rcases lt_trichotomy s.val.1 t.val.1 with h | h | h
      · exact False.elim (T.prop.1 s t (Or.inl ⟨h, hcolst⟩) hst)
      · exact h
      · exact False.elim (T.prop.1 t s (Or.inl ⟨h, hcolst.symm⟩) hst.symm)

/-- For `IsJackP jackAlpha P` and partitions of equal size with `μ` outside the dominance
lower set of `λ`, both sides of the tableau coefficient identity vanish. This follows from
triangularity for `P` and column injectivity for tableaux. -/
theorem tableau_coeff_of_not_domLE {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) {lam μ : YoungDiagram} (hs : μ.size = lam.size)
    (hn : ¬ μ.DomLE lam) :
    monCoeff lam.size μ (jackJ jackAlpha P lam) =
      Polynomial.aeval jackAlpha (∑ T : Tableau lam μ, weight T.val) := by
  have : IsEmpty (Tableau lam μ) := ⟨fun T => hn T.content_domLE⟩
  have hz : monCoeff lam.size μ (P lam) = 0 := by
    by_contra h
    exact hn (hP.triangular lam μ (hs ▸ μ.length_le_size) h)
  simp [jackJ, monCoeff_smul, hz]

/-- The lower hook product of `(1^n)` is `n!`, since the hook lengths are `n, n-1, …, 1`. -/
private theorem jackC_column (n : ℕ) : jackC jackAlpha (rect 1 n) = n.factorial := by
  classical
  have hprod : jackC jackAlpha (rect 1 n) = ∏ i ∈ range n, ((n-1-i+1 : ℕ) : RatFunc ℚ) := by
    unfold jackC
    apply prod_bij (fun s _ => s.1)
    · intro s hs
      exact mem_range.mpr ((mem_rect_one_iff n s).mp hs).1
    · intro s hs t ht he
      exact Prod.ext he (((mem_rect_one_iff n s).mp hs).2.trans ((mem_rect_one_iff n t).mp ht).2.symm)
    · intro i hi
      exact ⟨(i, 0), (mem_rect_one_iff n _).mpr ⟨mem_range.mp hi, rfl⟩, rfl⟩
    · rintro ⟨i, j⟩ hs
      obtain ⟨hi, rfl⟩ := (mem_rect_one_iff n _).mp hs
      simp [jackLower, YoungDiagram.leg, YoungDiagram.arm, colLen_zero_rect_one,
        YoungDiagram.rowLen_rect, hi, show n - i - 1 = n - 1 - i by omega]
  rw [hprod, prod_range_reflect (fun i => ((i+1 : ℕ) : RatFunc ℚ)) n]
  exact_mod_cast prod_range_add_one_eq_factorial n

/-- For squarefree content every label occurs once. Its fillings are bijections
from cells to labels, hence are admissible and have weight one in any shape. -/
private def squarefreeEquiv (lam : YoungDiagram) (n : ℕ) :
    Tableau lam (rect 1 n) ≃ (↥lam.cells ≃ Fin (rect 1 n).rowLens.length) := by
  classical
  have hlen : (rect 1 n).rowLens.length = n :=
    YoungDiagram.length_rowLens.trans (colLen_zero_rect_one n)
  have hone (i : Fin (rect 1 n).rowLens.length) : (rect 1 n).rowLens.get i = 1 := by
    simp only [List.get_eq_getElem, get_rowLens, YoungDiagram.rowLen_rect, if_pos (lt_of_lt_of_eq i.isLt hlen)]
  have hb (T : Tableau lam (rect 1 n)) : Function.Bijective T.val := by
    have hsingle (i) : ∃ s, (univ.filter fun s => T.val s = i) = {s} :=
      card_eq_one.mp ((T.prop.2 i).trans (hone i))
    constructor
    · intro s t h
      obtain ⟨u, hu⟩ := hsingle (T.val t)
      have member (v : lam.cells) (hv : T.val v = T.val t) : v = u :=
        mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ v, hv⟩)
      exact (member s h).trans (member t rfl).symm
    · intro i
      obtain ⟨s, hs⟩ := hsingle i
      have hm : s ∈ univ.filter (fun t => T.val t = i) := by rw [hs]; simp
      exact ⟨s, (mem_filter.mp hm).2⟩
  refine ⟨fun T => Equiv.ofBijective T.val (hb T), fun e => ⟨e, ?_, ?_⟩, fun _ => rfl, fun _ => Equiv.ext fun _ => rfl⟩
  · intro s t hatt he
    obtain rfl := e.injective he
    rcases hatt with h | h <;> omega
  · intro i
    rw [hone]
    apply card_eq_one.mpr
    exact ⟨e.symm i, by ext s; simp [Equiv.eq_symm_apply]⟩

/-- The tableau weight sum at content `(1^n)` is `n!` for every shape of size `n`.
There are no critical cells because all entries differ. -/
theorem sum_weight_squarefree (lam : YoungDiagram) :
    ∑ T : Tableau lam (rect 1 lam.size), weight T.val = (lam.size.factorial : Polynomial ℕ) := by
  classical
  let μ := rect 1 lam.size
  have h (T : Tableau lam μ) : weight T.val = 1 := by
    have hinj : Function.Injective T.val := ((squarefreeEquiv lam lam.size) T).injective
    have hh (s : lam.cells) : ¬ Critical T.val s := by
      rintro ⟨t, _, hc, he⟩
      obtain rfl := hinj he
      omega
    simp [weight, hh]
  have hlen : μ.rowLens.length = lam.size := YoungDiagram.length_rowLens.trans (colLen_zero_rect_one _)
  have hc : Fintype.card ↥lam.cells = Fintype.card (Fin μ.rowLens.length) := by
    simp [hlen, YoungDiagram.size]
  have hn := Fintype.card_congr (squarefreeEquiv lam lam.size)
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hc)] at hn
  change (∑ T : Tableau lam μ, weight T.val) = _
  calc
    _ = ∑ _ : Tableau lam μ, (1 : Polynomial ℕ) := sum_congr rfl (fun T _ => h T)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hn.trans (by rw [Fintype.card_coe]; rfl)

/-- For a Jack family and `|μ| = n`, the tableau coefficient formula holds for shape `(1^n)`.
Only `μ = (1^n)` contributes, with coefficient `n!`. The case `n = 0` supplies the initial
value in the vertical Pieri criterion. -/
theorem tableau_coeff_column {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (n : ℕ) (μ : YoungDiagram) (hs : μ.size = (rect 1 n).size) :
    monCoeff (rect 1 n).size μ (jackJ jackAlpha P (rect 1 n)) =
      Polynomial.aeval jackAlpha (∑ T : Tableau (rect 1 n) μ, weight T.val) := by
  by_cases h : μ.DomLE (rect 1 n)
  · have hsize : (rect 1 n).size = n := by simp [PairForm.size_rect]
    have hrow := h.2 1
    simp only [sum_range_one, YoungDiagram.rowLen_rect] at hrow
    have he := eq_rect_one_of_rowLen_zero_le_one (μ := μ) (by split_ifs at hrow <;> omega)
    have hlen : μ.length = n := by
      have hsz := congrArg YoungDiagram.size he
      simpa [PairForm.size_rect, hs, hsize] using hsz.symm
    have heq : μ = rect 1 n := he.trans (by rw [hlen])
    subst μ
    have hw := sum_weight_squarefree (rect 1 n)
    rw [hsize] at hw
    rw [hw, jackJ, monCoeff_smul, hP.monic, mul_one, jackC_column, map_natCast]
  · exact tableau_coeff_of_not_domLE hP hs h

end SymFun.KnopSahi
