import StanleyConj.S6Gr36Presentation

/-!
# The initial module for the Plücker ideal

The base order compares total degrees, then lexicographically compares the
sorted lists of variable indices. At equal degree, fewer occurrences at the
first index with unequal counts give the larger monomial. We implement this
by counting entries *other* than each index, in the order 012, 013, …, 345.
-/

noncomputable section

open MvPolynomial Gr36.Schreyer

namespace Gr36

/-- The degree and the lexicographic vector of complementary counts. -/
abbrev Γ := ℕ ×ₗ Lex (Fin 20 →₀ ℕ)

/-- The entry at i counts the variables other than i. -/
def otherCounts (d : Exp) : Fin 20 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d.degree - d (col i)

/-- Evaluation of complementary counts. -/
theorem otherCounts_apply (d : Exp) (i : Fin 20) :
    otherCounts d i = d.degree - d (col i) := by
  simp [otherCounts]

/-- Complementary counts add under multiplication of monomials. -/
theorem otherCounts_add (d e : Exp) : otherCounts (d + e) = otherCounts d + otherCounts e := by
  ext i
  simp only [Finsupp.add_apply, otherCounts_apply, map_add]
  have hd := Finsupp.le_degree (col i) d
  have he := Finsupp.le_degree (col i) e
  omega

/-- The graded order used to compare products of Plücker variables. -/
def score (d : Exp) : Γ := toLex (d.degree, toLex (otherCounts d))

/-- The degree and complementary counts recover the exponent vector. -/
theorem score_injective : Function.Injective score := by
  intro d e h
  simp only [score, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  ext j
  obtain ⟨i, rfl⟩ := col_surjective j
  have hm := DFunLike.congr_fun h.2 i
  rw [otherCounts_apply, otherCounts_apply, h.1] at hm
  have hd := Finsupp.le_degree (col i) d
  have he := Finsupp.le_degree (col i) e
  omega

/-- Multiplication by a fixed monomial preserves the order. -/
theorem score_add {d e : Exp} (h : score d ≤ score e) (a : Exp) :
    score (a + d) ≤ score (a + e) := by
  simp only [score, Prod.Lex.toLex_le_toLex, map_add, otherCounts_add,
    toLex_add, add_lt_add_iff_left, add_right_inj] at h ⊢
  exact h.imp_right fun h' => ⟨h'.1, add_le_add_right h'.2 _⟩

/-- The term order for a rank-one free target. -/
def o : TermOrder Col Unit Γ where
  key t := score t.2
  inj _ _ h := Prod.ext (Subsingleton.elim _ _) (score_injective h)
  mono e _ _ h := score_add h e

/-- The 35 columns in rank-one coordinates. -/
def g (i : Fin 35) (_ : Unit) : R := quad i

/-- The proposed leading terms of the 35 columns. -/
def l (i : Fin 35) : Term Col Unit := ((), pairExp (lhs i))

set_option maxRecDepth 8000 in
/-- The first label on the right is strictly smaller than either label
on the left. The pairs in the right-hand list are in sorted order. -/
theorem rhs_index : ∀ k, ∀ a ∈ rhs k, a.2.1 < (lhs k).1 ∧ a.2.1 ≤ a.2.2 := by decide

/-- A standard replacement is smaller in the base term order. -/
theorem score_rhs (k : Fin 35) (a : Bool × Pair) (ha : a ∈ rhs k) :
    score (pairExp a.2) < score (pairExp (lhs k)) := by
  obtain ⟨h1, h2⟩ := rhs_index k a ha
  have h3 := h1.trans (lhs_bad k).1
  have hd (p : Pair) : (pairExp p).degree = 2 := by simp [pairExp]
  have hz (p : Pair) (i : Fin 20) (hi : i < p.1) (hj : i < p.2) :
      otherCounts (pairExp p) i = 2 := by
    rw [otherCounts_apply, hd]
    simp [pairExp, Finsupp.single_eq_of_ne (col_injective.ne hi.ne),
      Finsupp.single_eq_of_ne (col_injective.ne hj.ne)]
  rw [score, score, Prod.Lex.toLex_lt_toLex]
  refine Or.inr ⟨(hd _).trans (hd _).symm, ?_⟩
  refine ⟨a.2.1, ?_, ?_⟩
  · intro j hj
    change otherCounts (pairExp a.2) j = otherCounts (pairExp (lhs k)) j
    rw [hz _ _ hj (hj.trans_le h2), hz _ _ (hj.trans h1) (hj.trans h3)]
  · change otherCounts (pairExp a.2) a.2.1 < otherCounts (pairExp (lhs k)) a.2.1
    rw [hz _ _ h1 h3, otherCounts_apply, hd]
    have hp := Finsupp.mem_support_iff.mp ((mem_pairExp a.2 _).mpr (Or.inl rfl))
    omega

/-- A nonzero coefficient in an expansion is contributed by at least one
product in its list. -/
private theorem expansion_term (v : List (Bool × Pair)) {d : Exp}
    (h : coeff d (expansion v) ≠ 0) : ∃ a ∈ v, pairExp a.2 = d := by
  induction v with
  | nil => simp [expansion] at h
  | cons a t ih =>
    rcases a with ⟨s, p⟩
    by_cases hp : pairExp p = d
    · exact ⟨_, List.mem_cons_self .., hp⟩
    have hz : coeff d (product p) = 0 := by simp [product_eq, coeff_monomial, hp]
    have ht : coeff d (expansion t) ≠ 0 := by cases s <;> simpa [expansion, hz] using h
    obtain ⟨b, hb, he⟩ := ih ht
    exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

/-- Each column has its specified leading term in the base order. -/
theorem quad_leads (i : Fin 35) : Leads o (g i) (l i) := by
  constructor
  · change coeff (pairExp (lhs i)) (quad i) ≠ 0
    have h := coeff_quad i i 1
    simp at h
    rw [h]
    exact one_ne_zero
  · rintro ⟨_, d⟩ h
    change score d ≤ score (pairExp (lhs i))
    by_cases hd : pairExp (lhs i) = d
    · exact hd ▸ le_rfl
    change coeff d (quad i) ≠ 0 at h
    rw [quad, coeff_sub, product_eq, coeff_monomial, ite_eq_right hd,
      zero_sub, neg_ne_zero] at h
    obtain ⟨a, ha, rfl⟩ := expansion_term _ h
    exact (score_rhs i a ha).le

/-- The range of the starting matrix is the Plücker ideal in the unique
coordinate. -/
theorem mem_range_g (x : Unit → R) :
    x ∈ LinearMap.range (matrix g) ↔ x () ∈ coneIdeal := by
  rw [← range_first]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [first_apply, matrix_apply]; rfl⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    funext j
    cases j
    rw [← hv, first_apply, matrix_apply]
    rfl

/-- The largest nonstandard monomial of a polynomial, if any. -/
private def MaxBad (x : Unit → R) (b : Exp) : Prop :=
  coeff b (x ()) ≠ 0 ∧ ¬ Standard b ∧
    ∀ d, coeff d (x ()) ≠ 0 → ¬ Standard d → score d ≤ score b

/-- A nonzero polynomial in the Plücker ideal has a nonstandard monomial
by independence. Choose the largest such monomial. -/
private theorem maxBad_exists {x : Unit → R} (hx : x ∈ LinearMap.range (matrix g))
    (hne : x () ≠ 0) : ∃ b, MaxBad x b := by
  classical
  let s := (x ()).support.filter (fun d => ¬ Standard d)
  have hn : s.Nonempty := by
    by_contra h
    apply hne
    apply standard_independent _ ((mem_range_g x).mp hx)
    intro d hd
    exact by_contra (fun hns => h ⟨d, Finset.mem_filter.mpr ⟨hd, hns⟩⟩)
  obtain ⟨b, hb, hm⟩ := s.exists_max_image score hn
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hb
  exact ⟨b, mem_support_iff.mp h₁, h₂, fun d hd hns =>
    hm d (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hd, hns⟩)⟩

/-- A leading exponent in the Plücker ideal cannot be standard. Under
that assumption, cancelling the largest bad monomial leaves the putative
standard coefficient unchanged and strictly decreases the largest bad key. -/
theorem not_standard_of_leads {x : Unit → R} (hx : x ∈ LinearMap.range (matrix g))
    {t : Term Col Unit} (ht : Leads o x t) : ¬ Standard t.2 := by
  intro hs
  rcases t with ⟨⟨⟩, d⟩
  have hne : x () ≠ 0 := by
    intro h
    apply ht.1
    simp [h]
  obtain ⟨b, hb⟩ := maxBad_exists hx hne
  suffices h : ∀ a, ∀ y ∈ LinearMap.range (matrix g), coeff d (y ()) ≠ 0 →
      MaxBad y a → score a < score d → False by
    apply h b x hx ht.1 hb
    exact lt_of_le_of_ne (ht.2 ((), b) hb.1) (fun he => hb.2.1 (by rw [score_injective he]; exact hs))
  intro a
  induction a using (InvImage.wf score wellFounded_lt).induction with
  | h a ih =>
    intro y hy hty ha hlt
    obtain ⟨i, hi⟩ := exists_bad_pair ha.2.1
    let e := a - pairExp (lhs i)
    let c := coeff a (y ()) / coeff (l i).2 (g i (l i).1)
    let z := monomial e c • g i
    have hz : z ∈ LinearMap.range (matrix g) :=
      (LinearMap.range _).smul_mem _ (column_mem g i)
    have he : shift e (l i) = ((), a) := Prod.ext rfl (tsub_add_cancel_of_le hi)
    have hlead : Leads o z ((), a) := by
      have hh := (quad_leads i).shifted e (div_ne_zero ha.1 (quad_leads i).1)
      rw [he] at hh
      exact hh
    have hcancel : coeff a ((y - z) ()) = 0 := by
      rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
      have hadd : e + (l i).2 = a := congrArg Prod.snd he
      conv_rhs => rw [← hadd]
      simp only [z, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]
      exact (div_mul_cancel₀ _ (quad_leads i).1).symm
    have hty' : coeff d ((y - z) ()) ≠ 0 := by
      have hz' : coeff d (z ()) = 0 := by
        by_contra h
        exact hlt.not_ge (hlead.2 ((), d) h)
      rwa [Pi.sub_apply, coeff_sub, hz', sub_zero]
    have hy' := (LinearMap.range (matrix g)).sub_mem hy hz
    obtain ⟨b', hb'⟩ := maxBad_exists hy' (fun h => hty' (by rw [h, coeff_zero]))
    have hlt' : score b' < score a := by
      apply lt_of_le_of_ne
      · by_cases h : coeff b' (y ()) = 0
        · apply hlead.2 ((), b')
          intro hz'
          exact hb'.1 (by rw [Pi.sub_apply, coeff_sub, h, hz', sub_zero])
        exact ha.2.2 _ h hb'.2.1
      · intro heq
        exact hb'.1 ((score_injective heq).symm ▸ hcancel)
    exact ih b' hlt' (y - z) hy' hty' hb' (hlt'.trans hlt)

/-- The 35 quadrics are a Gröbner basis for the Plücker ideal in the chosen
base order. Every nonzero vector in their range has divisible leading term. -/
theorem quad_groebner : ∀ x ∈ LinearMap.range (matrix g), ∀ t, Leads o x t →
    ∃ i, Divides (l i) t := by
  intro x hx t ht
  obtain ⟨i, hi⟩ := exists_bad_pair (not_standard_of_leads hx ht)
  exact ⟨i, Subsingleton.elim _ _, hi⟩

end Gr36
