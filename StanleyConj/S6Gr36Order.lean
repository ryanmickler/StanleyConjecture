import StanleyConj.S6Gr36Presentation

/-!
# A Gröbner basis of the Plücker ideal

This module fixes a monomial order on the ring R of the twenty Plücker variables and proves that
the 35 quadrics q_k form a Gröbner basis of the cone ideal, with the incomparable pairs
as leading monomials. This order is the starting order of the Schreyer construction in
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2, second paragraph. The
notation is that of `S6Gr36Standard`, `S6Gr36Quadrics` and `Gr36Schreyer`.

**The order.** Write p_0, …, p_19 for the variables in the lexicographic numbering of triples
(`Gr36.lexCoord`). Monomials are compared first by degree. At equal degree, the lists of variable
indices of the two monomials, each sorted increasingly, are compared lexicographically, and the
larger list gives the larger monomial. Equivalently, at the first index i where the exponents
differ, the monomial with the smaller exponent of p_i is larger. This is the graded reverse
lexicographic order with p_19 > p_18 > … > p_0. The key of a monomial with exponent d
(`Gr36.score`) consists of its degree followed by the vector o(d) (`Gr36.otherCounts`), whose
i-th entry is the degree minus the exponent of p_i, compared lexicographically.

**Main results.**
* `Gr36.quad_leads`: the leading monomial of q_i is its incomparable pair.
* `Gr36.mem_range_g`: the image of the matrix of the 35 quadrics into the free module of rank one
  is the cone ideal.
* `Gr36.not_standard_of_leads`: the leading monomial of a nonzero element of the cone ideal is
  not standard.
* `Gr36.quad_groebner`: the leading monomial of every nonzero element of the cone ideal is
  divisible by the incomparable pair of some quadric.

**Sources.** `plucker_resolution.md`, §2, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §2 "Starting Gröbner
basis".
-/

noncomputable section

open MvPolynomial Gr36.Schreyer

namespace Gr36

/-- The key type of the order: a degree followed by a vector of twenty natural numbers, both
compared lexicographically. -/
abbrev Γ := ℕ ×ₗ Lex (Fin 20 →₀ ℕ)

/-- The vector o(d) whose i-th entry is the degree of the monomial minus the exponent of p_i,
the number of factors other than p_i counted with multiplicity. -/
def otherCounts (d : Exp) : Fin 20 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d.degree - d (lexCoord i)

/-- The i-th entry of o(d) is the degree of d minus the exponent of p_i. -/
theorem otherCounts_apply (d : Exp) (i : Fin 20) :
    otherCounts d i = d.degree - d (lexCoord i) := by
  simp [otherCounts]

/-- The vector o is additive: o(d + e) = o(d) + o(e), so the vector of a product of monomials
is the sum of their vectors. -/
theorem otherCounts_add (d e : Exp) : otherCounts (d + e) = otherCounts d + otherCounts e := by
  ext i
  simp only [Finsupp.add_apply, otherCounts_apply, map_add]
  have hd := Finsupp.le_degree (lexCoord i) d
  have he := Finsupp.le_degree (lexCoord i) e
  omega

/-- The key of a monomial with exponent d: its degree, followed by o(d). -/
def score (d : Exp) : Γ := toLex (d.degree, toLex (otherCounts d))

/-- Different monomials have different keys: the degree and the vector of counts determine every
exponent. -/
theorem score_injective : Function.Injective score := by
  intro d e h
  simp only [score, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  ext j
  obtain ⟨i, rfl⟩ := lexCoord_surjective j
  have hm := DFunLike.congr_fun h.2 i
  rw [otherCounts_apply, otherCounts_apply, h.1] at hm
  have hd := Finsupp.le_degree (lexCoord i) d
  have he := Finsupp.le_degree (lexCoord i) e
  omega

/-- Multiplying two monomials by the same monomial preserves the order between them. -/
theorem score_add {d e : Exp} (h : score d ≤ score e) (a : Exp) :
    score (a + d) ≤ score (a + e) := by
  simp only [score, Prod.Lex.toLex_le_toLex, map_add, otherCounts_add,
    toLex_add, add_lt_add_iff_left, add_right_inj] at h ⊢
  exact h.imp_right fun h' => ⟨h'.1, add_le_add_right h'.2 _⟩

/-- The term order on the free module of rank one over R given by the key of monomials
(`Gr36.score`). -/
def quadOrder : TermOrder Col Unit Γ where
  key t := score t.2
  inj _ _ h := Prod.ext (Subsingleton.elim _ _) (score_injective h)
  mono e _ _ h := score_add h e

/-- The 35 quadrics as the columns of a matrix into the free module of rank one. -/
def quadColumn (i : Fin 35) (_ : Unit) : R := quad i

/-- The leading term of the i-th column: the incomparable monomial of rule i. -/
def quadLead (i : Fin 35) : Term Col Unit := ((), pairExp (lhs i))

set_option maxRecDepth 8000 in
/-- Each pair (a, b) on the right of rule k has a ≤ b, and a is strictly smaller than the first
number of the incomparable pair of rule k. -/
theorem rhs_index : ∀ k, ∀ a ∈ rhs k, a.2.1 < (lhs k).1 ∧ a.2.1 ≤ a.2.2 := by decide

/-- Each monomial on the right of rule k is strictly smaller than the incomparable monomial of
rule k. Both have degree two. At the first number a of the right-hand pair the right-hand
monomial contains p_a and the incomparable monomial does not, and they agree at all smaller
numbers. -/
theorem score_rhs (k : Fin 35) (a : Bool × Pair) (ha : a ∈ rhs k) :
    score (pairExp a.2) < score (pairExp (lhs k)) := by
  obtain ⟨h1, h2⟩ := rhs_index k a ha
  have h3 := h1.trans (lhs_bad k).1
  have hd (p : Pair) : (pairExp p).degree = 2 := by simp [pairExp]
  have hz (p : Pair) (i : Fin 20) (hi : i < p.1) (hj : i < p.2) :
      otherCounts (pairExp p) i = 2 := by
    rw [otherCounts_apply, hd]
    simp [pairExp, Finsupp.single_eq_of_ne (lexCoord_injective.ne hi.ne),
      Finsupp.single_eq_of_ne (lexCoord_injective.ne hj.ne)]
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

/-- A monomial with nonzero coefficient in the signed sum of a list is the monomial of one of
the pairs of the list. -/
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

/-- The leading term of the i-th quadric is its incomparable monomial (`Gr36.quadLead i`). The
coefficient of that monomial is 1, and every other monomial of the quadric is smaller by
`score_rhs`. -/
theorem quad_leads (i : Fin 35) : Leads quadOrder (quadColumn i) (quadLead i) := by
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

/-- A vector of the free module of rank one lies in the image of the matrix of quadrics if and
only if its entry lies in the cone ideal. -/
theorem mem_range_g (x : Unit → R) :
    x ∈ LinearMap.range (matrix quadColumn) ↔ x () ∈ coneIdeal := by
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

/-- The monomial b is the largest nonstandard monomial with nonzero coefficient in the entry of
x. -/
private def MaxBad (x : Unit → R) (b : Exp) : Prop :=
  coeff b (x ()) ≠ 0 ∧ ¬ Standard b ∧
    ∀ d, coeff d (x ()) ≠ 0 → ¬ Standard d → score d ≤ score b

/-- A nonzero element of the cone ideal has a nonstandard monomial, by
`Gr36.standard_independent`, and hence a largest one. -/
private theorem maxBad_exists {x : Unit → R} (hx : x ∈ LinearMap.range (matrix quadColumn))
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

/-- The leading monomial of a vector in the image of the matrix of quadrics, whose entry lies in
the cone ideal by `mem_range_g`, is not standard. Suppose it were. Cancel
the largest nonstandard monomial b by a multiple of a quadric whose incomparable monomial
divides b. This leaves the coefficient of the standard leading monomial, which is larger than
b, unchanged and makes the largest nonstandard monomial strictly smaller. Since the order is
well founded and every nonzero element of the ideal has a nonstandard monomial, this is a
contradiction. -/
theorem not_standard_of_leads {x : Unit → R} (hx : x ∈ LinearMap.range (matrix quadColumn))
    {t : Term Col Unit} (ht : Leads quadOrder x t) : ¬ Standard t.2 := by
  intro hs
  rcases t with ⟨⟨⟩, d⟩
  have hne : x () ≠ 0 := by
    intro h
    apply ht.1
    simp [h]
  obtain ⟨b, hb⟩ := maxBad_exists hx hne
  suffices h : ∀ a, ∀ y ∈ LinearMap.range (matrix quadColumn), coeff d (y ()) ≠ 0 →
      MaxBad y a → score a < score d → False by
    apply h b x hx ht.1 hb
    exact lt_of_le_of_ne (ht.2 ((), b) hb.1) (fun he => hb.2.1 (by rw [score_injective he]; exact hs))
  intro a
  induction a using (InvImage.wf score wellFounded_lt).induction with
  | h a ih =>
    intro y hy hty ha hlt
    obtain ⟨i, hi⟩ := exists_bad_pair ha.2.1
    let e := a - pairExp (lhs i)
    let c := coeff a (y ()) / coeff (quadLead i).2 (quadColumn i (quadLead i).1)
    let z := monomial e c • quadColumn i
    have hz : z ∈ LinearMap.range (matrix quadColumn) :=
      (LinearMap.range _).smul_mem _ (column_mem quadColumn i)
    have he : shift e (quadLead i) = ((), a) := Prod.ext rfl (tsub_add_cancel_of_le hi)
    have hlead : Leads quadOrder z ((), a) := by
      have hh := (quad_leads i).shifted e (div_ne_zero ha.1 (quad_leads i).1)
      rw [he] at hh
      exact hh
    have hcancel : coeff a ((y - z) ()) = 0 := by
      rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
      have hadd : e + (quadLead i).2 = a := congrArg Prod.snd he
      conv_rhs => rw [← hadd]
      simp only [z, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]
      exact (div_mul_cancel₀ _ (quad_leads i).1).symm
    have hty' : coeff d ((y - z) ()) ≠ 0 := by
      have hz' : coeff d (z ()) = 0 := by
        by_contra h
        exact hlt.not_ge (hlead.2 ((), d) h)
      rwa [Pi.sub_apply, coeff_sub, hz', sub_zero]
    have hy' := (LinearMap.range (matrix quadColumn)).sub_mem hy hz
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

/-- The 35 quadrics form a Gröbner basis of the cone ideal for this order: the leading monomial
of every nonzero element of the image is divisible by the incomparable monomial of some
quadric. It is nonstandard by `not_standard_of_leads`, so `Gr36.exists_bad_pair` applies. -/
theorem quad_groebner : ∀ x ∈ LinearMap.range (matrix quadColumn), ∀ t, Leads quadOrder x t →
    ∃ i, Divides (quadLead i) t := by
  intro x hx t ht
  obtain ⟨i, hi⟩ := exists_bad_pair (not_standard_of_leads hx ht)
  exact ⟨i, Subsingleton.elim _ _, hi⟩

end Gr36
