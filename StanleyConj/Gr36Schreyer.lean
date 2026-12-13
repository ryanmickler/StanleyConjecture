import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Prod.Lex

/-!
# A certificate for exactness of successive polynomial matrices

A column has a specified nonzero leading term. For each pair of columns with
the same leading position, we require some relation whose leading term divides
the pair's Schreyer term. This allows using a single relation for several
pairs. No assumption on the image ideal or on dimensions of graded pieces is
needed for this step.
-/

noncomputable section

open MvPolynomial Finset

namespace Gr36
namespace Schreyer

variable {σ I J L Γ : Type} {K : Type} [Field K]

/-- A module monomial consists of its basis index and its exponent. -/
abbrev Term (σ I : Type) := I × (σ →₀ ℕ)

/-- Multiplication of a module monomial by a scalar monomial. -/
def shift (e : σ →₀ ℕ) (t : Term σ I) : Term σ I := (t.1, e + t.2)

/-- Divisibility requires equality of the basis indices. -/
def Divides (s t : Term σ I) : Prop := s.1 = t.1 ∧ s.2 ≤ t.2

/-- A key for comparing module terms, compatible with multiplication.
In the reduction theorem the key type also has well-founded strict order. -/
structure TermOrder (σ I Γ : Type) [LinearOrder Γ] where
  key : Term σ I → Γ
  inj : Function.Injective key
  mono : ∀ (e : σ →₀ ℕ) {s t : Term σ I}, key s ≤ key t → key (shift e s) ≤ key (shift e t)

/-- Polynomial matrix with the given columns, acting on column vectors. -/
def matrix [Fintype I] (g : I → J → MvPolynomial σ K) :
    (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K) :=
  ∑ i, (LinearMap.proj i).smulRight (g i)

/-- The polynomial matrix acts by linear combination of its columns. -/
theorem matrix_apply [Fintype I] (g : I → J → MvPolynomial σ K)
    (x : I → MvPolynomial σ K) (j : J) :
    matrix g x j = ∑ i, x i * g i j := by
  simp [matrix, LinearMap.sum_apply, sum_apply]

/-- Each column lies in the image of its polynomial matrix. -/
theorem column_mem [Fintype I] (g : I → J → MvPolynomial σ K) (i : I) :
    g i ∈ LinearMap.range (matrix g) := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  simp [matrix_apply, Pi.single_apply]

variable [LinearOrder Γ]

/-- A nonzero coefficient at the largest key in a polynomial vector. -/
def Leads (o : TermOrder σ I Γ) (x : I → MvPolynomial σ K) (t : Term σ I) : Prop :=
  coeff t.2 (x t.1) ≠ 0 ∧
    ∀ s : Term σ I, coeff s.2 (x s.1) ≠ 0 → o.key s ≤ o.key t

/-- A nonzero vector of finite rank has a leading term. -/
theorem exists_lead [Fintype I] (o : TermOrder σ I Γ)
    {x : I → MvPolynomial σ K} (hx : x ≠ 0) : ∃ t, Leads o x t := by
  classical
  let S := univ.biUnion (fun i => (x i).support.image (Prod.mk i))
  have hm (s : Term σ I) : s ∈ S ↔ coeff s.2 (x s.1) ≠ 0 := by
    rcases s with ⟨i, e⟩
    simp [S, mem_support_iff]
  have hn : S.Nonempty := by
    by_contra h
    apply hx
    funext i
    ext e
    rw [Pi.zero_apply, coeff_zero]
    exact by_contra (fun he => h ⟨(i, e), (hm (i, e)).mpr he⟩)
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image o.key hn
  exact ⟨t, (hm t).mp ht, fun s hs => hmax s ((hm s).mpr hs)⟩

/-- Multiplication by a monomial translates the leading term. -/
theorem Leads.shifted {o : TermOrder σ I Γ} {x : I → MvPolynomial σ K} {t : Term σ I}
    (hx : Leads o x t) (e : σ →₀ ℕ) {c : K} (hc : c ≠ 0) :
    Leads o (monomial e c • x) (shift e t) := by
  constructor
  · simpa only [shift, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul] using
      mul_ne_zero hc hx.1
  · rintro ⟨i, d⟩ hd
    change coeff d (monomial e c * x i) ≠ 0 at hd
    rw [coeff_monomial_mul'] at hd
    split at hd
    next h =>
      have hle := o.mono e (hx.2 (i, d - e) (right_ne_zero_of_mul hd))
      simpa only [shift, add_tsub_cancel_of_le h] using hle
    next => contradiction

/-- Reduction in a submodule by a vector with a dividing lead. This proves
generation even when only a proper subset of the candidate reducers is used. -/
theorem mem_of_lead_divisors [Fintype I] [WellFoundedLT Γ] (o : TermOrder σ I Γ)
    (M N : Submodule (MvPolynomial σ K) (I → MvPolynomial σ K)) (hn : N ≤ M)
    (hdiv : ∀ x ∈ M, ∀ t, Leads o x t →
      ∃ y ∈ N, ∃ s, Leads o y s ∧ Divides s t) : M ≤ N := by
  classical
  suffices h : ∀ t, ∀ x ∈ M, Leads o x t → x ∈ N by
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ N.zero_mem
    obtain ⟨t, ht⟩ := exists_lead o hz
    exact h t x hx ht
  intro t
  induction t using (InvImage.wf o.key wellFounded_lt).induction with
  | h t ih =>
    intro x hx ht
    obtain ⟨y, hy, s, hs, hst⟩ := hdiv x hx t ht
    let c := coeff t.2 (x t.1) / coeff s.2 (y s.1)
    let z := monomial (t.2 - s.2) c • y
    have hz : z ∈ N := N.smul_mem _ hy
    have he : shift (t.2 - s.2) s = t :=
      Prod.ext hst.1 (tsub_add_cancel_of_le hst.2)
    have hzlead : Leads o z t := by
      have hu := hs.shifted (t.2 - s.2) (div_ne_zero ht.1 hs.1)
      rw [he] at hu
      exact hu
    have hcancel : coeff t.2 ((x - z) t.1) = 0 := by
      rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
      conv_rhs => rw [← he]
      simp only [shift, z, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]
      exact (div_mul_cancel₀ _ hs.1).symm
    have hsub : x - z ∈ N := by
      by_cases h0 : x - z = 0
      · rw [h0]
        exact N.zero_mem
      obtain ⟨u, hu⟩ := exists_lead o h0
      refine ih u ?_ (x - z) (M.sub_mem hx (hn hz)) hu
      change o.key u < o.key t
      apply lt_of_le_of_ne
      · by_cases hxu : coeff u.2 (x u.1) = 0
        · apply hzlead.2 u
          intro hzu
          exact hu.1 (by rw [Pi.sub_apply, coeff_sub, hxu, hzu, sub_zero])
        exact ht.2 _ hxu
      · intro h
        exact hu.1 ((o.inj h).symm ▸ hcancel)
    simpa only [sub_add_cancel] using N.add_mem hsub hz

/-- The induced key first compares the product with the column lead and then
the column index. A tie in the product is resolved in favor of the later index. -/
def induced [LinearOrder I] (o : TermOrder σ J Γ) (l : I → Term σ J) :
    TermOrder σ I (Γ ×ₗ I) where
  key t := toLex (o.key (shift t.2 (l t.1)), t.1)
  inj := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, o.inj.eq_iff] at h
    obtain ⟨h, rfl⟩ := h
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h))
  mono := by
    rintro e ⟨i, a⟩ ⟨j, b⟩ h
    rw [Prod.Lex.toLex_le_toLex] at h ⊢
    have he (x : σ →₀ ℕ) (t : Term σ J) : shift (e + x) t = shift e (shift x t) :=
      Prod.ext rfl (add_assoc _ _ _)
    simp only [show ∀ (x : σ →₀ ℕ) (i : I), (shift e (i, x)).1 = i from fun _ _ => rfl,
      show ∀ (x : σ →₀ ℕ) (i : I), (shift e (i, x)).2 = e + x from fun _ _ => rfl, he]
    rcases h with h | ⟨h, hi⟩
    · left
      refine lt_of_le_of_ne (o.mono e h.le) ?_
      intro heq
      have hr := o.inj heq
      apply h.ne
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      exact congrArg o.key (Prod.ext h1 (add_left_cancel h2))
    · exact Or.inr ⟨congrArg (fun t => o.key (shift e t)) (o.inj h), hi⟩

variable [LinearOrder I]

/-- A nonzero summand contributing to the maximal product term must have
the same product lead. This uses compatibility of the target order with shifts. -/
private theorem equal_product {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
    {l : I → Term σ J} (hg : ∀ i, Leads o (g i) (l i))
    {x : I → MvPolynomial σ K} {t : Term σ I} (ht : Leads (induced o l) x t)
    (s : Term σ I) (hs : coeff s.2 (x s.1) ≠ 0)
    (h : let u := shift t.2 (l t.1)
         coeff u.2 (monomial s.2 (coeff s.2 (x s.1)) * g s.1 u.1) ≠ 0) :
    shift s.2 (l s.1) = shift t.2 (l t.1) ∧ s.1 ≤ t.1 := by
  have h₁ := ht.2 s hs
  simp only [induced, Prod.Lex.toLex_le_toLex] at h₁
  have h₂ := ((hg s.1).shifted s.2 hs).2 (shift t.2 (l t.1)) h
  rcases h₁ with hlt | ⟨heq, hle⟩
  · exact False.elim (hlt.not_ge h₂)
  exact ⟨o.inj heq, hle⟩

variable [Fintype I]

/-- If the leading term of a relation is on column j, an earlier column
has the same leading position and contributes to the same product term.
The lcm divided by the lead of j therefore divides the coefficient on j. -/
theorem earlier_of_relation {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
    {l : I → Term σ J} (hg : ∀ i, Leads o (g i) (l i))
    {x : I → MvPolynomial σ K} (hx : matrix g x = 0) {t : Term σ I}
    (ht : Leads (induced o l) x t) :
    ∃ i < t.1, (l i).1 = (l t.1).1 ∧ ((l i).2 ⊔ (l t.1).2) - (l t.1).2 ≤ t.2 := by
  classical
  let u := shift t.2 (l t.1)
  have hc := congrArg (fun y => coeff u.2 (y u.1)) hx
  simp only [matrix_apply, coeff_sum, Pi.zero_apply, coeff_zero] at hc
  have hcontrib (i : I) (hi : coeff u.2 (x i * g i u.1) ≠ 0) :
      ∃ e, shift e (l i) = u ∧ i ≤ t.1 := by
    rw [as_sum (x i), Finset.sum_mul, coeff_sum] at hi
    obtain ⟨e, he, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact ⟨e, equal_product hg ht (i, e) (mem_support_iff.mp he) h⟩
  by_contra! hn
  rw [sum_eq_single_of_mem t.1 (mem_univ _)] at hc
  · rw [as_sum (x t.1), Finset.sum_mul, coeff_sum,
        sum_eq_single_of_mem t.2 (mem_support_iff.mpr ht.1)] at hc
    · exact ((hg t.1).shifted t.2 ht.1).1 hc
    · intro e he hne
      by_contra hh
      have heq := (equal_product hg ht (t.1, e) (mem_support_iff.mp he) hh).1
      exact hne (add_right_cancel (congrArg Prod.snd heq))
  · intro i _ hne
    by_contra hh
    obtain ⟨e, he, hle⟩ := hcontrib i hh
    have hp := congrArg Prod.fst he
    have hq : e + (l i).2 = t.2 + (l t.1).2 := congrArg Prod.snd he
    apply hn i (lt_of_le_of_ne hle hne) hp
    apply tsub_le_iff_right.mpr
    exact sup_le (le_add_self.trans_eq hq) le_add_self

/-- For every pair in the same position, a proposed next lead divides the
lcm quotient on the later column. The same witness can serve multiple pairs. -/
def Covers (l : I → Term σ J) (m : L → Term σ I) : Prop :=
  ∀ i j, i < j → (l i).1 = (l j).1 →
    ∃ k, Divides (m k) (j, ((l i).2 ⊔ (l j).2) - (l j).2)

/-- One Schreyer step. The supplied columns need only be relations, have
the specified leads and cover the pairs. These checks imply exactness on
arbitrary polynomial vectors, including nonhomogeneous ones. -/
theorem exact_of_covers [WellFoundedLT Γ] [Fintype L]
    {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
    {l : I → Term σ J} {f : L → I → MvPolynomial σ K} {m : L → Term σ I}
    (hg : ∀ i, Leads o (g i) (l i))
    (hf : ∀ k, Leads (induced o l) (f k) (m k))
    (hrel : ∀ k, matrix g (f k) = 0) (hcov : Covers l m) :
    LinearMap.range (matrix f) = LinearMap.ker (matrix g) := by
  have hin : LinearMap.range (matrix f) ≤ LinearMap.ker (matrix g) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    rw [matrix_apply]
    simp only [matrix_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.mul_sum]
    have hz := congrFun (hrel k) j
    rw [matrix_apply, Pi.zero_apply] at hz
    rw [hz, mul_zero]
  apply le_antisymm hin
  apply mem_of_lead_divisors (induced o l) _ _ hin
  intro x hx t ht
  obtain ⟨i, hi, he, hd⟩ := earlier_of_relation hg (LinearMap.mem_ker.mp hx) ht
  obtain ⟨k, hk, hk'⟩ := hcov i t.1 hi he
  exact ⟨f k, column_mem f k, m k, hf k, hk, hk'.trans hd⟩

/-- The last matrix is injective if distinct columns lead in distinct positions. -/
theorem injective_of_positions {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
    {l : I → Term σ J} (hg : ∀ i, Leads o (g i) (l i))
    (hpos : Function.Injective fun i => (l i).1) : Function.Injective (matrix g) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [LinearMap.mem_ker] at hx
  change x = 0
  by_contra h
  obtain ⟨t, ht⟩ := exists_lead (induced o l) h
  obtain ⟨i, hi, he, _⟩ := earlier_of_relation hg hx ht
  exact hi.ne (hpos he)

end Schreyer

namespace Schreyer

/-- Bundling the comparison type allows the key to gain one index at
each step in an arbitrarily long sequence of polynomial matrices. -/
structure Order (σ I : Type) where
  Γ : Type
  linear : LinearOrder Γ
  wf : WellFoundedLT Γ
  ord : TermOrder σ I Γ

attribute [instance] Order.linear Order.wf

variable {σ I J : Type}

/-- Extend the target order by the column leads and the new index. -/
def Order.next [LinearOrder I] [Fintype I] (o : Order σ J) (l : I → Term σ J) :
    Order σ I where
  Γ := o.Γ ×ₗ I
  linear := inferInstance
  wf := inferInstance
  ord := induced o.ord l

variable {K : Type} [Field K]

/-- Proposed differentials from term n+1 to term n, with zero ranks allowed.
The first order is on the degree-zero free module. -/
structure Tower (σ K : Type) [Field K] where
  rank : ℕ → ℕ
  base : Order σ (Fin (rank 0))
  col : ∀ n, Fin (rank (n + 1)) → Fin (rank n) → MvPolynomial σ K
  lead : ∀ n, Fin (rank (n + 1)) → Term σ (Fin (rank n))

namespace Tower

variable (A : Tower σ K)

/-- Polynomial-linear differential from homological degree n+1 to n. -/
def d (n : ℕ) := matrix (A.col n)

/-- The recursive Schreyer order at each level, starting with the base order. -/
def order : (n : ℕ) → Order σ (Fin (A.rank n))
  | 0 => A.base
  | n + 1 => (order n).next (A.lead n)

/-- Local tests up to length N. At the top, distinct leading positions
replace the pair coverage condition. No exactness is assumed. -/
structure Certificate (N : ℕ) : Prop where
  bounded : ∀ i, N < i → A.rank i = 0
  leads : ∀ n, n < N → ∀ i, Leads (A.order n).ord (A.col n i) (A.lead n i)
  relations : ∀ n, n + 1 < N → ∀ k, A.d n (A.col (n+1) k) = 0
  covers : ∀ n, n + 1 < N → Covers (A.lead n) (A.lead (n+1))
  terminal : ∀ n, n + 1 = N → Function.Injective fun i => (A.lead n i).1

/-- A finite certified tower is exact in every positive homological degree.
This includes injectivity of the last differential and all zero terms above it. -/
theorem Certificate.exact {A : Tower σ K} {N : ℕ} (h : A.Certificate N) (n : ℕ) :
    LinearMap.range (A.d (n+1)) = LinearMap.ker (A.d n) := by
  by_cases hn : n + 1 < N
  · have hf := h.leads (n+1) hn
    rw [order] at hf
    exact exact_of_covers (h.leads n (by omega)) hf (h.relations n hn) (h.covers n hn)
  have hz : IsEmpty (Fin (A.rank (n+1+1))) := by
    rw [h.bounded _ (by omega)]
    infer_instance
  have hi : Function.Injective (A.d n) := by
    by_cases he : n + 1 = N
    · exact injective_of_positions (h.leads n (by omega)) (h.terminal n he)
    have : IsEmpty (Fin (A.rank (n+1))) := by
      rw [h.bounded _ (by omega)]
      infer_instance
    exact Function.injective_of_subsingleton _
  rw [LinearMap.ker_eq_bot.mpr hi]
  exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])

end Tower

end Schreyer
end Gr36
