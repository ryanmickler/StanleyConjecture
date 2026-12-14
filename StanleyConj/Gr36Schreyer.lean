import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Prod.Lex

/-!
# A leading-term test for exactness of polynomial matrices

This module gives conditions on leading terms that make a sequence of matrices over a polynomial
ring K[x] = K[x_s : s ∈ σ], for any field K, exact. These are the leading-term arguments of
Schreyer's construction of syzygies, proved here without external input. They are the general
part of the resolution in `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2.

**Objects and notation.**
* A *module term* (i, x^e) (`Gr36.Schreyer.Term`) is a basis index i of a free module with a
  monomial exponent e. It *divides* (j, x^f) (`Divides`) when i = j and e ≤ f in every variable.
* A *term order* (`TermOrder`) is an injective key from module terms into a linear order Γ that is
  preserved under multiplication of both terms by the same monomial. The reduction theorems also
  require Γ to be well founded.
* For columns g_i (i ∈ I) in K[x]^J, write g also for the K[x]-linear map K[x]^I → K[x]^J
  (`matrix g`) sending the basis vector e_i to g_i.
* A vector has *leading term* t (`Leads`) when its coefficient at t is nonzero and every term with
  nonzero coefficient has key at most that of t. Write l_i for the leading term of g_i. Vectors
  of coefficients are written v, to distinguish them from the variables x.
* The *Schreyer order* (`induced`) on terms of K[x]^I compares (i, x^e) by the key of x^e · l_i,
  and then by the index i, the later index being larger.
* For i < j with l_i and l_j in the same position, the *pair lead* is (j, lcm(l_i, l_j)/l_j).
  Terms m_k *cover the pairs* (`Covers`) when every pair lead is divisible by some m_k.

**Main results.**
* `Gr36.Schreyer.mem_of_lead_divisors`: for submodules N ≤ M, if the leading term of every
  nonzero element of M is divisible by the leading term of some element of N, then M ≤ N.
* `Gr36.Schreyer.earlier_of_relation`: if Σ_i v_i g_i = 0 and v has leading term (j, x^e) in the
  Schreyer order, then some i < j has l_i in the position of l_j and lcm(l_i, l_j)/l_j divides x^e.
* `Gr36.Schreyer.exact_of_covers`: if the columns f_k are relations among the g_i with leading terms
  m_k in the Schreyer order, and the m_k cover the pairs, then the image of f is the kernel of g.
* `Gr36.Schreyer.injective_of_positions`: if the leading terms of the columns lie in distinct
  positions, g is injective.
* `Gr36.Schreyer.Tower.Certificate.exact`: a sequence of matrices (`Tower`) that passes these tests
  up to length N is exact at every positive term.

The tests do not assume that the columns g_i form a Gröbner basis of their image, nor anything
about dimensions of graded pieces. One term m_k may cover several pairs.

**Sources.** `plucker_resolution.md`, §2, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §1 "Presentation and the
Schreyer criterion".
-/

noncomputable section

open MvPolynomial Finset

namespace Gr36
namespace Schreyer

variable {σ I J L Γ : Type} {K : Type} [Field K]

/-- A module term: a basis index in I together with the exponent vector of a monomial in the
variables σ. -/
abbrev Term (σ I : Type) := I × (σ →₀ ℕ)

/-- The product of the monomial x^e with the module term t: the same basis index, with e added
to the exponent. -/
def shift (e : σ →₀ ℕ) (t : Term σ I) : Term σ I := (t.1, e + t.2)

/-- The module term s divides t: both have the same basis index, and the exponent of s is at most
that of t in every variable. -/
def Divides (s t : Term σ I) : Prop := s.1 = t.1 ∧ s.2 ≤ t.2

/-- A term order on module terms with basis I: an injective key into a linear order Γ such that
key s ≤ key t implies key (x^e · s) ≤ key (x^e · t) for every monomial x^e. The reduction
theorems also require the strict order on Γ to be well founded. -/
structure TermOrder (σ I Γ : Type) [LinearOrder Γ] where
  key : Term σ I → Γ
  inj : Function.Injective key
  mono : ∀ (e : σ →₀ ℕ) {s t : Term σ I}, key s ≤ key t → key (shift e s) ≤ key (shift e t)

/-- The polynomial matrix with columns g_i: the K[x]-linear map K[x]^I → K[x]^J sending a
coefficient vector v to Σ_i v_i · g_i. -/
def matrix [Fintype I] (g : I → J → MvPolynomial σ K) :
    (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (J → MvPolynomial σ K) :=
  ∑ i, (LinearMap.proj i).smulRight (g i)

/-- The j-th entry of g(v) is Σ_i v_i · (g_i)_j. -/
theorem matrix_apply [Fintype I] (g : I → J → MvPolynomial σ K)
    (x : I → MvPolynomial σ K) (j : J) :
    matrix g x j = ∑ i, x i * g i j := by
  simp [matrix, LinearMap.sum_apply, sum_apply]

/-- Each column g_i lies in the image of g. -/
theorem column_mem [Fintype I] (g : I → J → MvPolynomial σ K) (i : I) :
    g i ∈ LinearMap.range (matrix g) := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  funext j
  simp [matrix_apply, Pi.single_apply]

variable [LinearOrder Γ]

/-- The vector v has leading term t for the order o: the coefficient of v at t is nonzero, and
every term at which v has a nonzero coefficient has key at most the key of t. -/
def Leads (o : TermOrder σ I Γ) (x : I → MvPolynomial σ K) (t : Term σ I) : Prop :=
  coeff t.2 (x t.1) ≠ 0 ∧
    ∀ s : Term σ I, coeff s.2 (x s.1) ≠ 0 → o.key s ≤ o.key t

/-- Every nonzero vector of a free module of finite rank has a leading term. -/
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

/-- If v has leading term t and c ≠ 0, then c · x^e · v has leading term x^e · t. -/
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

/-- Let N ≤ M be submodules of K[x]^I and let the key order be well founded. If, for every
element of M with leading term t, some element of N has a leading term dividing t, then M ≤ N.
The proof cancels t by a monomial multiple of that element of N and proceeds by induction on
the key. Only the elements of N named by the hypothesis are used. -/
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

/-- The Schreyer order on terms of K[x]^I determined by a term order o on K[x]^J and terms l_i:
the key of (i, x^e) is the key of x^e · l_i, followed by the index i, compared
lexicographically. When the products agree, the later index is larger. It is again a term
order. -/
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

/-- Let each g_i have leading term l_i, let v have leading term (j, x^e) in the Schreyer order, and
let v have a nonzero coefficient at (i, x^f). If that term of v, multiplied by the column g_i,
has a nonzero coefficient at x^e · l_j, then x^f · l_i = x^e · l_j and i ≤ j. This uses that o
is preserved under multiplication by monomials. -/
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

/-- Let each g_i have leading term l_i, let Σ_i v_i · g_i = 0, and let v have leading term
(j, x^e) in the Schreyer order. Then some i < j has l_i in the position of l_j, and
lcm(l_i, l_j)/l_j divides x^e. The coefficient of x^e · l_j in Σ_i v_i · g_i must cancel, and
only terms with an earlier index can contribute to it. -/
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

/-- The terms m_k cover the pairs for the leading terms l: for all i < j with l_i and l_j in the
same position, some m_k divides the pair lead (j, lcm(l_i, l_j)/l_j). One m_k may serve
several pairs. -/
def Covers (l : I → Term σ J) (m : L → Term σ I) : Prop :=
  ∀ i j, i < j → (l i).1 = (l j).1 →
    ∃ k, Divides (m k) (j, ((l i).2 ⊔ (l j).2) - (l j).2)

/-- One step of the exactness test. Let the columns g_i have leading terms l_i, and let the
columns f_k be relations among them, Σ_i (f_k)_i · g_i = 0, with leading terms m_k in the
Schreyer order. If the m_k cover the pairs for l, then the image of f is the kernel of g. The
statement concerns all polynomial vectors, homogeneous or not. -/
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

/-- If the leading terms l_i of the columns lie in pairwise distinct positions, then g is
injective, since by `earlier_of_relation` a nonzero relation would need two of them in the
same position. -/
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

/-- A term order on module terms with basis I, together with its key type Γ, a linear order on Γ
and the condition that this order is well founded. Because the key type is part of the data,
each module of a sequence of matrices of any length can have its own key type. -/
structure Order (σ I : Type) where
  Γ : Type
  linear : LinearOrder Γ
  wf : WellFoundedLT Γ
  ord : TermOrder σ I Γ

attribute [instance] Order.linear Order.wf

variable {σ I J : Type}

/-- The Schreyer order on the source of a matrix, determined by an order on the target and the
leading terms l of the columns. Its key type is Γ × I with the lexicographic order. -/
def Order.next [LinearOrder I] [Fintype I] (o : Order σ J) (l : I → Term σ J) :
    Order σ I where
  Γ := o.Γ ×ₗ I
  linear := inferInstance
  wf := inferInstance
  ord := induced o.ord l

variable {K : Type} [Field K]

/-- A sequence of polynomial matrices proposed as a free resolution: `rank n` is the rank of the
free module F_n, `base` is a well-founded term order on F_0, `col n` lists the columns of the
matrix F_{n+1} → F_n, and `lead n` their proposed leading terms. Ranks may be zero. -/
structure Tower (σ K : Type) [Field K] where
  rank : ℕ → ℕ
  base : Order σ (Fin (rank 0))
  col : ∀ n, Fin (rank (n + 1)) → Fin (rank n) → MvPolynomial σ K
  lead : ∀ n, Fin (rank (n + 1)) → Term σ (Fin (rank n))

namespace Tower

variable (A : Tower σ K)

/-- The K[x]-linear differential d_n : F_{n+1} → F_n whose columns are the listed columns of
F_{n+1} → F_n (`col n`). -/
def d (n : ℕ) := matrix (A.col n)

/-- The term order on F_n: the base order for n = 0, and on F_{n+1} the Schreyer order
determined by the order on F_n and the leading terms `lead n`. -/
def order : (n : ℕ) → Order σ (Fin (A.rank n))
  | 0 => A.base
  | n + 1 => (order n).next (A.lead n)

/-- The tests that make a tower exact up to length N. All ranks above N vanish (`bounded`). For
n < N each column of d_n has its stated leading term in the order on F_n (`leads`). For
n + 1 < N the columns of d_{n+1} are relations among those of d_n (`relations`), and their
leading terms cover the pairs for the leading terms of d_n (`covers`). The leading terms of
d_{N−1} lie in distinct positions (`terminal`). No exactness is assumed. -/
structure Certificate (N : ℕ) : Prop where
  bounded : ∀ i, N < i → A.rank i = 0
  leads : ∀ n, n < N → ∀ i, Leads (A.order n).ord (A.col n i) (A.lead n i)
  relations : ∀ n, n + 1 < N → ∀ k, A.d n (A.col (n+1) k) = 0
  covers : ∀ n, n + 1 < N → Covers (A.lead n) (A.lead (n+1))
  terminal : ∀ n, n + 1 = N → Function.Injective fun i => (A.lead n i).1

/-- A tower that passes the tests up to length N is exact at every positive term: the image of
d_{n+1} is the kernel of d_n for every n. Below the top this is `exact_of_covers`. For
n + 1 = N the differential d_n is injective by `injective_of_positions`, and above N the
modules are zero. -/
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
