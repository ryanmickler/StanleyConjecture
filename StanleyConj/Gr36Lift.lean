import StanleyConj.Gr36Schreyer
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous Schreyer lifting over a polynomial ring

Starting with a homogeneous Gröbner basis, we construct an actual polynomial
relation for each pair of columns with the same leading position. We only
use divisibility of leading terms and the elementary order arguments in
`Gr36Schreyer`. The weight group can record all the torus indices at once.
-/

noncomputable section

open MvPolynomial Finset

namespace Gr36.Schreyer

variable {σ I J Γ K W : Type} [Field K] [AddCommMonoid W]
  [LinearOrder Γ] {o : TermOrder σ J Γ} {g : I → J → MvPolynomial σ K}
  {l : I → Term σ J}

/-- Predicate on every nonzero coefficient of a polynomial column. -/
def OnTerms (P : Term σ J → Prop) (x : J → MvPolynomial σ K) : Prop :=
  ∀ t : Term σ J, coeff t.2 (x t.1) ≠ 0 → P t

/-- A homogeneous column of weight a, with variables of weights w and
basis vectors in the target of shifts b. -/
def Pure (w : σ → W) (b : J → W) (a : W) (x : J → MvPolynomial σ K) : Prop :=
  OnTerms (fun t => Finsupp.weight w t.2 + b t.1 = a) x

/-- Homogeneity for the shifts determined by the column leads. -/
def shifts (w : σ → W) (b : J → W) (l : I → Term σ J) : I → W :=
  fun i => Finsupp.weight w (l i).2 + b (l i).1

/-- Each term in a difference occurs in one of the two columns. -/
theorem term_sub {x y : J → MvPolynomial σ K} {t : Term σ J}
    (h : coeff t.2 ((x - y) t.1) ≠ 0) :
    coeff t.2 (x t.1) ≠ 0 ∨ coeff t.2 (y t.1) ≠ 0 := by
  by_contra! hc
  exact h (by simp [hc.1, hc.2])

/-- A difference of two columns of the same weight has that weight. -/
theorem Pure.sub {w : σ → W} {b : J → W} {a : W} {x y : J → MvPolynomial σ K}
    (hx : Pure w b a x) (hy : Pure w b a y) : Pure w b a (x-y) :=
  fun t ht => (term_sub (t := t) ht).elim (hx t) (hy t)

/-- Multiplying a column by a monomial translates its weight. -/
theorem Pure.monomial {w : σ → W} {b : J → W} {a : W}
    {x : J → MvPolynomial σ K} (hx : Pure w b a x) (e : σ →₀ ℕ) (c : K) :
    Pure w b (Finsupp.weight w e + a) (monomial e c • x) := by
  rintro ⟨i,d⟩ h
  change coeff d (MvPolynomial.monomial e c * x i) ≠ 0 at h
  rw [coeff_monomial_mul'] at h
  split at h
  next he =>
    have hy := hx (i,d-e) (right_ne_zero_of_mul h)
    change Finsupp.weight w (d-e) + b i = a at hy
    change Finsupp.weight w d + b i = _
    rw [← hy, ← add_assoc, ← map_add, add_tsub_cancel_of_le he]
  next => contradiction

section Single

variable [DecidableEq I]

/-- A coefficient vector with one monomial in one position. -/
def basisTerm (t : Term σ I) (c : K) : I → MvPolynomial σ K :=
  Pi.single t.1 (monomial t.2 c)

/-- All nonzero terms of a single basis monomial have its index and exponent. -/
theorem basisTerm_only {t s : Term σ I} {c : K}
    (h : coeff s.2 (basisTerm t c s.1) ≠ 0) : s = t := by
  rcases s with ⟨i,d⟩
  rcases t with ⟨j,e⟩
  change coeff d ((Pi.single j (monomial e c) : I → MvPolynomial σ K) i) ≠ 0 at h
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same] at h
    exact Prod.ext rfl (mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr h)))
  · exact (h (by simp [Pi.single_eq_of_ne hij])).elim

/-- The coefficient at the specified term is exactly the given scalar. -/
theorem basisTerm_coeff (t : Term σ I) (c : K) :
    coeff t.2 (basisTerm t c t.1) = c := by
  classical
  simp [basisTerm, coeff_monomial]

variable [Fintype I]

/-- The image of a basis term is the corresponding monomial multiple. -/
theorem matrix_basisTerm (g : I → J → MvPolynomial σ K) (t : Term σ I) (c : K) :
    matrix g (basisTerm t c) = monomial t.2 c • g t.1 := by
  funext j
  simp [matrix_apply, basisTerm, Pi.single_apply]

end Single

variable [Fintype I]

/-- Every leading term of the image is divisible by a column lead. -/
def IsBasis (o : TermOrder σ J Γ) (g : I → J → MvPolynomial σ K)
    (l : I → Term σ J) : Prop :=
  ∀ x ∈ LinearMap.range (matrix g), ∀ t, Leads o x t → ∃ i, Divides (l i) t

variable [Fintype J] [WellFoundedLT Γ] {w : σ → W} {b : J → W}

/-- Division of a homogeneous vector in the image. The representation uses
only products strictly below the given bound, so its subtraction cannot
disturb the leading term of an S-pair. -/
theorem IsBasis.divide (hb : IsBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
    (hw : ∀ i, Pure w b (shifts w b l i) (g i)) (a : W) (B : Γ)
    (x : J → MvPolynomial σ K) (hx : x ∈ LinearMap.range (matrix g))
    (hp : Pure w b a x) (hlt : OnTerms (fun t => o.key t < B) x) :
    ∃ v, matrix g v = x ∧ Pure w (shifts w b l) a v ∧
      OnTerms (fun t => o.key (shift t.2 (l t.1)) < B) v := by
  classical
  let P (y : J → MvPolynomial σ K) := ∃ v, matrix g v = y ∧
    Pure w (shifts w b l) a v ∧ OnTerms (fun t => o.key (shift t.2 (l t.1)) < B) v
  have zero : P 0 := ⟨0, map_zero _, fun _ h => (h (by simp)).elim,
    fun _ h => (h (by simp)).elim⟩
  by_cases hz : x = 0
  · exact hz.symm ▸ zero
  obtain ⟨t, ht⟩ := exists_lead o hz
  have hB := hlt t ht.1
  clear hlt hz
  change P x
  induction t using (InvImage.wf o.key wellFounded_lt).induction generalizing x with
  | h t ih =>
    obtain ⟨i, hi⟩ := hb x hx t ht
    let e := t.2 - (l i).2
    let c := coeff t.2 (x t.1) / coeff (l i).2 (g i (l i).1)
    let u : Term σ I := (i,e)
    let y := monomial e c • g i
    have he : shift e (l i) = t := Prod.ext hi.1 (tsub_add_cancel_of_le hi.2)
    have hy : Leads o y t := he ▸ (hg i).shifted e (div_ne_zero ht.1 (hg i).1)
    have ha : Finsupp.weight w e + shifts w b l i = a := by
      have h := hp t ht.1
      rw [← he] at h
      simpa only [shifts, shift, map_add, add_assoc] using h
    have hc : coeff t.2 ((x-y) t.1) = 0 := by
      rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
      conv_rhs => rw [← he]
      simp only [shift, y, Pi.smul_apply, smul_eq_mul, coeff_monomial_mul]
      exact (div_mul_cancel₀ _ (hg i).1).symm
    have hs : P (x-y) := by
      by_cases hn : x-y = 0
      · rwa [hn]
      obtain ⟨s, hlead⟩ := exists_lead o hn
      have hst : o.key s < o.key t := by
        apply lt_of_le_of_ne
        · exact (term_sub (t := s) hlead.1).elim (ht.2 s) (hy.2 s)
        · exact fun h => hlead.1 ((o.inj h).symm ▸ hc)
      have hmem := (LinearMap.range (matrix g)).smul_mem (monomial e c) (column_mem g i)
      have hyw : Pure w b a y := ha ▸ (hw i).monomial e c
      exact ih s hst (x-y) ((LinearMap.range (matrix g)).sub_mem hx hmem)
        (hp.sub hyw) hlead (hst.trans hB)
    obtain ⟨v, hv, hvw, hvb⟩ := hs
    refine ⟨v + basisTerm u c, ?_, ?_, ?_⟩
    · rw [map_add, matrix_basisTerm, hv]
      exact sub_add_cancel _ _
    · intro s h
      by_cases h0 : coeff s.2 (v s.1) ≠ 0
      · exact hvw s h0
      have heq := basisTerm_only (s := s) (t := u) (c := c) (by
        simpa [Pi.add_apply, coeff_add, not_ne_iff.mp h0] using h)
      exact heq.symm ▸ ha
    · intro s h
      by_cases h0 : coeff s.2 (v s.1) ≠ 0
      · exact hvb s h0
      have heq := basisTerm_only (s := s) (t := u) (c := c) (by
        simpa [Pi.add_apply, coeff_add, not_ne_iff.mp h0] using h)
      rw [heq]
      change o.key (shift e (l i)) < B
      rwa [he]


variable [LinearOrder I]

/-- The Schreyer lead associated to a pair of column indices, with the
later index second. -/
def pairLead (l : I → Term σ J) (i j : I) : Term σ I :=
  (j, ((l i).2 ⊔ (l j).2) - (l j).2)

omit [Fintype J] [WellFoundedLT Γ] in
/-- Subtracting terms strictly below a lead preserves that lead. -/
theorem Leads.sub_lower {x y : J → MvPolynomial σ K} {t : Term σ J}
    (hx : Leads o x t) (hy : OnTerms (fun s => o.key s < o.key t) y) :
    Leads o (x - y) t := by
  have h0 : coeff t.2 (y t.1) = 0 := by_contra fun h => lt_irrefl _ (hy t h)
  exact ⟨by simpa [h0] using hx.1,
    fun s h => (term_sub (t := s) h).elim (hx.2 s) (fun hy' => (hy s hy').le)⟩

/-- A same-position pair lifts to a homogeneous relation. Both products
have the same weight at the lcm. Their difference can be divided using
only smaller products, so the later column determines the Schreyer lead. -/
theorem IsBasis.lift_pair (hb : IsBasis o g l) (hg : ∀ i, Leads o (g i) (l i))
    (hw : ∀ i, Pure w b (shifts w b l i) (g i))
    (i j : I) (hij : i < j) (hp : (l i).1 = (l j).1) :
    ∃ v, matrix g v = 0 ∧ Leads (induced o l) v (pairLead l i j) ∧
      Pure w (shifts w b l) (Finsupp.weight w (pairLead l i j).2 + shifts w b l j) v := by
  let m := (l i).2 ⊔ (l j).2
  let t : Term σ J := ((l j).1,m)
  let s := pairLead l i j
  let p : Term σ I := (i,m - (l i).2)
  have hs : shift s.2 (l s.1) = t := Prod.ext rfl (tsub_add_cancel_of_le le_sup_right)
  have he : shift p.2 (l p.1) = t := Prod.ext hp (tsub_add_cancel_of_le le_sup_left)
  let c := coeff (l j).2 (g j (l j).1) / coeff (l i).2 (g i (l i).1)
  let X := basisTerm s (1 : K)
  let Y := basisTerm p c
  let x := matrix g X
  let y := matrix g Y
  have hx : Leads o x t := by
    unfold x X
    rw [matrix_basisTerm, ← hs]
    exact (hg _).shifted _ one_ne_zero
  have hy : Leads o y t := by
    unfold y Y
    rw [matrix_basisTerm, ← he]
    exact (hg _).shifted _ (div_ne_zero (hg j).1 (hg i).1)
  have h0 : coeff t.2 ((x-y) t.1) = 0 := by
    rw [Pi.sub_apply, coeff_sub, sub_eq_zero]
    conv_lhs => rw [← hs]
    conv_rhs => rw [← he]
    simp only [shift, x, y, X, Y, matrix_basisTerm, Pi.smul_apply, smul_eq_mul,
      coeff_monomial_mul, one_mul]
    exact (div_mul_cancel₀ _ (hg i).1).symm
  let a := Finsupp.weight w t.2 + b t.1
  have ha (r : Term σ I) (hr : shift r.2 (l r.1) = t) :
      Finsupp.weight w r.2 + shifts w b l r.1 = a := by
    unfold a
    rw [← hr]
    simp only [shift, shifts, map_add, add_assoc]
  have hw' (r : Term σ I) (hr : shift r.2 (l r.1) = t) (u : K) :
      Pure w b a (matrix g (basisTerm r u)) := by
    rw [matrix_basisTerm, ← ha r hr]
    exact (hw _).monomial _ _
  have lower : OnTerms (fun r => o.key r < o.key t) (x-y) := by
    intro r h
    apply lt_of_le_of_ne ((term_sub (t := r) h).elim (hx.2 r) (hy.2 r))
    exact fun h' => h ((o.inj h').symm ▸ h0)
  obtain ⟨v, hv, hvw, hvl⟩ := hb.divide hg hw a _ (x-y) ⟨X-Y,map_sub _ _ _⟩
    ((hw' s hs 1).sub (hw' p he c)) lower
  have hX : Leads (induced o l) X s := by
    refine ⟨by unfold X; rw [basisTerm_coeff]; exact one_ne_zero, ?_⟩
    intro r h
    rw [basisTerm_only (s := r) (t := s) h]
  refine ⟨X-Y-v, ?_, (hX.sub_lower ?_).sub_lower ?_, ?_⟩
  · rw [map_sub, map_sub, hv]
    exact sub_self _
  · intro r h
    rw [basisTerm_only (s := r) (t := p) h]
    simp only [induced, Prod.Lex.toLex_lt_toLex, he, hs]
    exact Or.inr ⟨trivial,hij⟩
  · intro r h
    simp only [induced, Prod.Lex.toLex_lt_toLex, hs]
    exact Or.inl (hvl r h)
  · change Pure w (shifts w b l) (Finsupp.weight w s.2 + shifts w b l s.1) _
    rw [ha s hs]
    refine Pure.sub (Pure.sub ?_ ?_) hvw
    · intro r h
      rw [basisTerm_only (s := r) (t := s) h]
      exact ha s hs
    · intro r h
      rw [basisTerm_only (s := r) (t := p) h]
      exact ha p he

end Gr36.Schreyer
