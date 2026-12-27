import StanleyConj.HookRibbonScaled

/-!
# Order in the three scaled variables with the ratios left free

We work in the polynomial ring of (11) of
`notes/hook_family/scaled_dilation.md` at `93513a9`. The ideal generated
by `q-1,s-1,u-1` does not specialize any ratio. To disprove membership
in its next power it suffices to find a nonzero leading term along
`q=s=u=1+ε` at one tuple of ratio values.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters MvPolynomial Finset

variable {p : ℕ}

/-- Ideal of the locus `q=s=u=1` in the polynomial ring of the
equivariant coefficient, leaving the span and gap ratios independent. -/
def physicalIdeal (p : ℕ) : Ideal (MvPolynomial (Dir p) ℚ) :=
  Ideal.span {X .q - 1, X .s - 1, X .u - 1}

/-- The character is a polynomial of order exactly `d` in the three
physical differences. The two ideal tests are made before specializing
the equivariant variables. -/
def ExactOrder (d : ℕ) (G : Rat (Dir p)) : Prop :=
  ∃ f : MvPolynomial (Dir p) ℚ, algebraMap _ (Rat (Dir p)) f = G ∧
    f ∈ physicalIdeal p ^ d ∧ f ∉ physicalIdeal p ^ (d+1)

namespace Order

/-- The three physical coordinates follow the same line through one.
Each ratio is held at its prescribed value along the line. -/
def point (z : HookVar p → ℚ) : Dir p → Polynomial ℚ
  | .q | .s | .u => 1 + Polynomial.X
  | .ratio v => Polynomial.C (z v)

/-- Evaluation on the line, with `Polynomial.X` denoting `ε`. -/
def line (z : HookVar p → ℚ) : MvPolynomial (Dir p) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval (point z)

/-- Every element of the `d`th power vanishes to order at least `d`
on the line, for every choice of the ratios. -/
theorem line_dvd {d : ℕ} {f : MvPolynomial (Dir p) ℚ}
    (h : f ∈ physicalIdeal p ^ d) (z : HookVar p → ℚ) :
    Polynomial.X ^ d ∣ line z f := by
  have he : Ideal.map (line z) (physicalIdeal p) ≤ Ideal.span {Polynomial.X} := by
    rw [Ideal.map_le_iff_le_comap, physicalIdeal, Ideal.span_le]
    rintro _ (rfl | rfl | rfl) <;>
      simp [line, point]
  have hm := Ideal.mem_map_of_mem (line z) h
  rw [Ideal.map_pow] at hm
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact (pow_le_pow_left' he d) hm

/-- A positive leading coefficient in degree `d` on one line precludes
membership in the next power of the physical ideal. -/
theorem not_mem_succ {d : ℕ} {f : MvPolynomial (Dir p) ℚ} {z : HookVar p → ℚ}
    {g : Polynomial ℚ} (h : line z f = Polynomial.X ^ d * g)
    (hp : 0 < Polynomial.eval 0 g) : f ∉ physicalIdeal p ^ (d+1) := by
  intro hf
  obtain ⟨b,hb⟩ := line_dvd hf z
  rw [h, pow_succ, mul_assoc] at hb
  have he := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hb
  rw [he, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hp
  exact lt_irrefl _ hp

/-- Multiplying a family of ideal elements contributes one power of
the ideal for each factor. -/
theorem prod_mem {ι R : Type} [CommRing R] (J : Ideal R)
    (S : Finset ι) (f : ι → R) (h : ∀ i ∈ S, f i ∈ J) :
    ∏ i ∈ S, f i ∈ J ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact Ideal.mul_mem_mul (h i (mem_insert_self ..))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A physical monomial involves none of the ratio variables. -/
def Physical (w : Dir p →₀ ℕ) : Prop := ∀ v, w (.ratio v) = 0

/-- Every physical Euler factor vanishes modulo the three differences. -/
theorem factor_mem {w : Dir p →₀ ℕ} (hw : Physical w) :
    monomial w (1 : ℚ) - 1 ∈ physicalIdeal p := by
  let J := physicalIdeal p
  have hx (j : Dir p) (hj : j = .q ∨ j = .s ∨ j = .u) :
      Ideal.Quotient.mk J (X j) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.subset_span
    rcases hj with rfl|rfl|rfl <;> simp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one (Ideal.Quotient.mk (physicalIdeal p)), sub_eq_zero,
    ← prod_X_pow_eq_monomial]
  simp only [map_prod]
  refine prod_eq_one fun j hj => ?_
  rw [map_pow]
  cases j with
  | ratio v => simp [hw v]
  | q => rw [hx _ (.inl rfl), one_pow]
  | s => rw [hx _ (.inr (.inl rfl)), one_pow]
  | u => rw [hx _ (.inr (.inr rfl)), one_pow]

/-- On the diagonal line a physical monomial is one power of `1+ε`. -/
theorem physical_line {w : Dir p →₀ ℕ} (hw : Physical w) (z : HookVar p → ℚ) :
    line z (monomial w 1) = (1 + Polynomial.X) ^ (∑ j, w j) := by
  rw [line, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ => ?_
  cases j <;> simp [point, hw _]

/-- Factoring the difference of a positive power from one gives
a geometric sum with positive constant term. -/
theorem simple_power (n : ℕ) (hn : 0 < n) :
    ∃ g : Polynomial ℚ, (1 + Polynomial.X)^n - 1 = Polynomial.X * g ∧
      0 < Polynomial.eval 0 g := by
  refine ⟨∑ i ∈ range n, (1 + Polynomial.X)^i, ?_, ?_⟩
  · have he := geom_sum_mul (1 + Polynomial.X : Polynomial ℚ) n
    rw [add_sub_cancel_left, mul_comm] at he
    exact he.symm
  · simp [Polynomial.eval_finsetSum, hn]

/-- An oriented linear character gives a simple zero with positive
linear coefficient, equal to its total degree in `q,s,u`. -/
theorem simple_factor {w : Dir p →₀ ℕ} (hw : Physical w)
    (hne : w ≠ 0) (z : HookVar p → ℚ) :
    ∃ g : Polynomial ℚ, line z (monomial w 1 - 1) = Polynomial.X * g ∧
      0 < Polynomial.eval 0 g := by
  have hn : 0 < ∑ j, w j := by
    by_contra! h
    apply hne
    ext j
    have hl : w j ≤ ∑ t, w t := single_le_sum (f := fun j => w j)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact Nat.eq_zero_of_le_zero (hl.trans h)
  rw [map_sub, map_one (line z), physical_line hw]
  exact simple_power _ hn

/-- Constant term along the line. Working with a homomorphism lets us
evaluate each factor separately. -/
def atZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

/-- Evaluation of a monomial at `q=s=u=1` keeps only the ratio powers. -/
theorem constant_monomial (w : Dir p →₀ ℕ) (z : HookVar p → ℚ) :
    atZero (line z (monomial w 1)) = ∏ j, atZero (point z j) ^ w j := by
  rw [line, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  simp only [map_pow]

/-- No ratio is specialized below one in the test for sharpness. -/
theorem point_ge_one {z : HookVar p → ℚ} (hz : ∀ v, 1 < z v) (j : Dir p) :
    1 ≤ atZero (point z j) := by
  cases j <;> simp [point, atZero, (hz _).le]

/-- The monomial prefactor of every normalized interval is strictly
positive along the test at `ε=0`. -/
theorem constant_pos (w : Dir p →₀ ℕ) {z : HookVar p → ℚ} (hz : ∀ v, 1 < z v) :
    0 < atZero (line z (monomial w 1)) := by
  rw [constant_monomial]
  exact prod_pos fun j _ => pow_pos (lt_of_lt_of_le zero_lt_one (point_ge_one hz j)) _

/-- A matrix monomial using a ratio has value strictly larger than one
at the origin of the line, so its oriented difference stays positive. -/
theorem constant_gt_one {w : Dir p →₀ ℕ} (hw : ∃ v, 0 < w (.ratio v))
    {z : HookVar p → ℚ} (hz : ∀ v, 1 < z v) :
    1 < atZero (line z (monomial w 1)) := by
  rw [constant_monomial]
  have h := prod_lt_prod (s := (univ : Finset (Dir p))) (f := fun _ => (1 : ℚ))
    (g := fun j => atZero (point z j) ^ w j) (fun _ _ => zero_lt_one)
    (fun j _ => one_le_pow₀ (point_ge_one hz j)) (by
      obtain ⟨v,hv⟩ := hw
      exact ⟨.ratio v, mem_univ _, one_lt_pow₀ (by simp [atZero, point, hz v]) hv.ne'⟩)
  simpa using h

end Order
end SymFun.HookRibbon.Scaled
