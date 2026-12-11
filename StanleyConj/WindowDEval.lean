import StanleyConj.WindowDSplit

/-!
# Values in a field: (D) and the connected case as identities of rational functions

A quotient `r : Ratio` has the value `r.eval x y` at `ε₁ = x`, `ε₂ = y` in a field `K`. When
`x, y` are linearly independent over `ℤ` (`Indep x y`; for example `ε₁, ε₂` in
`ℚ(ε₁, ε₂) = FractionRing (MvPolynomial (Fin 2) ℚ)`, `indep_X`), `r ≈ s` gives
`r.eval x y = s.eval x y` as soon as no denominator factor is `0`
(`Ratio.eval_eq_of_equiv`). The denominators of `E` and `F` have no factor `0`, so (D) (the
translation invariance of `E(T) F(T)`), the connected case and Proposition 65.2 hold as identities
of rational functions (`ef_translation_invariant_eval`, `windowE_connected_eval`,
`prop65_2_eval`). `eval_F` gives `F(T)` with the lower hooks `L` themselves, as in §65.1.

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026):
(D) in §65.3 and §65.6, the connected case `E(T_R)/E(T) = F(T)` at the end of §65.6, and
Proposition 65.2 in §65.7.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

section Eval

variable {K : Type*} [Field K]

/-- The value `a x + b y` of the linear form `v = (a, b)` at `ε₁ = x`, `ε₂ = y`. -/
def lf (x y : K) (v : LinForm) : K := (v.1 : K) * x + (v.2 : K) * y

lemma lf_neg (x y : K) (v : LinForm) : lf x y (-v) = -lf x y v := by
  simp only [lf, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

/-- The value of a quotient at `ε₁ = x`, `ε₂ = y`: the product of the values of the factors of
the numerator divided by the product of the values of the factors of the denominator. -/
def Ratio.eval (x y : K) (r : Ratio) : K :=
  (r.num.map (lf x y)).prod / (r.den.map (lf x y)).prod

/-- `x` and `y` are linearly independent over `ℤ`: only the zero linear form vanishes at
`ε₁ = x`, `ε₂ = y`. -/
def Indep (x y : K) : Prop := ∀ v : LinForm, lf x y v = 0 → v = 0

/-- The value of a product of quotients is the product of the values. -/
lemma Ratio.eval_mul (x y : K) (r s : Ratio) :
    (r * s).eval x y = r.eval x y * s.eval x y := by
  simp only [Ratio.eval, Ratio.num_mul, Ratio.den_mul, Multiset.map_add, Multiset.prod_add]
  rw [div_mul_div_comm]

/-- The value of the quotient `1` is `1`. -/
lemma Ratio.eval_one (x y : K) : (1 : Ratio).eval x y = 1 := by simp [Ratio.eval]

/-- The value of a finite product of quotients is the product of the values. -/
lemma Ratio.eval_prod {ι : Type*} (x y : K) (s : Finset ι) (f : ι → Ratio) :
    (∏ i ∈ s, f i).eval x y = ∏ i ∈ s, (f i).eval x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ratio.eval_one]
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha, Ratio.eval_mul, ih]

lemma prod_lf_ne_zero {x y : K} (hxy : Indep x y) {m : Multiset LinForm}
    (hm : (0 : LinForm) ∉ m) : (m.map (lf x y)).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  rw [Multiset.mem_map]
  rintro ⟨v, hv, h0⟩
  rw [hxy v h0] at hv
  exact hm hv

/-- `r ≈ s` gives equal values when no denominator factor is `0`. -/
theorem Ratio.eval_eq_of_equiv {x y : K} (hxy : Indep x y) {r s : Ratio}
    (hr : (0 : LinForm) ∉ r.den) (hs : (0 : LinForm) ∉ s.den) (h : r ≈ s) :
    r.eval x y = s.eval x y := by
  have h' := congrArg (fun m => (m.map (lf x y)).prod) (Ratio.equiv_def.1 h)
  simp only [Multiset.map_add, Multiset.prod_add] at h'
  rw [Ratio.eval, Ratio.eval, div_eq_div_iff (prod_lf_ne_zero hxy hr) (prod_lf_ne_zero hxy hs)]
  exact h'

/-- `F(T)` with the lower hooks `L` of §65.1 (the quotient `(-L_μ)/(-L_λ)` of the definition
is `L_μ/L_λ`). -/
theorem eval_F (x y : K) (μ lam : YoungDiagram) :
    (F μ lam).eval x y =
      (∏ b ∈ μ.cells.filter (fun b => b ∉ window μ lam ∧ b.1 ∈ rowsOf (skew μ lam)),
          lf x y (hookL μ b) / lf x y (hookL lam b)) *
        ∏ b ∈ μ.cells.filter (fun b => b ∉ window μ lam ∧ b.2 ∈ colsOf (skew μ lam)),
          lf x y (hookU μ b) / lf x y (hookU lam b) := by
  rw [F, Ratio.eval_mul, Ratio.eval_prod, Ratio.eval_prod]
  congr 1
  · apply prod_congr rfl
    intro b _
    simp [Ratio.eval, lf_neg, neg_div_neg_eq]
  · apply prod_congr rfl
    intro b _
    simp [Ratio.eval]

lemma zero_not_mem_den_mul {r s : Ratio} (hr : (0 : LinForm) ∉ r.den)
    (hs : (0 : LinForm) ∉ s.den) : (0 : LinForm) ∉ (r * s).den := by
  rw [Ratio.den_mul, Multiset.mem_add]; tauto

lemma zero_not_mem_den_prod {ι : Type*} (s : Finset ι) (f : ι → Ratio)
    (h : ∀ i ∈ s, (0 : LinForm) ∉ (f i).den) : (0 : LinForm) ∉ (∏ i ∈ s, f i).den := by
  rw [Ratio.den_prod, Multiset.mem_sum]
  rintro ⟨i, hi, h0⟩
  exact h i hi h0

lemma zero_not_mem_den_E (μ lam : YoungDiagram) : (0 : LinForm) ∉ (E μ lam).den := by
  apply zero_not_mem_den_prod
  intro s _
  simp [Ratio.lc, Multiset.mem_filter]

lemma zero_not_mem_den_F (μ lam : YoungDiagram) : (0 : LinForm) ∉ (F μ lam).den := by
  apply zero_not_mem_den_mul
  · apply zero_not_mem_den_prod
    intro b _
    simp only [Multiset.mem_singleton]
    intro h
    have := congrArg Prod.snd h
    simp [hookL] at this
    omega
  · apply zero_not_mem_den_prod
    intro b _
    simp only [Multiset.mem_singleton]
    intro h
    have := congrArg Prod.fst h
    simp [hookU] at this
    omega

lemma zero_not_mem_den_Gamma (μ lam : YoungDiagram) : (0 : LinForm) ∉ (Gamma μ lam).den :=
  zero_not_mem_den_mul (zero_not_mem_den_E μ lam) (zero_not_mem_den_F μ lam)

/-- **(D)** as an identity of rational functions: for `μ ≤ λ` and `μ' ≤ λ'` such that `λ'/μ'` is
a translate of `λ/μ`, `E(T) F(T) = E(T') F(T')` at every pair of `ℤ`-independent values of
`ε₁, ε₂`. -/
theorem ef_translation_invariant_eval {x y : K} (hxy : Indep x y)
    {μ lam μ' lam' : YoungDiagram} (hle : μ ≤ lam) (hle' : μ' ≤ lam')
    (ht : IsTranslate (skew μ lam) (skew μ' lam')) :
    (E μ lam).eval x y * (F μ lam).eval x y = (E μ' lam').eval x y * (F μ' lam').eval x y := by
  rw [← Ratio.eval_mul, ← Ratio.eval_mul]
  exact Ratio.eval_eq_of_equiv hxy (zero_not_mem_den_Gamma μ lam)
    (zero_not_mem_den_Gamma μ' lam') (ef_translation_invariant hle hle' ht)

/-- **The connected case** as an identity of rational functions: for `μ ≤ λ` with `λ/μ`
connected and `ℤ`-independent values `x, y` of `ε₁, ε₂`, `E(T_R)(x, y) = E(T)(x, y) F(T)(x, y)`,
where `T_R` is the windowed pair (`windowPair`). -/
theorem windowE_connected_eval {x y : K} (hxy : Indep x y) {μ lam : YoungDiagram}
    (hle : μ ≤ lam) (hS : IsConnected (skew μ lam)) :
    (E (windowPair μ lam).1 (windowPair μ lam).2).eval x y =
      (E μ lam).eval x y * (F μ lam).eval x y := by
  rw [← Ratio.eval_mul]
  exact Ratio.eval_eq_of_equiv hxy (zero_not_mem_den_E _ _) (zero_not_mem_den_Gamma μ lam)
    (windowE_connected hle hS)

lemma zero_not_mem_den_list_prod (l : List Ratio) (h : ∀ r ∈ l, (0 : LinForm) ∉ r.den) :
    (0 : LinForm) ∉ l.prod.den := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.prod_cons]
    exact zero_not_mem_den_mul (h r List.mem_cons_self)
      (ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')))

lemma zero_not_mem_den_Xpair (μ La Lb : YoungDiagram) : (0 : LinForm) ∉ (Xpair μ La Lb).den := by
  apply zero_not_mem_den_prod
  intro r hr
  apply zero_not_mem_den_prod
  intro c _
  simp only [Xfac, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [deg, eps1] at h1 h2
    by_cases hm : (r, c) ∈ μ
    · have := mem_iff_lt_colLen.1 hm; omega
    · have := mem_iff_lt_rowLen.not.1 hm; omega
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [deg, eps2] at h1 h2
    by_cases hm : (r, c) ∈ μ
    · have := mem_iff_lt_rowLen.1 hm; omega
    · have := mem_iff_lt_colLen.not.1 hm; omega

lemma zero_not_mem_den_pairX (μ : YoungDiagram) (Ls : List YoungDiagram) :
    (0 : LinForm) ∉ (pairX μ Ls).den := by
  induction Ls with
  | nil => simp [pairX]
  | cons L rest ih =>
    rw [pairX]
    apply zero_not_mem_den_mul _ ih
    apply zero_not_mem_den_list_prod
    intro r hr
    obtain ⟨L', _, rfl⟩ := List.mem_map.1 hr
    exact zero_not_mem_den_Xpair μ L L'

/-- **Proposition 65.2** as an identity of rational functions: for pieces `S_i = L_i/μ` (in the
order of the list) with `S_i` above and to the right of `S_j` for `i < j`, `λ = μ ⊔ L_1 ⊔ ⋯ ⊔ L_k`
and `ℤ`-independent values `x, y` of `ε₁, ε₂`,
`Γ(μ, λ)(x, y) = ∏_i Γ(μ, L_i)(x, y) · ∏_{i<j} X(S_i, S_j)(x, y)`. -/
theorem prop65_2_eval {x y : K} (hxy : Indep x y) (μ : YoungDiagram) (Ls : List YoungDiagram)
    (hle : ∀ L ∈ Ls, μ ≤ L) (hsep : Ls.Pairwise (fun L L' => Sep (skew μ L) (skew μ L'))) :
    (Gamma μ (supList μ Ls)).eval x y =
      (Ls.map (fun L => (Gamma μ L).eval x y)).prod * (pairX μ Ls).eval x y := by
  have hlist : ∀ l : List YoungDiagram,
      ((l.map (Gamma μ)).prod).eval x y = (l.map (fun L => (Gamma μ L).eval x y)).prod := by
    intro l
    induction l with
    | nil => simp [Ratio.eval_one]
    | cons L l ih => simp only [List.map_cons, List.prod_cons, Ratio.eval_mul, ih]
  rw [← hlist, ← Ratio.eval_mul]
  refine Ratio.eval_eq_of_equiv hxy (zero_not_mem_den_Gamma _ _) ?_ (prop65_2 μ Ls hle hsep)
  apply zero_not_mem_den_mul _ (zero_not_mem_den_pairX μ Ls)
  apply zero_not_mem_den_list_prod
  intro r hr
  obtain ⟨L, _, rfl⟩ := List.mem_map.1 hr
  exact zero_not_mem_den_Gamma μ L

end Eval

section Multiplicative

variable {K : Type*} [Field K]

/-- The multiplicative evaluation of a weight in the window formulas. -/
def kFactor (u v : K) (w : LinForm) : K := 1 - u ^ w.1 * v ^ w.2

/-- Evaluate the linear-factor multisets as products of `1 - e^w`. The weights retain their signs. -/
def Ratio.kEval (u v : K) (r : Ratio) : K :=
  (r.num.map (kFactor u v)).prod / (r.den.map (kFactor u v)).prod

/-- Multiplicative evaluation respects products of formal ratios. This identity uses
field division and does not require nonzero denominators. -/
lemma Ratio.kEval_mul (u v : K) (r s : Ratio) :
    (r * s).kEval u v = r.kEval u v * s.kEval u v := by
  simp only [Ratio.kEval, Ratio.num_mul, Ratio.den_mul, Multiset.map_add, Multiset.prod_add]
  rw [div_mul_div_comm]

/-- Equivalent formal ratios have equal multiplicative evaluations if both denominators
have only nonzero weights and the specialization sends those weights to nonzero Euler
factors. The hypothesis `h` ensures this for every nonzero weight. -/
lemma Ratio.kEval_eq_of_equiv {u v : K} (h : ∀ w : LinForm, w ≠ 0 → kFactor u v w ≠ 0)
    {r s : Ratio} (hr : (0 : LinForm) ∉ r.den) (hs : (0 : LinForm) ∉ s.den) (he : r ≈ s) :
    r.kEval u v = s.kEval u v := by
  have hn (m : Multiset LinForm) (hm : (0 : LinForm) ∉ m) :
      (m.map (kFactor u v)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hw
    obtain ⟨w, hw, hzero⟩ := Multiset.mem_map.mp hw
    exact h w (fun hw' => hm (hw' ▸ hw)) hzero
  have he' := congrArg (fun m => (m.map (kFactor u v)).prod) (Ratio.equiv_def.1 he)
  simp only [Multiset.map_add, Multiset.prod_add] at he'
  exact (div_eq_div_iff (hn _ hr) (hn _ hs)).2 he'

/-- The multiplicative version of (D), with the signed weights of `E` and `F`. -/
theorem ef_translation_invariant_kEval {u v : K}
    (h : ∀ w : LinForm, w ≠ 0 → kFactor u v w ≠ 0)
    {μ lam μ' lam' : YoungDiagram} (hle : μ ≤ lam) (hle' : μ' ≤ lam')
    (ht : IsTranslate (skew μ lam) (skew μ' lam')) :
    (E μ lam).kEval u v * (F μ lam).kEval u v =
      (E μ' lam').kEval u v * (F μ' lam').kEval u v := by
  rw [← Ratio.kEval_mul, ← Ratio.kEval_mul]
  exact Ratio.kEval_eq_of_equiv h (zero_not_mem_den_Gamma _ _) (zero_not_mem_den_Gamma _ _)
    (ef_translation_invariant hle hle' ht)

/-- The multiplicative window factor at a connected skew diagram. -/
theorem windowE_connected_kEval {u v : K}
    (h : ∀ w : LinForm, w ≠ 0 → kFactor u v w ≠ 0)
    {μ lam : YoungDiagram} (hle : μ ≤ lam) (hS : IsConnected (skew μ lam)) :
    (E (windowPair μ lam).1 (windowPair μ lam).2).kEval u v =
      (E μ lam).kEval u v * (F μ lam).kEval u v := by
  rw [← Ratio.kEval_mul]
  exact Ratio.kEval_eq_of_equiv h (zero_not_mem_den_E _ _) (zero_not_mem_den_Gamma _ _)
    (windowE_connected hle hS)

/-- The multiplicative version of Proposition 65.2, including the factors between pieces. -/
theorem prop65_2_kEval {u v : K} (h : ∀ w : LinForm, w ≠ 0 → kFactor u v w ≠ 0)
    (μ : YoungDiagram) (Ls : List YoungDiagram) (hle : ∀ L ∈ Ls, μ ≤ L)
    (hsep : Ls.Pairwise (fun L L' => Sep (skew μ L) (skew μ L'))) :
    (Gamma μ (supList μ Ls)).kEval u v =
      (Ls.map (fun L => (Gamma μ L).kEval u v)).prod * (pairX μ Ls).kEval u v := by
  have hlist : ∀ l : List YoungDiagram,
      ((l.map (Gamma μ)).prod).kEval u v = (l.map (fun L => (Gamma μ L).kEval u v)).prod := by
    intro l
    induction l with
    | nil => simp [Ratio.kEval]
    | cons L l ih => simp only [List.map_cons, List.prod_cons, Ratio.kEval_mul, ih]
  rw [← hlist, ← Ratio.kEval_mul]
  refine Ratio.kEval_eq_of_equiv h (zero_not_mem_den_Gamma _ _) ?_ (prop65_2 μ Ls hle hsep)
  apply zero_not_mem_den_mul _ (zero_not_mem_den_pairX μ Ls)
  apply zero_not_mem_den_list_prod
  intro r hr
  obtain ⟨L, _, rfl⟩ := List.mem_map.1 hr
  exact zero_not_mem_den_Gamma μ L

end Multiplicative

/-- `ε₁ = X₀` and `ε₂ = X₁` in `ℚ(ε₁, ε₂) = FractionRing (MvPolynomial (Fin 2) ℚ)` are
linearly independent over `ℤ`, so the `_eval` statements hold in `ℚ(ε₁, ε₂)`. -/
theorem indep_X :
    Indep (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.X 1)) := by
  intro v hv
  have h : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
      ((v.1 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0 +
        (v.2 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1) = 0 := by
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast]
    exact hv
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),
    ← map_intCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) v.1,
    ← map_intCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 2) ℚ) v.2] at h
  have h0 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    MvPolynomial.coeff_zero] at h0 h1
  have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
  simp [hne, hne.symm] at h0 h1
  exact Prod.ext h0 h1

end UnionCorr.Windowing
