import StanleyConj.Case2Data
import Mathlib.Data.Sym.Sym2

/-!
# The triple CASE2: the quadratic forms at points with two nonzero coordinates, and the images of
the forms under the eight generators

For the triple CASE2 `((3,2,1), (2,2); (4,3,2,1))`, this file proves two finite facts about the
ideal `case2Ideal` of the 67 quadratic forms of `Case2Data.lean`. A point with exactly two nonzero
coordinates is a zero of the ideal exactly when the subsets of the two coordinates differ in two
elements (`case2_pairPoint`). Each of the eight generators of the data maps the ideal into itself
(`genSubst_map_le`). Both are used in `Case2Weyl.lean`.

**Sources.**
* `positivity_notes.md` (`stanley/hidden_structure_2/`, main checkout), 58.10 of 9 December 2026
  (computed, not refereed).
* `geometric_weyl_group_lean_brief.md` (9 December 2026), "Route for monSymm ⊆ group" step 1 and
  "Data for group ⊆ monSymm", called the brief in this file. It is in `stanley/hidden_structure_2/`
  of the worktree `blissful-wu-bcf352` of the repository, not in the main checkout.
* The results are ours and unpublished.

* Quadratic forms given by lists of terms (`qpoly`, `Case2Defs.lean`): `qc L x y`, the coefficient
  of `X x · X y` in `qpoly L` for `x ≠ y`, read off the list; `qcheck L`, the test that every
  monomial of the list has total coefficient `0`. `qpoly_eq_zero_of_qcheck`: if the test passes,
  `qpoly L = 0`. `aeval_qpoly`: the substitution `X m ↦ c m · X (e m)` on `qpoly L`.
* `pairPt m m' a a'`, the point with the values `a`, `a'` at `m ≠ m'` and `0` elsewhere, and
  `eval_qpoly_pairPt`: the value there of a form without squares is `a · a' · qc L m m'`.
* `case2_qc_iff`: for `m ≠ m'`, the monomial `X m · X m'` occurs in none of the 67 forms exactly
  when `case2Dist m m' = 2` (the 240 free pairs of the brief). Checked by `decide`: no form has a
  term on a pair at distance `2`, and for every other pair the witness form of the data has a
  nonzero coefficient.
* `genSubst_form_mem`: each of the eight generators maps every form to its combination of forms
  given in the data (checked by `decide` through `qcheck`), hence into `case2Ideal`.
-/

open MvPolynomial symmDiff

namespace UnionCorr

namespace Case2

section QPoly

variable {σ : Type*}

/-- The form of the empty list of terms is `0`. -/
theorem qpoly_nil : qpoly ([] : List (QTerm σ)) = 0 := by
  simp [qpoly]

/-- The form of the list `t :: L` is `c · X a · X b + qpoly L` for the term `t = (c, a, b)`. -/
theorem qpoly_cons (t : QTerm σ) (L : List (QTerm σ)) :
    qpoly (t :: L) = C (t.1 : ℂ) * X t.2.1 * X t.2.2 + qpoly L := by
  simp [qpoly]

/-- The form of a concatenation of two lists of terms is the sum of their forms. -/
theorem qpoly_append (L L' : List (QTerm σ)) : qpoly (L ++ L') = qpoly L + qpoly L' := by
  simp [qpoly]

theorem qpoly_filter (p : QTerm σ → Bool) (L : List (QTerm σ)) :
    qpoly L = qpoly (L.filter p) + qpoly (L.filter fun t => !p t) := by
  induction L with
  | nil => simp [qpoly]
  | cons t L ih =>
    by_cases h : p t = true
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h]), qpoly_cons,
        qpoly_cons, ih, add_assoc]
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h), qpoly_cons,
        qpoly_cons, ih, add_left_comm]

theorem qpoly_neg (L : List (QTerm σ)) :
    qpoly (L.map fun t => (-t.1, t.2)) = -qpoly L := by
  induction L with
  | nil => simp [qpoly]
  | cons t L ih =>
    rw [List.map_cons, qpoly_cons, qpoly_cons, ih]
    push_cast
    rw [map_neg]
    ring

theorem qpoly_scale (n : ℤ) (L : List (QTerm σ)) :
    qpoly (L.map fun t => (n * t.1, t.2)) = C (n : ℂ) * qpoly L := by
  induction L with
  | nil => simp [qpoly]
  | cons t L ih =>
    rw [List.map_cons, qpoly_cons, qpoly_cons, ih]
    push_cast
    rw [C_mul]
    ring

/-- **The substitution `X m ↦ c m · X (e m)` on a form given by a list.** -/
theorem aeval_qpoly (e : σ → σ) (c : σ → ℤ) (L : List (QTerm σ)) :
    aeval (fun m => C ((c m : ℤ) : ℂ) * X (e m)) (qpoly L) =
      qpoly (L.map fun t => (t.1 * c t.2.1 * c t.2.2, e t.2.1, e t.2.2)) := by
  induction L with
  | nil => simp [qpoly]
  | cons t L ih =>
    rw [List.map_cons, qpoly_cons, qpoly_cons, map_add, ih]
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq]
    push_cast
    simp only [C_mul]
    ring

variable [DecidableEq σ]

/-- The term `t` is a term of the monomial `X x · X y`. -/
def qmatch (x y : σ) (t : QTerm σ) : Bool :=
  decide ((t.2.1 = x ∧ t.2.2 = y) ∨ (t.2.1 = y ∧ t.2.2 = x))

/-- The sum of the coefficients of the terms of `L` on the monomial `X x · X y`. -/
def qc (L : List (QTerm σ)) (x y : σ) : ℤ :=
  ((L.filter (qmatch x y)).map Prod.fst).sum

/-- Every monomial of `L` has total coefficient `0`. -/
def qcheck (L : List (QTerm σ)) : Bool :=
  L.all fun t => qc L t.2.1 t.2.2 == 0

theorem qmatch_iff {x y : σ} {t : QTerm σ} :
    qmatch x y t = true ↔ s(t.2.1, t.2.2) = s(x, y) := by
  rw [qmatch, decide_eq_true_iff, Sym2.eq_iff]

theorem qmatch_self (t : QTerm σ) : qmatch t.2.1 t.2.2 t = true :=
  qmatch_iff.2 rfl

theorem qc_cons (t : QTerm σ) (L : List (QTerm σ)) (x y : σ) :
    qc (t :: L) x y = (if qmatch x y t = true then t.1 else 0) + qc L x y := by
  rw [qc, qc]
  by_cases h : qmatch x y t = true
  · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, if_pos h]
  · rw [List.filter_cons_of_neg h, if_neg h, zero_add]

theorem X_mul_X_of_qmatch {a b : σ} {t : QTerm σ} (h : qmatch a b t = true) :
    (X t.2.1 * X t.2.2 : MvPolynomial σ ℂ) = X a * X b := by
  rw [qmatch, decide_eq_true_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

theorem qpoly_of_forall_qmatch (a b : σ) (L : List (QTerm σ))
    (h : ∀ t ∈ L, qmatch a b t = true) :
    qpoly L = C ((((L.map Prod.fst).sum : ℤ)) : ℂ) * (X a * X b) := by
  induction L with
  | nil => simp [qpoly]
  | cons t L ih =>
    rw [qpoly_cons, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), mul_assoc,
      X_mul_X_of_qmatch (h t List.mem_cons_self), List.map_cons, List.sum_cons]
    push_cast
    rw [C_add]
    ring

/-- **The test `qcheck` is sound**: if every monomial of `L` has total coefficient `0`, then
`qpoly L = 0`. -/
theorem qpoly_eq_zero_of_qcheck (L : List (QTerm σ)) (h : qcheck L = true) : qpoly L = 0 := by
  induction hL : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  match L with
  | [] => exact qpoly_nil
  | t :: L' =>
    rw [qpoly_filter (qmatch t.2.1 t.2.2)]
    have hall := List.all_eq_true.1 h
    have h1 : qpoly ((t :: L').filter (qmatch t.2.1 t.2.2)) = 0 := by
      rw [qpoly_of_forall_qmatch t.2.1 t.2.2 _ (fun u hu => (List.mem_filter.1 hu).2)]
      have h0 := hall t List.mem_cons_self
      rw [beq_iff_eq] at h0
      rw [qc] at h0
      rw [h0]
      simp
    have h2 : qpoly ((t :: L').filter fun u => !qmatch t.2.1 t.2.2 u) = 0 := by
      refine ih _ ?_ _ ?_ rfl
      · rw [← hL, List.filter_cons_of_neg (by simp [qmatch_self]), List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · apply List.all_eq_true.2
        intro u hu
        rw [List.mem_filter] at hu
        have hu0 := hall u hu.1
        rw [beq_iff_eq] at hu0 ⊢
        rw [qc] at hu0
        rw [qc, List.filter_filter, ← hu0]
        congr 2
        apply List.filter_congr
        intro v _
        by_cases hv : qmatch u.2.1 u.2.2 v = true
        · rw [hv, Bool.true_and]
          have hut : qmatch t.2.1 t.2.2 u = false := by simpa using hu.2
          by_contra hne
          have hvt : qmatch t.2.1 t.2.2 v = true := by simpa using hne
          rw [qmatch_iff] at hv hvt
          have : qmatch t.2.1 t.2.2 u = true := qmatch_iff.2 (hv.symm.trans hvt)
          rw [this] at hut
          exact Bool.noConfusion hut
        · simp [hv]
    rw [h1, h2, add_zero]

/-- Two lists give the same form when the test passes on the first minus the second. -/
theorem qpoly_eq_of_qcheck (L L' : List (QTerm σ))
    (h : qcheck (L ++ L'.map fun t => (-t.1, t.2)) = true) : qpoly L = qpoly L' := by
  have := qpoly_eq_zero_of_qcheck _ h
  rw [qpoly_append, qpoly_neg] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

/-- **The point with two nonzero coordinates**: the values `a`, `a'` at `m`, `m'` and `0`
elsewhere. -/
def pairPt (m m' : σ) (a a' : ℂ) : σ → ℂ :=
  fun k => if k = m then a else if k = m' then a' else 0

/-- **A form without squares at a point with two nonzero coordinates**: its value there is
`a · a' · qc L m m'`. -/
theorem eval_qpoly_pairPt {m m' : σ} (hmm : m ≠ m') (a a' : ℂ) (L : List (QTerm σ))
    (hL : ∀ t ∈ L, t.2.1 ≠ t.2.2) :
    eval (pairPt m m' a a') (qpoly L) = a * a' * (qc L m m' : ℂ) := by
  induction L with
  | nil => simp [qpoly, qc]
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    rw [qpoly_cons, map_add, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
    simp only [map_mul, eval_C, eval_X]
    rw [qc_cons]
    by_cases hq : qmatch m m' t = true
    · rw [if_pos hq]
      rw [qmatch, decide_eq_true_iff] at hq
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [pairPt, h1, h2, if_true, if_neg hmm.symm]
        push_cast
        ring
      · simp only [pairPt, h1, h2, if_true, if_neg hmm.symm]
        push_cast
        ring
    · rw [if_neg hq, zero_add]
      have h0 : pairPt m m' a a' t.2.1 * pairPt m m' a a' t.2.2 = 0 := by
        rw [qmatch, decide_eq_true_iff] at hq
        simp only [pairPt]
        by_cases h1 : t.2.1 = m <;> by_cases h2 : t.2.1 = m' <;> by_cases h3 : t.2.2 = m <;>
          by_cases h4 : t.2.2 = m' <;> simp_all
      rw [mul_assoc, h0, mul_zero, zero_add]

end QPoly

/-! ## The ideal of the 67 forms -/

/-- A point is a zero of `case2Ideal` exactly when it is a zero of the 67 forms. -/
theorem zero_case2Ideal_iff (z : Case2Coord → ℂ) :
    (∀ f ∈ case2Ideal, eval z f = 0) ↔ ∀ k, eval z (case2Form k) = 0 := by
  constructor
  · intro h k
    exact h _ (Ideal.subset_span ⟨k, rfl⟩)
  · intro h f hf
    have hle : case2Ideal ≤ RingHom.ker (eval z) := by
      apply Ideal.span_le.2
      rintro _ ⟨k, rfl⟩
      exact h k
    exact hle hf

set_option maxRecDepth 100000 in
/-- No form has a square term. -/
theorem case2Terms_noSq : ∀ k : Fin 67, ∀ t ∈ case2Terms k, t.2.1 ≠ t.2.2 := by
  decide

set_option maxRecDepth 100000 in
/-- No form has a term on a pair of coordinates at distance `2`. -/
theorem case2Terms_dist : ∀ k : Fin 67, ∀ t ∈ case2Terms k, case2Dist t.2.1 t.2.2 ≠ 2 := by
  decide

set_option maxRecDepth 100000 in
/-- For `m ≠ m'` at distance other than `2`, the witness form has a nonzero coefficient on
`X m · X m'`. -/
theorem case2Wit_spec : ∀ m m' : Case2Coord, m ≠ m' → case2Dist m m' ≠ 2 →
    qc (case2Terms (case2Wit m m')) m m' ≠ 0 := by
  decide

/-- **The free pairs** (`geometric_weyl_group_lean_brief.md`, "Route for monSymm ⊆ group", step 1):
for `m ≠ m'`, the monomial `X m · X m'` occurs in
none of the 67 forms exactly when the subsets of `m` and `m'` differ in exactly two elements. -/
theorem case2_qc_iff {m m' : Case2Coord} (hmm : m ≠ m') :
    (∀ k, qc (case2Terms k) m m' = 0) ↔ case2Dist m m' = 2 := by
  constructor
  · intro h
    by_contra hd
    exact case2Wit_spec m m' hmm hd (h _)
  · intro hd k
    rw [qc]
    have : (case2Terms k).filter (qmatch m m') = [] := by
      apply List.filter_eq_nil_iff.2
      intro t ht hq
      rw [qmatch, decide_eq_true_iff] at hq
      apply case2Terms_dist k t ht
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hd]
      · rw [h1, h2, case2Dist_comm, hd]
    rw [this]
    rfl

/-- **The pair points of `case2Ideal`**: for `m ≠ m'` and `a, a' ≠ 0`, the point with the values
`a`, `a'` at `m`, `m'` and `0` elsewhere is a zero of `case2Ideal` exactly when the subsets of `m`
and `m'` differ in exactly two elements. -/
theorem case2_pairPoint {m m' : Case2Coord} (hmm : m ≠ m') {a a' : ℂ} (ha : a ≠ 0)
    (ha' : a' ≠ 0) :
    (∀ f ∈ case2Ideal, eval (pairPt m m' a a') f = 0) ↔ case2Dist m m' = 2 := by
  rw [zero_case2Ideal_iff, ← case2_qc_iff hmm]
  apply forall_congr'
  intro k
  rw [case2Form, eval_qpoly_pairPt hmm a a' _ (case2Terms_noSq k)]
  constructor
  · intro h
    have := mul_ne_zero ha ha'
    exact_mod_cast (mul_eq_zero.1 h).resolve_left this
  · intro h
    rw [h]
    simp

/-! ## The eight generators -/

/-- The terms of the image of form `k` under the substitution of generator `g`. -/
def genTerms (g : Fin 8) (k : Fin 67) : List (QTerm Case2Coord) :=
  (case2Terms k).map fun t => (t.1 * case2GenSign g t.2.1 * case2GenSign g t.2.2,
    case2GenFun g t.2.1, case2GenFun g t.2.2)

/-- The terms of the combination `Σ n · case2Form j` of a list of pairs `(n, j)`. -/
def comboTerms (l : List (ℤ × Fin 67)) : List (QTerm Case2Coord) :=
  l.flatMap fun p => (case2Terms p.2).map fun t => (p.1 * t.1, t.2)

/-- The image of form `k` under generator `g` minus its combination of forms has no monomial with
nonzero total coefficient. -/
def genCheck (g : Fin 8) (k : Fin 67) : Bool :=
  qcheck (genTerms g k ++ (comboTerms (case2GenImg g k)).map fun t => (-t.1, t.2))

set_option maxRecDepth 100000 in
theorem genCheck_all : ∀ g : Fin 8, ∀ k : Fin 67, genCheck g k = true := by
  decide

theorem comboTerms_mem (l : List (ℤ × Fin 67)) : qpoly (comboTerms l) ∈ case2Ideal := by
  induction l with
  | nil => simp [comboTerms, qpoly_nil]
  | cons p l ih =>
    rw [comboTerms, List.flatMap_cons, qpoly_append, qpoly_scale]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p.2, rfl⟩)) ih

/-- **The substitution of generator `g`**: `X m ↦ case2GenSign g m · X (case2GenFun g m)`. -/
noncomputable def genSubst (g : Fin 8) : MvPolynomial Case2Coord ℂ →ₐ[ℂ] MvPolynomial Case2Coord ℂ :=
  aeval fun m => C ((case2GenSign g m : ℤ) : ℂ) * X (case2GenFun g m)

/-- **Each generator maps every form into the ideal**: it maps form `k` to the combination
`case2GenImg g k` of forms. -/
theorem genSubst_form_mem (g : Fin 8) (k : Fin 67) : genSubst g (case2Form k) ∈ case2Ideal := by
  rw [genSubst, case2Form, aeval_qpoly]
  rw [show qpoly ((case2Terms k).map fun t => (t.1 * case2GenSign g t.2.1 * case2GenSign g t.2.2,
      case2GenFun g t.2.1, case2GenFun g t.2.2)) = qpoly (genTerms g k) from rfl,
    qpoly_eq_of_qcheck _ (comboTerms (case2GenImg g k)) (genCheck_all g k)]
  exact comboTerms_mem _

/-- The substitution of each of the eight generators maps `case2Ideal` into itself. -/
theorem genSubst_map_le (g : Fin 8) : case2Ideal.map (genSubst g) ≤ case2Ideal := by
  rw [case2Ideal, Ideal.map_span]
  apply Ideal.span_le.2
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact genSubst_form_mem g k

set_option maxRecDepth 100000 in
/-- Every sign `case2GenSign g m` of the eight generators is nonzero. -/
theorem case2GenSign_ne_zero : ∀ (g : Fin 8) (m : Case2Coord), case2GenSign g m ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
/-- The coordinate permutation of generator `g` is `S ↦ s(S) ∆ J` with `(s, J)` the pair of the
data. -/
theorem case2GenFun_spec : ∀ (g : Fin 8) (m : Case2Coord),
    case2Set (case2GenFun g m) = (case2Set m).image (case2GenS g) ∆ case2GenJ g := by
  decide

set_option maxRecDepth 100000 in
/-- The subset `case2GenJ g` of `Fin 6` of each of the eight generators has even size. -/
theorem case2GenJ_even : ∀ g : Fin 8, Even (case2GenJ g).card := by
  decide

end Case2

end UnionCorr
