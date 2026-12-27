import StanleyConj.MacdonaldColumnRemoval
import StanleyConj.MacSkewDuality

/-!
# The scalar coefficient after removing the output column

Our note `column_lowering.md`, 16 December 2026, §2, Theorem 2, first
equality of (6).

The sum in the alphabet field has a finite monic expansion with scalar
value G_T for every triple. Thus whenever all the prescribed values are
given, their sum is G_T. This argument does not require the length bounds
on the individual terms or any hypothesis on the geometry.
-/

noncomputable section
open MvPolynomial Finset YoungDiagram MacCongruence
namespace SymFun.ColumnSplit

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

variable {F G : Localized lam.length} {v w : QQt}

/-- The empty expansion has scalar value zero. -/
theorem HasValue.zero : HasValue P lam 0 0 :=
  ⟨0,by rw [map_zero,map_zero],by rw [map_zero,macForm_zero_left]⟩

/-- The diagonal scalar product is additive in the first argument. -/
theorem form_add (x y g : SymFun QQt) :
    macForm macQ macT (x+y) g = macForm macQ macT x g + macForm macQ macT y g := by
  unfold macForm
  rw [diagForm_comm,diagForm_add_right,diagForm_comm,diagForm_comm _ g y]

/-- Addition of finite expansions adds their scalar values. -/
theorem HasValue.add (h : HasValue P lam F v) (g : HasValue P lam G w) :
    HasValue P lam (F+G) (v+w) := by
  obtain ⟨c,rfl,rfl⟩ := h
  obtain ⟨d,rfl,rfl⟩ := g
  exact ⟨c+d, by rw [map_add,map_add], by rw [map_add,form_add]⟩

/-- Multiplying an alphabet expression by a parameter scalar multiplies
its scalar value by the same element of the plane field. -/
theorem HasValue.smul (h : HasValue P lam F v) (c : QQt) :
    HasValue P lam (scalar lam.length c * F) (c*v) := by
  obtain ⟨d,rfl,rfl⟩ := h
  refine ⟨c • d,?_,by rw [map_smul,macForm_smul_left]⟩
  rw [map_smul,smul_eq_C_mul,map_mul]
  rfl

/-- Subtract two finite monic expansions with specified stable values. -/
theorem HasValue.sub {F G : Localized lam.length} {v w : QQt}
    (h : HasValue P lam F v) (g : HasValue P lam G w) : HasValue P lam (F-G) (v-w) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using h.add (g.smul (-1))

/-- The functional is additive on any finite collection of given
expansions. It requires no choice of a basis of the fraction field. -/
theorem HasValue.sum {ι : Type*} (s : Finset ι)
    {f : ι → Localized lam.length} {a : ι → QQt}
    (h : ∀ i ∈ s, HasValue P lam (f i) (a i)) :
    HasValue P lam (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasValue.zero (P := P) (lam := lam))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Each integral form that fits in the output alphabet gives a
one-term expansion. -/
theorem value_integral (h : μ.length ≤ lam.length) :
    HasValue P lam (algebraMap (Alphabet lam.length) (Localized lam.length)
        (toPoly lam.length (macJ macQ macT P μ)))
      (macForm macQ macT (macJ macQ macT P μ) (macJ macQ macT P (shortened lam))) := by
  refine ⟨Finsupp.single ⟨μ,h⟩ (macC macQ macT μ),?_,?_⟩
  · rw [Finsupp.linearCombination_single,macJ,map_smul (toPoly lam.length)]
  · rw [Finsupp.linearCombination_single]
    rfl

/-- Lowering followed by the shortened functional has the value of
the original scalar product on every integral basis vector. Short and
tall diagrams vanish for different reasons. At full height, deleting a
column is injective and the norm quotient restores the original norm. -/
theorem value_lower_integral (hp : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) :
    HasValue P lam (lower univ (toPoly lam.length (macJ macQ macT P μ)))
      (macForm macQ macT (macJ macQ macT P μ) (macJ macQ macT P lam)) := by
  rcases lt_trichotomy μ.length lam.length with hs | he | ht
  · rw [lower_integral_zero hp hs, macJ_orthogonal hp (by rintro rfl; omega)]
    exact HasValue.zero
  · rw [lower_integral hp he]
    have hv := (value_integral (P := P) ((shortened_length μ).trans he.le)).smul
      (macNorm macQ macT μ / macNorm macQ macT (shortened μ))
    by_cases h : μ = lam
    · subst μ
      have hn := macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula
        macdonald1995_vi_eq_6_19_norm_formula_holds hp
      rw [hn,div_mul_cancel₀ _ (macNorm_ne_zero _)] at hv
      rw [hn]
      exact hv
    have hne : shortened μ ≠ shortened lam := fun hh => h (shortened_injective he hh)
    rw [macJ_orthogonal hp hne,mul_zero] at hv
    rw [macJ_orthogonal hp h]
    exact hv
  · rw [macJ_orthogonal hp (by rintro rfl; omega)]
    have hz : toPoly lam.length (macJ macQ macT P μ) = 0 := by
      rw [macJ,map_smul,macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp ht,smul_zero]
    rw [hz,show lower (univ : Finset (Fin lam.length)) 0 = 0 by simp [lower]]
    exact HasValue.zero

/-- Formula (8) and orthogonality identify the scalar after lowering
any stable symmetric function, without a homogeneity restriction. -/
theorem value_lower (hp : IsMacdonaldP macQ macT P) (f : SymFun QQt) (lam : YoungDiagram) :
    HasValue P lam (lower univ (toPoly lam.length f))
      (macForm macQ macT f (macJ macQ macT P lam)) := by
  induction macJ_span hp (show f ∈ (⊤ : Submodule QQt (SymFun QQt)) from trivial)
     using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ,rfl⟩ := hx
    exact value_lower_integral hp μ lam
  | zero =>
    rw [map_zero,macForm_zero_left,show lower (univ : Finset (Fin lam.length)) 0 = 0 by
      simp [lower]]
    exact HasValue.zero
  | add x y _ _ hx hy =>
    rw [map_add,lower_add,form_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [map_smul,lower_smul,macForm_smul_left]
    exact hx.smul c

/-- The entire sum in (5) always has a finite expansion. Its value
is the Macdonald coefficient, including at empty or unmatched shapes. -/
theorem value_sum_split (hp : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) :
    HasValue P lam (∑ j ∈ range (lam.length+1), split
        (toPoly lam.length (macJ macQ macT P μ)) (toPoly lam.length (macJ macQ macT P ν)) j)
      (macPair macQ macT P μ ν lam) := by
  rw [sum_split,← map_mul]
  exact value_lower hp _ lam

/-- The first equality in (6) for any prescribed values in the sense of
(5). Existence of the individual expansions is supplied by the hypothesis.
No positivity or geometric specialization is used. -/
theorem sum_coefficients (hp : IsMacdonaldP macQ macT P) {a : ℕ → QQt}
    (h : ∀ j ∈ range (lam.length+1), IsCoefficient P μ ν lam j (a j)) :
    ∑ j ∈ range (lam.length+1), a j = macPair macQ macT P μ ν lam := by
  apply HasValue.unique hp _ (value_sum_split hp μ ν lam)
  exact HasValue.sum _ h

end SymFun.ColumnSplit
