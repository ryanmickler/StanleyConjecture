import StanleyConj.MacdonaldColumnCrossing

/-!
# The finite product rule for first-column assignments

Our note `column_lowering.md`, 16 December 2026, §1, Theorem 1, (1)–(2).

The operator is evaluated on an arbitrary table of shifted values in
the alphabet field. For the product we specify both tables independently.
This avoids acting on a localization with a partially defined substitution.
In the polynomial application the table consists of the actual q-shifts.
-/

noncomputable section
namespace SymFun.ColumnSplit
open Finset MvPolynomial

variable {n : ℕ}

/-- Crossing factors multiply on disjoint unions of the first block. -/
theorem crossing_left {I J : Finset (Fin n)} (h : Disjoint I J) (H : Finset (Fin n)) :
    crossing (I ∪ J) H = crossing I H * crossing J H := by
  rw [crossing,crossing,crossing,prod_union h]

/-- Crossing factors multiply on disjoint unions of the second block. -/
theorem crossing_right (H : Finset (Fin n)) {I J : Finset (Fin n)} (h : Disjoint I J) :
    crossing H (I ∪ J) = crossing H I * crossing H J := by
  simp only [crossing, prod_union h, prod_mul_distrib]

/-- For disjoint J and K in B, replace J by A = J ∪ K. The overlap
calculation will then sum over K inside each fixed A. -/
theorem sum_over_union {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (B : Finset ι) (f : Finset ι → Finset ι → M) :
    ∑ J ∈ B.powerset, ∑ K ∈ (B \ J).powerset, f J K =
      ∑ A ∈ B.powerset, ∑ K ∈ A.powerset, f (A \ K) K := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 ∪ p.2, p.2⟩) (fun p _ => ⟨p.1 \ p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,K⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    grind
  · rintro ⟨A,K⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    grind
  · rintro ⟨J,K⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have he : (J ∪ K) \ K = J := by grind
    simp [he]
  · rintro ⟨A,K⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [sdiff_union_of_subset h.2]
  · rintro ⟨J,K⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have he : (J ∪ K) \ K = J := by grind
    simp [he]

/-- A table f records the values after shifting each subset. This
is the operator D_B(v) in the sign convention of the product rule. -/
def difference (v : Localized n) (B : Finset (Fin n))
    (f : Finset (Fin n) → Localized n) : Localized n :=
  ∑ I ∈ B.powerset, (-v)^I.card * scalar n macT ^ (I.card.choose 2) *
    crossing I (B \ I) * f I

/-- Separate the part involving C from the crossings involving K.
Here K is shifted on the first input alone and C on both inputs. -/
private theorem crossing_inner {A C K : Finset (Fin n)} (hc : C ⊆ A) (hk : K ⊆ A \ C) :
    crossing (A \ K) K * crossing C ((A \ K) \ C) =
      crossing C (A \ C) * crossing ((A \ C) \ K) K := by
  have ha : crossing (A \ K) K = crossing C K * crossing ((A \ C) \ K) K := by
    rw [← crossing_left (by rw [Finset.disjoint_left]; grind : Disjoint C ((A \ C) \ K)),
      show C ∪ ((A \ C) \ K) = A \ K by grind]
  have hb : crossing C (A \ C) = crossing C K * crossing C ((A \ K) \ C) := by
    rw [← crossing_right _ (by rw [Finset.disjoint_left]; grind : Disjoint K ((A \ K) \ C)),
      show K ∪ ((A \ K) \ C) = A \ C by grind]
  rw [ha,hb]
  ac_rfl

/-- Invert the sum over the intermediate subsets. For a fixed final
shift C only the diagonal C=A contributes by `crossing_cancel`. -/
theorem difference_inversion (w : Localized n) (A : Finset (Fin n))
    (g : Finset (Fin n) → Localized n) :
    ∑ K ∈ A.powerset, (-1 : Localized n)^K.card * scalar n macT ^ (K.card.choose 2) *
        crossing (A \ K) K * difference w (A \ K) g =
      (-w)^A.card * scalar n macT ^ (A.card.choose 2) * g A := by
  simp only [difference, mul_sum]
  rw [sum_comm' (t' := A.powerset) (s' := fun C => (A \ C).powerset) (by
    intro K C; simp only [mem_powerset]; grind)]
  have hblock : ∀ C ∈ A.powerset,
      (∑ K ∈ (A \ C).powerset, (-1 : Localized n)^K.card * scalar n macT ^ (K.card.choose 2) *
        crossing (A \ K) K * ((-w)^C.card * scalar n macT ^ (C.card.choose 2) *
          crossing C ((A \ K) \ C) * g C)) =
      (-w)^C.card * scalar n macT ^ (C.card.choose 2) * crossing C (A \ C) * g C *
        (if A \ C = ∅ then 1 else 0) := by
    intro C hc
    rw [← crossing_cancel, mul_sum]
    refine sum_congr rfl fun K hk => ?_
    have he := crossing_inner (mem_powerset.mp hc) (mem_powerset.mp hk)
    linear_combination (-1 : Localized n)^K.card * scalar n macT ^ (K.card.choose 2) *
      (-w)^C.card * scalar n macT ^ (C.card.choose 2) * g C * he
  rw [sum_congr rfl hblock, sum_eq_single A]
  · simp [crossing]
  · intro C hc hne
    have : A \ C ≠ ∅ := fun h => hne (Subset.antisymm (mem_powerset.mp hc)
      (sdiff_eq_empty_iff_subset.mp h))
    simp [this]
  · simp

/-- The outer crossing factors for A = J ∪ K decompose into the
external cut and the cut inside A. -/
private theorem crossing_outer {B A K : Finset (Fin n)} (ha : A ⊆ B) (hk : K ⊆ A) :
    crossing (A \ K) (B \ (A \ K)) * crossing K ((B \ (A \ K)) \ K) =
      crossing A (B \ A) * crossing (A \ K) K := by
  have he : crossing A (B \ A) = crossing (A \ K) (B \ A) * crossing K (B \ A) := by
    rw [← crossing_left disjoint_sdiff_self_left, sdiff_union_of_subset hk]
  rw [he, show (B \ (A \ K)) \ K = B \ A by grind,
    show B \ (A \ K) = K ∪ (B \ A) by grind, crossing_right _ (by rw [Finset.disjoint_left]; grind)]
  ac_rfl

/-- The two-parameter product rule (1) in the shifted values. For
polynomial inputs f and g, F and G are their q-shifts. For functions
defined at all shifted points, the formula uses only the given values.
No symmetry of the inputs or invertibility of v or w is needed. -/
theorem difference_product (v w : Localized n) (B : Finset (Fin n))
    (F G : Finset (Fin n) → Localized n) :
    difference (v*w) B (fun A => F A * G A) =
      ∑ J ∈ B.powerset, v^J.card * crossing J (B \ J) *
        difference v (B \ J) (fun K => F (J ∪ K)) * difference w J G := by
  have h : ∀ J ∈ B.powerset,
      v^J.card * crossing J (B \ J) *
        difference v (B \ J) (fun K => F (J ∪ K)) * difference w J G =
      ∑ K ∈ (B \ J).powerset, v^J.card * crossing J (B \ J) *
        ((-v)^K.card * scalar n macT ^ (K.card.choose 2) *
          crossing K ((B \ J) \ K) * F (J ∪ K)) * difference w J G := by
    intro J _
    rw [difference, mul_sum, sum_mul]
  rw [sum_congr rfl h, sum_over_union, difference]
  refine sum_congr rfl fun A hA => ?_
  have ha := mem_powerset.mp hA
  trans v^A.card * crossing A (B \ A) * F A *
    ∑ K ∈ A.powerset, (-1 : Localized n)^K.card * scalar n macT ^ (K.card.choose 2) *
      crossing (A \ K) K * difference w (A \ K) G
  · rw [difference_inversion, show -(v*w) = v*(-w) by ring, mul_pow]
    ac_rfl
  rw [mul_sum]
  refine sum_congr rfl fun K hK => ?_
  have hk := mem_powerset.mp hK
  rw [sdiff_union_of_subset hk, neg_pow,
    show v^A.card = v^(A \ K).card * v^K.card by
      rw [← pow_add, card_sdiff_of_subset hk, Nat.sub_add_cancel (card_le_card hk)]]
  linear_combination -v^(A \ K).card * v^K.card * F A * (-1 : Localized n)^K.card *
    scalar n macT ^ (K.card.choose 2) * difference w (A \ K) G * crossing_outer ha hk

/-- The alphabet-field value of an ordinary q-shift. -/
def shifted (f : Alphabet n) (I : Finset (Fin n)) : Localized n :=
  algebraMap (Alphabet n) (Localized n) (shiftOp macQ I f)

/-- On disjoint blocks the q-shifts compose to the shift of the union. -/
theorem shift_union {J K : Finset (Fin n)} (h : Disjoint J K) (f : Alphabet n) :
    shifted f (J ∪ K) = shifted (shiftOp macQ J f) K := by
  have he : shiftOp macQ (J ∪ K) = (shiftOp macQ K).comp (shiftOp macQ J) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ J
    · have hn : i ∉ K := (Finset.disjoint_left.mp h) hi
      simp [shiftOp_X,hi,hn]
    · simp [shiftOp_X,hi]
  rw [shifted,shifted,he,AlgHom.comp_apply]

/-- The product rule on actual alphabet polynomials for any two
parameters. The first factor is shifted by J before applying the
operator on its complementary block. -/
theorem difference_mul (v w : Localized n) (B : Finset (Fin n)) (f g : Alphabet n) :
    difference (v*w) B (shifted (f*g)) =
      ∑ J ∈ B.powerset, v^J.card * crossing J (B \ J) *
        difference v (B \ J) (shifted (shiftOp macQ J f)) * difference w J (shifted g) := by
  have h : shifted (f*g) = fun A => shifted f A * shifted g A := by
    funext A
    simp only [shifted,map_mul]
  rw [h,difference_product]
  refine sum_congr rfl fun J _ => ?_
  congr 2
  unfold difference
  refine sum_congr rfl fun K hk => ?_
  have hd : Disjoint J K := by
    have := mem_powerset.mp hk
    rw [Finset.disjoint_left]
    grind
  exact congrArg (_ * ·) (shift_union hd f)

/-- The denominator of lowering on B is the product of its variables. -/
def denominator (B : Finset (Fin n)) : Localized n :=
  algebraMap (Alphabet n) (Localized n) (∏ i ∈ B, X i)

/-- The existing lowering formula is the difference operator at one
divided by the coordinate product, including on the empty block. -/
theorem lower_eq_difference (B : Finset (Fin n)) (f : Alphabet n) :
    lower B f = difference 1 B (shifted f) / denominator B := by
  unfold lower difference denominator
  congr 1
  refine sum_congr rfl fun I _ => ?_
  simp only [scalar, RingHom.comp_apply, shifted,map_mul,map_pow,map_neg,map_one]
  ac_rfl

/-- Lowering a product on a subalphabet, equation (2). The disjoint
block denominators multiply to exactly the full denominator. -/
theorem lower_mul (B : Finset (Fin n)) (f g : Alphabet n) :
    lower B (f*g) = ∑ J ∈ B.powerset, crossing J (B \ J) *
      lower (B \ J) (shiftOp macQ J f) * lower J g := by
  have h := difference_mul 1 1 B f g
  simp only [one_mul, one_pow] at h
  rw [lower_eq_difference, h, sum_div]
  refine sum_congr rfl fun J hj => ?_
  have hd : denominator B = denominator (B \ J) * denominator J := by
    unfold denominator
    rw [← map_mul,prod_sdiff (mem_powerset.mp hj)]
  rw [lower_eq_difference,lower_eq_difference,hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The first-column parts sum to the lowering of the whole product
in any number of variables, before extracting a shortened output
coefficient. This is the product identity behind §2, (5)–(6). -/
theorem sum_split (f g : Alphabet n) :
    ∑ j ∈ range (n+1), split f g j = lower univ (f*g) := by
  rw [lower_mul, sum_powerset]
  simp only [card_univ,Fintype.card_fin,split,compl_eq_univ_sdiff]

end SymFun.ColumnSplit
