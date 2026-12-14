import StanleyConj.Hook21FlowCancellation

/-!
# Mickler's triangulation expansion in the Mészáros variables

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `def:kernel`, `def:master`,
`def:gfrak` and `thm:triexpansion`. We work in the rational-function
convention. The bounded numerator includes the product Δ of the upper
factors 1 − Mᵢⱼ. Only the passage to the Mészáros variables
xᵢⱼ = η Mᵢⱼ / (1 − Mᵢⱼ) requires nonvanishing denominators.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook

variable {n : ℕ} {K : Type} [Field K]

/-- Row i is a sink and column j a source. The lattice monomial is
Mᵢⱼ = Zᵢ Xⱼ, independent of the choice of gauge. -/
def node (X Z : Fin n → K) (e : Box n) := Z e.1 * X e.2

/-- Mickler's kernel k(x,m) in factored coordinates, `eq:kappa`. -/
def kernel (X Z : Fin n → K) (m : Margins n) :=
  (∏ i, Z i ^ (m.1 i).toNat) * ∏ j, X j ^ (m.2 j).toNat

/-- The Mészáros variable xₑ for a lattice monomial Mₑ and parameter η. -/
def meszaros (η : K) (M : Box n → K) (e : Box n) := η * M e / (1 - M e)

/-- The clearing factor Δ over the full square. -/
def delta (M : Box n → K) := ∏ e, (1 - M e)

/-- A lattice monomial of the margins of a nonnegative table is the
product of its box monomials, with their multiplicities. -/
theorem mickler2026_kernel_table (X Z : Fin n → K) {T : Box n → ℤ} (ht : ∀ e, 0 ≤ T e) :
    kernel X Z (boundary T) = ∏ e, node X Z e ^ (T e).toNat := by
  have he {g : Fin n → ℤ} (hg : ∀ i, 0 ≤ g i) :
      (∑ i, g i).toNat = ∑ i, (g i).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (sum_nonneg fun i _ => hg i), Nat.cast_sum]
    exact sum_congr rfl fun i _ => (Int.toNat_of_nonneg (hg i)).symm
  simp only [kernel,boundary, node, mul_pow, prod_mul_distrib, Fintype.prod_prod_type]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [he (fun j => ht (i,j)), prod_pow_eq_pow_sum]
  · rw [prod_comm (f := fun i j => X j ^ (T (i,j)).toNat)]
    apply prod_congr rfl
    intro j _
    rw [he (fun i => ht (i,j)), prod_pow_eq_pow_sum]

/-- A binary table selects exactly its occupied factors. -/
theorem prod_bits (M : Box n → K) (P : Finset (Box n)) :
    (∏ e, M e ^ (bits P e).toNat) = ∏ e ∈ P, M e := by
  simpa using (calc
    (∏ e, M e ^ (bits P e).toNat) = ∏ e, if e ∈ P then M e else 1 :=
      prod_congr rfl fun e _ => by by_cases h : e ∈ P <;> simp [bits,h]
    _ = ∏ e ∈ univ ∩ P, M e := prod_ite_mem _ _ _)

/-- Evaluating the total margins of a mask P and a unit forest G. -/
theorem kernel_two_masks (X Z : Fin n → K) (P G : Finset (Box n)) :
    kernel X Z (boundary (bits P + bits G)) =
      (∏ e ∈ P, node X Z e) * ∏ e ∈ G, node X Z e := by
  have h (S : Finset (Box n)) (e : Box n) : 0 ≤ bits S e := by unfold bits; split <;> decide
  rw [mickler2026_kernel_table X Z (T := bits P + bits G)
    (fun e => add_nonneg (h P e) (h G e)), ← prod_bits _ P, ← prod_bits _ G, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => by
    rw [Pi.add_apply, Int.toNat_add (h P e) (h G e), pow_add]

/-- The occupied direct boxes of a flow, in the manuscript's order. -/
def mask (f : Flow n 1 1) : Finset (Box n) :=
  univ.filter fun e => f (direct e.2 e.1 0) = 1

/-- The margins of the paths through the unique intermediate vertex. -/
def via (f : Flow n 1 1) : Margins n := ((coordinates n ℤ).symm f).2

/-- Recovering the direct mask after assembly. -/
@[simp] theorem mask_assemble (P : Finset (Box n)) (m : Margins n) :
    mask (assemble (bits P) m) = P := by
  ext e
  simp [mask, direct, assemble, bits]

/-- Recovering the two through lists after assembly. -/
@[simp] theorem via_assemble (P : Box n → ℤ) (m : Margins n) :
    via (assemble P m) = m := rfl

/-- The bounded flow sum with endpoint weight F(h). In particular the
origin has its own prescribed weight F(0). -/
def bounded (F : ℕ → K) (X Z : Fin n → K) : K :=
  ∑ f ∈ flows n 1 1, (-1 : K) ^ (mask f).card *
    (F (occupied (via f)) * kernel X Z (margins f))

/-- Contribution after summing all direct masks disjoint from G. -/
def clearedFace (F : ℕ → K) (M : Box n → K) (G : Finset (Box n)) :=
  F (vertices G) * (∏ e ∈ G, M e) * ∏ e ∈ univ \ G, (1 - M e)

/-- The direct edges expand a product of upper factors on the complement. -/
theorem complement_expansion (F : ℕ → K) (X Z : Fin n → K) (G : Finset (Box n)) :
    (∑ P ∈ (univ \ G).powerset, (-1 : K) ^ P.card *
      (F (vertices G) * kernel X Z (boundary (bits P + bits G)))) =
    clearedFace F (node X Z) G := by
  have h (s : Finset (Box n)) :
      (∏ e ∈ s, (1 - node X Z e)) =
        ∑ P ∈ s.powerset, (-1 : K)^P.card * ∏ e ∈ P, node X Z e := by
    simpa [sub_eq_neg_add,prod_neg] using prod_add (fun e => -node X Z e) (fun _ => 1) s
  rw [clearedFace, h, mul_sum]
  exact sum_congr rfl fun P _ => by rw [kernel_two_masks]; ring

namespace Triangulation
variable (D : Triangulation n)

/-- The bounded form of Mickler's expansion, valid on the walls too.
This deduction uses the sign-reversing involution on repeated roots. -/
theorem bounded_eq_faces (F : ℕ → K) (X Z : Fin n → K) :
    bounded F X Z = ∑ G ∈ D.faces, clearedFace F (node X Z) G := by
  unfold bounded
  rw [← D.sum_markings]
  refine Eq.trans ?_ ((D.sum_eq_faces (fun m h => F h * kernel X Z m)).trans ?_)
  · apply sum_congr rfl
    intro a ha
    rw [margins_decode,decode,mask_assemble,via_assemble,
      mickler2026_positive_coordinates ((D.mem_markings _).mp ha).1.1]
    rfl
  · exact sum_congr rfl fun G _ => complement_expansion F X Z G
end Triangulation

/-- The component exponent in Mickler's forest formula, in Euler form.
A forest has one more incident vertex than edge in each component.
Using signed subtraction also defines the expression for arbitrary sets. -/
def componentExponent (G : Finset (Box n)) : ℤ := (vertices G : ℤ) - G.card

/-- The normalized weight at the origin is [n]_{1−η}. At a nonzero
point with h occupied endpoints the weight is η^{h−1}. -/
def sigma (n : ℕ) (η : K) (h : ℕ) : K :=
  if h = 0 then (1 - (1 - η)^n) / η else η^(h-1)

/-- The origin has no occupied endpoints. -/
@[simp] theorem vertices_empty : vertices (∅ : Finset (Box n)) = 0 := by
  simp [vertices,occupied,boundary,bits]

/-- Every nonempty face has an incident row. -/
theorem vertices_pos {G : Finset (Box n)} (h : G ≠ ∅) : 0 < vertices G := by
  obtain ⟨⟨i,j⟩,hij⟩ := nonempty_iff_ne_empty.mpr h
  unfold vertices occupied
  apply Nat.add_pos_left
  apply card_pos.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact (sum_positive_iff (fun k => show 0 ≤ bits G (i,k) by unfold bits; split <;> decide)).mpr
    ⟨j,by simp [bits,hij]⟩

/-- A geometric series on each occupied ray. -/
def rayProduct (M : Box n → K) (G : Finset (Box n)) :=
  ∏ e ∈ G, M e / (1 - M e)

/-- Clearing the product of positive geometric series over G leaves the
upper factors on the complementary boxes. -/
theorem delta_mul_rayProduct {M : Box n → K} (hm : ∀ e, 1 - M e ≠ 0)
    (G : Finset (Box n)) :
    delta M * rayProduct M G = (∏ e ∈ G, M e) * ∏ e ∈ univ \ G, (1 - M e) := by
  rw [delta, ← prod_sdiff (subset_univ G),rayProduct,prod_div_distrib]
  have hz : ∏ e ∈ G, (1 - M e) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  field_simp

/-- Conversion of one open cell to Mészáros variables. No nonvanishing
condition on M is needed for this purely multiplicative equality. -/
theorem meszaros_prod (η : K) (M : Box n → K) (G : Finset (Box n)) :
    ∏ e ∈ G, meszaros η M e = η ^ G.card * rayProduct M G := by
  simp [meszaros,rayProduct,mul_div_assoc,prod_mul_distrib]

/-- The face polynomial in free Mészáros variables, including the empty
face. It is evaluated at rank-one monomials in the expansion theorem. -/
def forestSum (D : Triangulation n) (η : K) (x : Box n → K) :=
  ∑ G ∈ D.faces, η ^ componentExponent G * ∏ e ∈ G, x e

/-- The rational continuation of Mickler's master sum Φₙ, obtained by
dividing its bounded numerator by Δ. At a wall use `bounded` instead. -/
def master (η : K) (X Z : Fin n → K) :=
  bounded (fun h => η ^ h) X Z / delta (node X Z)

/-- The lattice factor 𝔤ₙ in Mickler's `def:gfrak`. -/
def latticeFactor (η : K) (X Z : Fin n → K) :=
  (master η X Z - (1-η)^n) / η

namespace Triangulation
variable (D : Triangulation n)
include D

/-- Clearing denominator identity for arbitrary endpoint weights. -/
theorem bounded_eq_delta_sum (F : ℕ → K) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded F X Z = delta (node X Z) *
      ∑ G ∈ D.faces, F (vertices G) * rayProduct (node X Z) G := by
  rw [D.bounded_eq_faces, mul_sum]
  apply sum_congr rfl
  intro G _
  rw [mul_left_comm,delta_mul_rayProduct hm,clearedFace,mul_assoc]

/-- Mickler, `thm:triexpansion`, rational version. At rank-one data away
from the walls, any triangulation evaluates Φₙ in the Mészáros variables.
The component count is written as |V(G)| − |G|, as in `lem:forestface`.
The proof here uses finite cancellation, without an average. -/
theorem mickler2026_triangulation_expansion {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    master η X Z = forestSum D η (meszaros η (node X Z)) := by
  have hz : delta (node X Z) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  rw [master, D.bounded_eq_delta_sum _ hm, mul_div_cancel_left₀ _ hz, forestSum]
  apply sum_congr rfl
  intro G _
  rw [meszaros_prod, ← mul_assoc,componentExponent,zpow_sub₀ hη,
    zpow_natCast,zpow_natCast,div_mul_cancel₀ _ (pow_ne_zero _ hη)]

/-- With weight concentrated at zero through flow, the masks give Δ. -/
theorem bounded_zero (X Z : Fin n → K) :
    bounded (fun h => if h = 0 then 1 else 0) X Z = delta (node X Z) := by
  rw [D.bounded_eq_faces, sum_eq_single_of_mem ∅ D.empty_mem]
  · simp [clearedFace,delta]
  · intro G _ h
    simp [clearedFace, (vertices_pos h).ne']

/-- Mickler's origin correction in `def:gfrak`, with the full upper
product restored. This formula applies before division by η or Δ. -/
theorem normalized_clearing {η : K} (hη : η ≠ 0) (X Z : Fin n → K) :
    η * bounded (sigma n η) X Z =
      bounded (fun h => η^h) X Z - (1-η)^n * delta (node X Z) := by
  rw [← D.bounded_zero X Z, D.bounded_eq_faces, D.bounded_eq_faces, D.bounded_eq_faces,
    mul_sum,mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  unfold clearedFace
  cases hv : vertices G with
  | zero => simp [sigma]; field_simp
  | succ k => simp [sigma,pow_succ]; ring

/-- The normalized lattice sum Δ𝔤ₙ equals the full one-vertex sum.
The analytic meaning of Φₙ is proved separately. -/
theorem bounded_sigma {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (sigma n η) X Z = delta (node X Z) * latticeFactor η X Z := by
  have hz : delta (node X Z) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  apply mul_left_cancel₀ hη
  rw [D.normalized_clearing hη, latticeFactor,master]
  field_simp

/-- Mickler, `def:gfrak` and `thm:triexpansion`. The nonempty faces have
one fewer power of η and the empty face contributes [n]_{1−η}. -/
theorem mickler2026_lattice_factor_expansion {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    latticeFactor η X Z = sigma n η 0 +
      ∑ G ∈ D.faces.erase ∅, η ^ (componentExponent G - 1) *
        ∏ e ∈ G, meszaros η (node X Z) e := by
  rw [latticeFactor, D.mickler2026_triangulation_expansion hη hm,forestSum,
    ← add_sum_erase _ _ D.empty_mem, add_sub_right_comm, add_div, sum_div]
  simp only [componentExponent, vertices_empty,card_empty, Nat.cast_zero, sub_zero,
    zpow_zero,prod_empty, mul_one,sigma,ite_true]
  congr 1
  exact sum_congr rfl fun G _ => by rw [zpow_sub₀ hη _ 1,zpow_one,div_mul_eq_mul_div]

end Triangulation
end MacdonaldFlow.Hook
