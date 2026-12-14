import StanleyConj.Hook21FlowCancellation

/-!
# Mickler's triangulation expansion in the Mészáros variables

Notation is as in `Hook21FlowPolytope`, `Hook21FlowTriangulation` and `Hook21FlowCancellation`;
in particular v(m) is the number of positive coordinates of a pair m and #V(G) the number of
rows and columns met by a set G of boxes. Let K be a field, fix Z, X ∈ Kⁿ with Zᵢ at sink i and
Xⱼ at source j, and fix η ∈ K.

* Mᵢⱼ := Zᵢ Xⱼ is the monomial of the box (i,j) (`node`). It plays the role of the manuscript's
  ζᵢⱼ = e^{−tᵢⱼ}, with Zᵢ and Xⱼ in place of Aᵢ and Bⱼ in `eq:kappa`.
* k(x,m) := ∏ᵢ Zᵢ^{rᵢ} ∏ⱼ Xⱼ^{cⱼ} is the kernel of a pair m = (r,c) (`kernel`, `eq:kappa`).
* xₑ := η Mₑ/(1 − Mₑ) are the Mészáros variables (`meszaros`). The name follows Mickler's draft
  *One decomposition and two kernels* (`hidden_structure_2/two_kernels.tex`, August 2026),
  which calls the variables xₑ Mészáros variables; the September manuscript calls them the
  variables xₑ (`def:kernel`). The draft's name refers to the subdivision algebra of Mészáros
  (*Root polytopes, triangulations, and the subdivision algebra* I and II, Trans. Amer. Math.
  Soc. 363 (2011)). Its deformed triangle relation x_{i1} x_{0j} = x_{ij} (x_{i1} + x_{0j} + η)
  is Mészáros's relation x_{ij} x_{jk} = x_{ik} (x_{ij} + x_{jk} + β) with β = η and the
  marked row and column as the middle index; this β is not the Jack parameter α − 1.
* Δ := ∏_{e ∈ E} (1 − Mₑ) is the product of all upper factors 1 − Mₑ (`delta`). This Δ is not
  the triangulation Δ of `thm:triexpansion`; a triangulation is denoted D here.
* For a weight F : ℕ → K, the bounded sum is 𝓑_F := Σ_f (−1)^{|P|} F(v(m)) k(x, ∂1_P + m),
  over the lattice points f of 𝒫_{n,1,1} with direct mask P and through margins m
  (`bounded`).
* Φₙ := 𝓑_F / Δ with F(h) = η^h is the rational form of the master sum (`master`). By
  `Triangulation.mickler2026_master_sum` it equals the series Φₙ of `def:master` when K = ℝ
  and 0 ≤ Zᵢ Xⱼ < 1.
* 𝔤ₙ := (Φₙ − (1 − η)ⁿ)/η is the lattice factor of `def:gfrak` (`latticeFactor`).
* Σₙ is the weight with Σₙ(0) := (1 − (1 − η)ⁿ)/η and Σₙ(h) := η^{h−1} for h > 0 (`sigma`).
  The manuscript writes σ := 1 − η and Λₙ(η) := (1 − σⁿ)/η in `def:gfrak`, so Σₙ(0) = Λₙ(η),
  which is the q-integer [n]_q := (1 − qⁿ)/(1 − q) at q = 1 − η.
* For a triangulation D, Φₙ^D(x; η) := Σ_{G ∈ D} η^{#V(G) − |G|} ∏_{e ∈ G} xₑ is the face
  polynomial (`forestSum`), the polynomial Φₙ^Δ of `thm:triexpansion`.

`Triangulation.bounded_eq_faces` writes 𝓑_F as a sum over the faces of D with no
denominators, so it holds for all X, Z, including on the walls Mₑ = 1. Dividing by Δ requires
Δ ≠ 0, that is Mₑ ≠ 1 for every box e, and so does passing to the variables xₑ. The identities
involving Σₙ or 𝔤ₙ also require η ≠ 0.

**Comparison with Kálmán and Postnikov.** The points m in these sums are the lattice points of
∇ₙ. Those with Σᵢ rᵢ = s are the lattice points of s·Q_{K_{n,n}}, and their number ε(s) is the
Ehrhart polynomial that Kálmán and Postnikov relate to the interior polynomial (*Root
polytopes, Tutte polynomials, and a duality theorem for bipartite graphs*, Proc. Lond. Math.
Soc. 114 (2017), Theorem 1.1 and (1.2) in the numbering of arXiv:1602.04449v1). They also
prove that all triangulations of Q_G have the same h-vector (Theorem 3.10) and the same number
of interior simplices in each codimension (Theorem 5.1). Likewise Φₙ = Φₙ^D for every
triangulation D (`Triangulation.mickler2026_triangulation_expansion`), so the face polynomial
does not depend on D. The Lean proofs do not use their theorems.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`): `def:kernel`,
`def:master`, `def:gfrak` and `thm:triexpansion`. The manuscript takes real tᵢⱼ > 0, so
0 < ζₑ < 1, and proves `thm:triexpansion` by regrouping a convergent series. The identities
here hold over any field under the stated hypotheses. The comparison with the bounded polytope
and the cancellation argument are ours.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook

variable {n : ℕ} {K : Type} [Field K]

/-- The monomial Mᵢⱼ := Zᵢ Xⱼ of the box (i,j), where row i is a sink and column j a source.
It does not change when Z is multiplied and X divided by the same nonzero scalar. -/
def node (X Z : Fin n → K) (e : Box n) := Z e.1 * X e.2

/-- The kernel k(x,m) := ∏ᵢ Zᵢ^{rᵢ} ∏ⱼ Xⱼ^{cⱼ} of an integral pair m = (r,c) (`eq:kappa`). A
negative entry contributes the exponent 0; the kernel is used only for m ∈ ∇ₙ. -/
def kernel (X Z : Fin n → K) (m : Margins n) :=
  (∏ i, Z i ^ (m.1 i).toNat) * ∏ j, X j ^ (m.2 j).toNat

/-- The Mészáros variable xₑ := η Mₑ/(1 − Mₑ) of a box e. When Mₑ = 1 the Lean convention
a/0 = 0 gives xₑ = 0. -/
def meszaros (η : K) (M : Box n → K) (e : Box n) := η * M e / (1 - M e)

/-- The product Δ := ∏_{e ∈ E} (1 − Mₑ) of the upper factors over the whole square. -/
def delta (M : Box n → K) := ∏ e, (1 - M e)

/-- For a nonnegative integral table T, k(x, ∂T) = ∏ₑ Mₑ^{T(e)}. This is the multiplicativity
of the kernel together with k(x, pₑ) = Mₑ, stated in `lem:trichartindep`; here it follows
from the formula of `eq:kappa`. -/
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

/-- For a set P of boxes, ∏ₑ Mₑ^{1_P(e)} = ∏_{e ∈ P} Mₑ. -/
theorem prod_bits (M : Box n → K) (P : Finset (Box n)) :
    (∏ e, M e ^ (bits P e).toNat) = ∏ e ∈ P, M e := by
  simpa using (calc
    (∏ e, M e ^ (bits P e).toNat) = ∏ e, if e ∈ P then M e else 1 :=
      prod_congr rfl fun e _ => by by_cases h : e ∈ P <;> simp [bits,h]
    _ = ∏ e ∈ univ ∩ P, M e := prod_ite_mem _ _ _)

/-- For sets P and G of boxes, k(x, ∂(1_P + 1_G)) = ∏_{e ∈ P} Mₑ · ∏_{e ∈ G} Mₑ. -/
theorem kernel_two_masks (X Z : Fin n → K) (P G : Finset (Box n)) :
    kernel X Z (boundary (bits P + bits G)) =
      (∏ e ∈ P, node X Z e) * ∏ e ∈ G, node X Z e := by
  have h (S : Finset (Box n)) (e : Box n) : 0 ≤ bits S e := by unfold bits; split <;> decide
  rw [mickler2026_kernel_table X Z (T := bits P + bits G)
    (fun e => add_nonneg (h P e) (h G e)), ← prod_bits _ P, ← prod_bits _ G, ← prod_mul_distrib]
  exact prod_congr rfl fun e _ => by
    rw [Pi.add_apply, Int.toNat_add (h P e) (h G e), pow_add]

/-- The direct mask of a flow: the set of boxes (i,j) whose direct edge, from source j to
sink i, has value 1. -/
def mask (f : Flow n 1 1) : Finset (Box n) :=
  univ.filter fun e => f (direct e.2 e.1 0) = 1

/-- The through margins of a flow, read from the edges at the intermediate vertex. -/
def via (f : Flow n 1 1) : Margins n := ((coordinates n ℤ).symm f).2

/-- The direct mask of the flow with direct table 1_P and through margins m is P. -/
@[simp] theorem mask_assemble (P : Finset (Box n)) (m : Margins n) :
    mask (assemble (bits P) m) = P := by
  ext e
  simp [mask, direct, assemble, bits]

/-- The through margins of the flow with direct table P and through margins m are m. -/
@[simp] theorem via_assemble (P : Box n → ℤ) (m : Margins n) :
    via (assemble P m) = m := rfl

/-- The bounded sum 𝓑_F := Σ_f (−1)^{|P|} F(v(m)) k(x, ∂1_P + m) over the lattice points f of
𝒫_{n,1,1}, where P is the direct mask of f and m its through margins. The weight F(0)
applies to every flow with zero through margins, that is, to every direct mask with
m = 0. -/
def bounded (F : ℕ → K) (X Z : Fin n → K) : K :=
  ∑ f ∈ flows n 1 1, (-1 : K) ^ (mask f).card *
    (F (occupied (via f)) * kernel X Z (margins f))

/-- The cleared term F(#V(G)) · ∏_{e ∈ G} Mₑ · ∏_{e ∉ G} (1 − Mₑ) of a set G of boxes. It is
the sum of the terms of 𝓑_F over the direct masks disjoint from G (`complement_expansion`). -/
def clearedFace (F : ℕ → K) (M : Box n → K) (G : Finset (Box n)) :=
  F (vertices G) * (∏ e ∈ G, M e) * ∏ e ∈ univ \ G, (1 - M e)

/-- For a set G of boxes, Σ_{P ⊆ E∖G} (−1)^{|P|} F(#V(G)) k(x, ∂(1_P + 1_G)) is the cleared
term of G. The sum over P expands the product of the upper factors 1 − Mₑ over the boxes
e ∉ G. -/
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

/-- For every triangulation D, every weight F and all X, Z,
    𝓑_F = Σ_{G ∈ D} F(#V(G)) · ∏_{e ∈ G} Mₑ · ∏_{e ∉ G} (1 − Mₑ).
There is no denominator, so the identity also holds on the walls Mₑ = 1. This bounded form of
`thm:triexpansion` and its proof by the sign-reversing involution on repeated boxes
(`Triangulation.sum_eq_faces`) are ours. -/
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

/-- The integer #V(G) − |G|, the exponent of η in the term of G in Φₙ^D. For a face of a
triangulation it is the number c(G) of connected components
(`Triangulation.exponent_eq_components`), the exponent in `thm:triexpansion`: a forest has one
more vertex than edge in each component. The integer difference defines it for every set of
boxes. -/
def componentExponent (G : Finset (Box n)) : ℤ := (vertices G : ℤ) - G.card

/-- The weight Σₙ(h), with Σₙ(0) := (1 − (1 − η)ⁿ)/η = [n]_{1−η} and Σₙ(h) := η^{h−1} for
h > 0. Here Σₙ(0) is the manuscript's Λₙ(η) of `def:gfrak`, in which σ denotes 1 − η. When
η = 0 the Lean convention a/0 = 0 gives Σₙ(0) = 0. -/
def sigma (n : ℕ) (η : K) (h : ℕ) : K :=
  if h = 0 then (1 - (1 - η)^n) / η else η^(h-1)

/-- The empty set of boxes meets no row or column: #V(∅) = 0. -/
@[simp] theorem vertices_empty : vertices (∅ : Finset (Box n)) = 0 := by
  simp [vertices,occupied,boundary,bits]

/-- A nonempty set G of boxes meets at least one row, so #V(G) > 0. -/
theorem vertices_pos {G : Finset (Box n)} (h : G ≠ ∅) : 0 < vertices G := by
  obtain ⟨⟨i,j⟩,hij⟩ := nonempty_iff_ne_empty.mpr h
  unfold vertices occupied
  apply Nat.add_pos_left
  apply card_pos.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact (sum_positive_iff (fun k => show 0 ≤ bits G (i,k) by unfold bits; split <;> decide)).mpr
    ⟨j,by simp [bits,hij]⟩

/-- The product ∏_{e ∈ G} Mₑ/(1 − Mₑ). For real 0 ≤ Mₑ < 1 each factor is the sum of the
geometric series Σ_{a ≥ 1} Mₑ^a. -/
def rayProduct (M : Box n → K) (G : Finset (Box n)) :=
  ∏ e ∈ G, M e / (1 - M e)

/-- If Mₑ ≠ 1 for every box e, then for every set G of boxes
Δ · ∏_{e ∈ G} Mₑ/(1 − Mₑ) = ∏_{e ∈ G} Mₑ · ∏_{e ∉ G} (1 − Mₑ). -/
theorem delta_mul_rayProduct {M : Box n → K} (hm : ∀ e, 1 - M e ≠ 0)
    (G : Finset (Box n)) :
    delta M * rayProduct M G = (∏ e ∈ G, M e) * ∏ e ∈ univ \ G, (1 - M e) := by
  rw [delta, ← prod_sdiff (subset_univ G),rayProduct,prod_div_distrib]
  have hz : ∏ e ∈ G, (1 - M e) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  field_simp

/-- For every set G of boxes, ∏_{e ∈ G} xₑ = η^{|G|} ∏_{e ∈ G} Mₑ/(1 − Mₑ). No condition on M
is needed, since both sides are formed from the same quotients. -/
theorem meszaros_prod (η : K) (M : Box n → K) (G : Finset (Box n)) :
    ∏ e ∈ G, meszaros η M e = η ^ G.card * rayProduct M G := by
  simp [meszaros,rayProduct,mul_div_assoc,prod_mul_distrib]

/-- The face polynomial Φₙ^D(x; η) := Σ_{G ∈ D} η^{#V(G) − |G|} ∏_{e ∈ G} xₑ in variables
xₑ ∈ K. The empty face contributes 1. It is the polynomial Φₙ^Δ of `thm:triexpansion`, with
the exponent c(G) written as #V(G) − |G|. The expansion theorems evaluate it at the Mészáros
variables. -/
def forestSum (D : Triangulation n) (η : K) (x : Box n → K) :=
  ∑ G ∈ D.faces, η ^ componentExponent G * ∏ e ∈ G, x e

/-- The rational form Φₙ := 𝓑_F / Δ, with F(h) = η^h, of the master sum of `def:master`. For
K = ℝ and 0 ≤ Zᵢ Xⱼ < 1 it equals the manuscript's series
(`Triangulation.mickler2026_master_sum`). When Δ = 0 the Lean convention gives Φₙ = 0; on a
wall the bounded sum 𝓑_F is the meaningful quantity. -/
def master (η : K) (X Z : Fin n → K) :=
  bounded (fun h => η ^ h) X Z / delta (node X Z)

/-- The lattice factor 𝔤ₙ := (Φₙ − (1 − η)ⁿ)/η of `def:gfrak`, with Φₙ the rational form. -/
def latticeFactor (η : K) (X Z : Fin n → K) :=
  (master η X Z - (1-η)^n) / η

namespace Triangulation
variable (D : Triangulation n)
include D

/-- If Mₑ ≠ 1 for every box e, then for every weight F
    𝓑_F = Δ · Σ_{G ∈ D} F(#V(G)) ∏_{e ∈ G} Mₑ/(1 − Mₑ). -/
theorem bounded_eq_delta_sum (F : ℕ → K) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded F X Z = delta (node X Z) *
      ∑ G ∈ D.faces, F (vertices G) * rayProduct (node X Z) G := by
  rw [D.bounded_eq_faces, mul_sum]
  apply sum_congr rfl
  intro G _
  rw [mul_left_comm,delta_mul_rayProduct hm,clearedFace,mul_assoc]

/-- If η ≠ 0 and Mₑ ≠ 1 for every box e, then for every triangulation D in Lean's sense
Φₙ = Φₙ^D(x; η) at the Mészáros variables xₑ = η Mₑ/(1 − Mₑ). This is `thm:triexpansion` for
the rational form Φₙ = 𝓑_F / Δ, with the exponent c(G) written as #V(G) − |G|
(`lem:forestface` (i)); `Triangulation.mickler2026_master_eq_forest_sum` states it with c(G).
The proof is ours: it divides `Triangulation.bounded_eq_faces` by Δ. -/
theorem mickler2026_triangulation_expansion {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    master η X Z = forestSum D η (meszaros η (node X Z)) := by
  have hz : delta (node X Z) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  rw [master, D.bounded_eq_delta_sum _ hm, mul_div_cancel_left₀ _ hz, forestSum]
  apply sum_congr rfl
  intro G _
  rw [meszaros_prod, ← mul_assoc,componentExponent,zpow_sub₀ hη,
    zpow_natCast,zpow_natCast,div_mul_cancel₀ _ (pow_ne_zero _ hη)]

/-- For the weight F with F(0) = 1 and F(h) = 0 for h > 0, 𝓑_F = Δ. Only the empty face
contributes. -/
theorem bounded_zero (X Z : Fin n → K) :
    bounded (fun h => if h = 0 then 1 else 0) X Z = delta (node X Z) := by
  rw [D.bounded_eq_faces, sum_eq_single_of_mem ∅ D.empty_mem]
  · simp [clearedFace,delta]
  · intro G _ h
    simp [clearedFace, (vertices_pos h).ne']

/-- If η ≠ 0, then η · 𝓑_{Σₙ} = 𝓑_F − (1 − η)ⁿ Δ with F(h) = η^h, for all X, Z, including on
the walls. This is the correction at the origin in `def:gfrak`, before division by Δ. -/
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

/-- If η ≠ 0 and Mₑ ≠ 1 for every box e, then 𝓑_{Σₙ} = Δ · 𝔤ₙ, where 𝔤ₙ is formed from the
rational form of Φₙ. Its comparison with the series is
`Triangulation.mickler2026_master_sum`. -/
theorem bounded_sigma {η : K} (hη : η ≠ 0) {X Z : Fin n → K}
    (hm : ∀ e, 1 - node X Z e ≠ 0) :
    bounded (sigma n η) X Z = delta (node X Z) * latticeFactor η X Z := by
  have hz : delta (node X Z) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => hm e
  apply mul_left_cancel₀ hη
  rw [D.normalized_clearing hη, latticeFactor,master]
  field_simp

/-- If η ≠ 0 and Mₑ ≠ 1 for every box e, then for every triangulation D in Lean's sense
    𝔤ₙ = [n]_{1−η} + Σ_{G ∈ D, G ≠ ∅} η^{#V(G) − |G| − 1} ∏_{e ∈ G} xₑ.
The proof combines the definition 𝔤ₙ := (Φₙ − (1 − η)ⁿ)/η of `def:gfrak` with
`thm:triexpansion`. The expansion displayed in `def:gfrak` is a different one: it runs over
the cells of the manuscript's subdivision, with signs. -/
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
