import StanleyConj.Hook21FlowCharts
import StanleyConj.Hook21FlowMeszaros

/-!
# Mickler's wall factorization

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`), `def:triwall`, `def:gfrak` and `thm:wallfacttri`.

**Notation.** K is a field and n is the side of the lattice square. For node values
X, Z : Fin n → K the lattice monomial of the box e = (i, j) is M_e := Z_i X_j
(`node`), and the upper factor of e is 1 − M_e. For η ∈ K the variable of e is
x_e := η M_e / (1 − M_e) (`meszaros`). The name Mészáros variables follows Mickler's
draft *One decomposition and two kernels* (`hidden_structure_2/two_kernels.tex`,
August 2026), which calls the variables x_e Mészáros variables; the September
manuscript calls them the variables x_e (`def:kernel`). For a set G of boxes, V(G)
is the set of rows and columns that G meets, counted separately, and
c(G) := |V(G)| − |G| (`componentExponent`). For a weight F : ℕ → K, the bounded sum
with weight F (`bounded`) is the signed sum over the integral points of the bounded
flow polytope 𝒫_{n,1,1}. By `Triangulation.bounded_eq_faces` it equals, for every
triangulation D of Mickler's cone, the sum over the faces G of D of the cleared face
terms

  F(|V(G)|) · ∏_{e ∈ G} M_e · ∏_{e ∉ G} (1 − M_e).

The double star W_b of a box b is the union of its lattice row and column, including
b, and W_b ∖ {b} is its window (`arms b`, `def:triwall`). The wall at b is M_b = 1.
Δ := ∏_e (1 − M_e) (`delta`), Σₙ is the weight with Σₙ(0) := (1 − (1 − η)ⁿ)/η and
Σₙ(h) := η^{h−1} for h > 0 (`sigma`), and 𝔤ₙ is Mickler's lattice factor
(`def:gfrak`, `latticeFactor`).

**Results.** At M_b = 1 every face term missing b vanishes. In the corner chart of
`Hook21FlowCharts` the faces through b are b together with an arbitrary subset of
the window. This gives a product formula for the bounded sum with any weight F such
that F(2 + h) = d · ηʰ (`cleared_wall`), with no other upper factor required to be
nonzero, so it holds at intersections of walls. For η ≠ 0 the bounded sum with
weight Σₙ equals Δ · 𝔤ₙ off the walls (`Triangulation.bounded_sigma`). At M_b = 1 it
equals

  η · ∏_{e ∈ W_b ∖ {b}} (1 − (1 − η) M_e) · ∏_{e ∉ W_b} (1 − M_e)   (`sigma_wall`).

Mickler defines the restriction R_b Φₙ of the master sum Φₙ (`def:master`) as a limit
of Φₙ / x_b along rank-one families that approach a point of the wall from the region
0 < M_e < 1 (`def:triwall`), and proves `thm:wallfacttri` by an analytic argument.
Lean replaces R_b Φₙ by the coefficient of x_b in the face polynomial of a
triangulation D (`residue`) and proves the identity for every D, over any field.
This replacement and the proof through the corner chart are ours. A Lean
`Triangulation` is a hereditary set of faces with unique nonnegative coordinates;
the module docstring of `Hook21FlowTriangulation` compares it with the manuscript's
triangulations.
-/

noncomputable section
open Finset
namespace MacdonaldFlow.Hook
variable {n : ℕ} {K : Type} [Field K]

/-- For a set G of boxes, |V(G)| is the number of rows that G meets plus the number
of columns that G meets. -/
theorem vertices_eq (G : Finset (Box n)) :
    vertices G = (G.image Prod.fst).card + (G.image Prod.snd).card := by
  have hb (e) : 0 ≤ bits G e := by by_cases h : e ∈ G <;> simp [bits,h]
  have hp (e) : 0 < bits G e ↔ e ∈ G := by by_cases h : e ∈ G <;> simp [bits,h]
  unfold vertices occupied
  congr 1
  · apply congrArg Finset.card
    ext i
    rw [mem_filter]
    simp only [mem_univ,true_and,boundary,mem_image,Prod.exists]
    rw [sum_positive_iff (fun j => hb (i,j))]
    simp [hp]
  · apply congrArg Finset.card
    ext j
    rw [mem_filter]
    simp only [mem_univ,true_and,boundary,mem_image,Prod.exists]
    rw [sum_positive_iff (fun i => hb (i,j))]
    simp [hp]

/-- If S lies in the window at b, then |V(S ∪ {b})| = 2 + |S|. The box b gives its
row and its column, and each box of S gives exactly one further row or column. -/
theorem vertices_corner (b : Box n) {S : Finset (Box n)} (hs : S ⊆ arms b) :
    vertices (insert b S) = 2 + S.card := by
  induction S using Finset.induction_on with
  | empty => simp [vertices_eq]
  | @insert e S he ih =>
    have ht := insert_subset_iff.mp hs
    obtain ⟨hne,h⟩ := (mem_filter.mp ht.1).2
    have hg (x) (hx : x ∈ S) := (mem_filter.mp (ht.2 hx)).2.2
    specialize ih ht.2
    rw [vertices_eq] at ih
    rw [insert_comm,vertices_eq,image_insert,image_insert (f := Prod.snd),card_insert_of_notMem he]
    rcases h with h|h
    · have hh : e.2 ≠ b.2 := fun h' => hne (Prod.ext h h')
      have hn : e.2 ∉ (insert b S).image Prod.snd := by
        rintro hem
        obtain ⟨x,hx,hx'⟩ := mem_image.mp hem
        rcases mem_insert.mp hx with rfl|hx
        · exact hh hx'.symm
        rcases hg x hx with h1|h2
        · exact he ((Prod.ext (h1.trans h.symm) hx' : x = e) ▸ hx)
        · exact hh (hx'.symm.trans h2)
      rw [insert_eq_of_mem (mem_image.mpr ⟨b,mem_insert_self _ _,h.symm⟩),
        card_insert_of_notMem hn]
      omega
    · have hh : e.1 ≠ b.1 := fun h' => hne (Prod.ext h' h)
      have hn : e.1 ∉ (insert b S).image Prod.fst := by
        rintro hem
        obtain ⟨x,hx,hx'⟩ := mem_image.mp hem
        rcases mem_insert.mp hx with rfl|hx
        · exact hh hx'.symm
        rcases hg x hx with h1|h2
        · exact hh (hx'.symm.trans h1)
        · exact he ((Prod.ext hx' (h2.trans h.symm) : x = e) ▸ hx)
      rw [insert_eq_of_mem (mem_image.mpr ⟨b,mem_insert_self _ _,h.symm⟩),
        card_insert_of_notMem hn]
      omega

/-- If M_b = 1, then for every triangulation D and weight F the bounded sum with
weight F is the sum of the cleared face terms of the faces of D that contain b. A
face term missing b has the factor 1 − M_b = 0. -/
theorem bounded_wall (D : Triangulation n) (F : ℕ → K)
    {X Z : Fin n → K} {b : Box n} (hb : node X Z b = 1) :
    bounded F X Z =
      ∑ G ∈ D.faces.filter (b ∈ ·), clearedFace F (node X Z) G := by
  rw [D.bounded_eq_faces]
  symm
  apply sum_subset (filter_subset _ _)
  intro G hg h
  have hbg : b ∉ G := fun he => h (mem_filter.mpr ⟨hg,he⟩)
  rw [clearedFace,prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,hbg⟩) (by rw [hb,sub_self]),mul_zero]

/-- The product ∏_{e ∉ W_b} (1 − M_e) of the upper factors outside the double star
of b. -/
def outside (b : Box n) (M : Box n → K) : K :=
  ∏ e ∈ univ \ insert b (arms b), (1 - M e)

/-- Let F(2 + h) = d · ηʰ for every h. If M_b = 1, the bounded sum with weight F is

  d · ∏_{e ∈ W_b ∖ {b}} (1 − (1 − η) M_e) · ∏_{e ∉ W_b} (1 − M_e).

In the corner chart of b (`corner_chart`) a face through b is b ∪ S with S in the
window. It has 2 + |S| incident rows and columns (`vertices_corner`), and the sum
over S expands the product over the window. No other upper factor needs to be
nonzero. The weight ηʰ of the cleared master sum (d = η²) and the weight Σₙ
(d = η) satisfy the hypothesis. -/
theorem cleared_wall (F : ℕ → K) (d η : K) (hf : ∀ h, F (2+h) = d * η^h)
    {X Z : Fin n → K} {b : Box n} (hb : node X Z b = 1) :
    bounded F X Z =
      d * (∏ e ∈ arms b, (1 - (1-η)*node X Z e)) * outside b (node X Z) := by
  obtain ⟨D,hD⟩ := corner_chart b
  have hn : b ∉ arms b := by simp [arms]
  have hprod : (∏ e ∈ arms b, (1 - (1-η)*node X Z e)) =
      ∑ S ∈ (arms b).powerset, (∏ e ∈ S, η * node X Z e) *
        ∏ e ∈ arms b \ S, (1 - node X Z e) := by
    rw [← prod_add]
    apply prod_congr rfl
    intro e _
    ring
  rw [bounded_wall D F hb,hprod,mul_sum,sum_mul]
  symm
  refine sum_bij' (fun S _ => insert b S) (fun G _ => G.erase b) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    have ht := mem_powerset.mp hs
    refine mem_filter.mpr ⟨(hD _ (mem_insert_self b S)).mpr ?_,mem_insert_self _ _⟩
    rw [erase_insert (mt (@ht b) hn)]
    exact ht
  · intro G hg
    exact mem_powerset.mpr ((hD _ (mem_filter.mp hg).2).mp (mem_filter.mp hg).1)
  · intro S hs
    exact erase_insert (fun h => hn ((mem_powerset.mp hs) h))
  · intro G hg
    exact insert_erase (mem_filter.mp hg).2
  · intro S hs
    have ht := mem_powerset.mp hs
    have hbs : b ∉ S := fun h => hn (ht h)
    have he : univ \ insert b S = (arms b \ S) ∪ (univ \ insert b (arms b)) := by
      ext e
      simp only [mem_sdiff,mem_univ,mem_insert,mem_union]
      have := @ht e
      grind
    have hd : Disjoint (arms b \ S) (univ \ insert b (arms b)) := by
      exact disjoint_left.mpr fun e he' h =>
        (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_sdiff.mp he').1)
    rw [clearedFace,vertices_corner b ht,hf,prod_insert hbs,hb,he,prod_union hd,
      prod_mul_distrib,prod_const,outside]
    ring

/-- If M_b = 1, the bounded sum with weight Σₙ is

  η · ∏_{e ∈ W_b ∖ {b}} (1 − (1 − η) M_e) · ∏_{e ∉ W_b} (1 − M_e).

For η ≠ 0 this bounded sum equals Δ · 𝔤ₙ off the walls (`Triangulation.bounded_sigma`).
The formula has no denominators and holds at intersections with other walls. Since
1 − (1 − η) M_b = η, it is `mickler2026_lattice_wall_factorization`, the form of
Mickler's `thm:gwallsub` proved in `Hook21FlowPivot`. -/
theorem sigma_wall (η : K) {X Z : Fin n → K} {b : Box n} (hb : node X Z b = 1) :
    bounded (sigma n η) X Z =
      η * (∏ e ∈ arms b, (1 - (1-η)*node X Z e)) * outside b (node X Z) := by
  apply cleared_wall _ _ _ _ hb
  intro h
  rw [sigma,ite_eq_right (by omega),show 2+h-1=h+1 by omega,pow_succ,mul_comm]

/-- The coefficient of x_b in the face polynomial of the triangulation D: the sum of
η^{c(G)} ∏_{e ∈ G ∖ {b}} x_e over the faces G of D that contain b. The face
polynomial ∑_{G ∈ D} η^{c(G)} ∏_{e ∈ G} x_e (`forestSum`) has degree at most one in
each x_e. In `Triangulation.mickler2026_wall_factorization` this coefficient
replaces Mickler's restriction R_b Φₙ, which the manuscript defines as a limit
(`def:triwall`). -/
def residue (D : Triangulation n) (b : Box n) (η : K) (x : Box n → K) :=
  ∑ G ∈ D.faces.filter (b ∈ ·), η ^ componentExponent G * ∏ e ∈ G.erase b, x e

/-- Let η ≠ 0, M_b = 1 and 1 − M_e ≠ 0 for every e ≠ b, and let G be a face that
contains b. Then η · ∏_{e ≠ b} (1 − M_e) times the term η^{c(G)} ∏_{e ∈ G ∖ {b}} x_e
of the coefficient of x_b equals the cleared face term of G for the weight ηʰ. -/
theorem clear_residue_face {η : K} (hη : η ≠ 0) {M : Box n → K} {b : Box n}
    (hb : M b = 1) (hm : ∀ e, e ≠ b → 1 - M e ≠ 0)
    {G : Finset (Box n)} (hg : b ∈ G) :
    η * (∏ e ∈ univ.erase b, (1 - M e)) *
      (η ^ componentExponent G * ∏ e ∈ G.erase b, meszaros η M e) =
      clearedFace (fun h => η ^ h) M G := by
  have hz : (∏ e ∈ G.erase b, (1 - M e)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun e he => hm e (mem_erase.mp he).1
  have he : univ.erase b \ G.erase b = univ \ G := by
    ext e
    simp
    grind
  have hh : G.erase b ⊆ univ.erase b := erase_subset_erase b (subset_univ G)
  have hp : η * η ^ componentExponent G * η ^ (G.erase b).card = η ^ vertices G := by
    rw [componentExponent,mul_assoc,← zpow_natCast,← zpow_add₀ hη]
    conv_lhs => lhs; rw [← zpow_one η]
    rw [← zpow_add₀ hη,← zpow_natCast]
    congr 1
    have := card_erase_add_one hg
    omega
  rw [meszaros_prod,← prod_sdiff hh,he,rayProduct,prod_div_distrib,clearedFace,
    ← mul_prod_erase G M hg,hb,one_mul,← hp]
  field_simp

/-- Mickler, `thm:wallfacttri` (wall factorization, with constant). Let D be a
triangulation, η ≠ 0, M_b = 1 and 1 − M_e ≠ 0 for every e ≠ b. Then the coefficient
of x_b in the face polynomial of D, evaluated at the variables x_e of the other
boxes, is

  η · ∏_{e ∈ W_b ∖ {b}} (1 + x_e).

Mickler states this for the restriction R_b Φₙ, a limit at real points of the wall,
and proves it analytically. Here the coefficient of x_b replaces the limit, the
identity holds for every D and over any field, and the proof is ours. Multiplying
the coefficient by η ∏_{e ≠ b} (1 − M_e) gives the bounded sum with weight ηʰ
(`bounded_wall`, `clear_residue_face`), which `cleared_wall` evaluates in the corner
chart. -/
theorem Triangulation.mickler2026_wall_factorization (D : Triangulation n)
    {η : K} (hη : η ≠ 0) {X Z : Fin n → K} {b : Box n} (hb : node X Z b = 1)
    (hm : ∀ e, e ≠ b → 1 - node X Z e ≠ 0) :
    residue D b η (meszaros η (node X Z)) =
      η * ∏ e ∈ arms b, (1 + meszaros η (node X Z) e) := by
  let M := node X Z
  have hz : (∏ e ∈ univ.erase b, (1 - M e)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun e he => hm e (mem_erase.mp he).1
  apply mul_left_cancel₀ (mul_ne_zero hη hz)
  have ha : arms b ⊆ univ.erase b :=
    fun e he => mem_erase.mpr ⟨(mem_filter.mp he).2.1,mem_univ _⟩
  have he : univ.erase b \ arms b = univ \ insert b (arms b) := by ext e; simp
  have hp : (∏ e ∈ arms b, (1 - M e)) * (∏ e ∈ arms b, (1 + meszaros η M e)) =
      ∏ e ∈ arms b, (1 - (1-η)*M e) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e he' => ?_
    have hn : 1 - M e ≠ 0 := hm e (mem_filter.mp he').2.1
    rw [meszaros]
    field_simp
    ring
  calc
    _ = bounded (fun h => η ^ h) X Z := by
      rw [bounded_wall D _ hb,residue,mul_sum]
      exact sum_congr rfl fun G hg => clear_residue_face hη hb hm (mem_filter.mp hg).2
    _ = _ := by
      rw [cleared_wall _ (η^2) η (fun h => pow_add η 2 h) hb,← prod_sdiff ha,he,
        outside,← hp]
      ring

end MacdonaldFlow.Hook
