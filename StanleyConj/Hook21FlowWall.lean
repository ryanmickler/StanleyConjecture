import StanleyConj.Hook21FlowCharts
import StanleyConj.Hook21FlowMeszaros

/-!
# Mickler's wall factorization

Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization.tex`, blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`, `def:triwall` and
`thm:wallfacttri`. We prove the product algebraically by putting the wall
box at a staircase corner. First we give the cleared formula, valid also
at intersections of walls. We then take the coefficient of the Mészáros
variable x_b for any triangulation.
-/

noncomputable section
open Finset
namespace MacdonaldFlow.Hook
variable {n : ℕ} {K : Type} [Field K]

/-- The incident vertices are the disjoint union of the two projections. -/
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

/-- The corner accounts for two vertices. Each other edge of its
row or column accounts for exactly one further vertex. -/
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

/-- At M_b = 1 every cleared face missing b vanishes. -/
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

/-- The product of upper factors away from the distinguished box and
its lattice row and column. -/
def outside (b : Box n) (M : Box n → K) : K :=
  ∏ e ∈ univ \ insert b (arms b), (1 - M e)

/-- The cleared product at M_b = 1 for any endpoint weight satisfying
F(2+h) = d η^h. It applies to both the master sum and 𝔤ₙ. -/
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

/-- The normalized bounded numerator Δ𝔤ₙ on a wall. There are no
denominators, including on intersections with other walls. -/
theorem sigma_wall (η : K) {X Z : Fin n → K} {b : Box n} (hb : node X Z b = 1) :
    bounded (sigma n η) X Z =
      η * (∏ e ∈ arms b, (1 - (1-η)*node X Z e)) * outside b (node X Z) := by
  apply cleared_wall _ _ _ _ hb
  intro h
  rw [sigma,ite_eq_right (by omega),show 2+h-1=h+1 by omega,pow_succ,mul_comm]

/-- The coefficient of x_b in Mickler's multilinear face polynomial,
evaluated in the other Mészáros variables. -/
def residue (D : Triangulation n) (b : Box n) (η : K) (x : Box n → K) :=
  ∑ G ∈ D.faces.filter (b ∈ ·), η ^ componentExponent G * ∏ e ∈ G.erase b, x e

/-- The contribution of a face through b to the cleared master sum is
its contribution to the residue times η and the upper factors away from b. -/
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

/-- Mickler, `thm:wallfacttri` (wall factorization, with constant).
On the rank-one wall M_b = 1, with all other ray denominators and η
nonzero, the coefficient of x_b is η times the product of 1 + x_e
over the punctured row and column. The proof here uses the cleared
identity in the corner chart and works over any field. -/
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
