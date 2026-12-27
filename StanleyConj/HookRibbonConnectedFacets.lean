import StanleyConj.HookRibbonConnectedSites

/-!
# Facets with a fixed compatible pair of labels

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §5, Corollary 6. Keep
one side fixed at a time. Compatibility only tests the two labels, so every
intermediate pair is still a facet. Intersecting the two disjoint sums
counts exactly one exchanged site on the moving side. No step requires a
particular relation between the ranks and the size. This also proves the
fixed-pair step of `residual_tour.md` at `3424741`, §4, Lemmas 5 and 6.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Finset Relation

variable {a b p : ℕ}

/-- The labels in the local line orders, before reflecting the second one. -/
def labels (F : Finset (Site p)) := (label F.toLeft, label F.toRight)

namespace Pairs

/-- A compatible pair of largest supports at a given size. The cases
`p = a+b+1` and `p = a+b` are the ordinary and residual facet families. -/
def facets (p a b : ℕ) : Finset (Finset (Site p)) :=
  (((supports p a b) ×ˢ (supports p b a)).filter fun LR =>
    compatible p (label LR.1) (label LR.2)).image fun LR => LR.1.disjSum LR.2

/-- A ridge exchange of compatible pairs retaining the prescribed sites. -/
def Adj (a b : ℕ) (P F G : Finset (Site p)) : Prop :=
  F ∈ facets p a b ∧ G ∈ facets p a b ∧ F ≠ G ∧ P ⊆ F ∧ P ⊆ G ∧
    (F ∩ G).card + 1 = G.card

variable {P F G : Finset (Site p)} {L L' R R' : Finset (LSite p)}

/-- Membership in the facet family in terms of the two projections. -/
theorem facet_iff :
    F ∈ facets p a b ↔ F.toLeft ∈ supports p a b ∧
      F.toRight ∈ supports p b a ∧
      compatible p (label F.toLeft) (label F.toRight) := by
  constructor
  · intro h
    obtain ⟨⟨A,B⟩, hab, rfl⟩ := mem_image.mp h
    obtain ⟨hmem, hc⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hmem
    simp only [toLeft_disjSum, toRight_disjSum]
    exact ⟨ha,hb,hc⟩
  · rintro ⟨hl,hr,hc⟩
    exact mem_image.mpr ⟨(F.toLeft,F.toRight), mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hc⟩,
      toLeft_disjSum_toRight⟩

/-- A pair of supports with compatible labels gives a facet. -/
theorem facet_of_compatible (hl : L ∈ supports p a b)
    (hr : R ∈ supports p b a) (hc : compatible p (label L) (label R)) :
    L.disjSum R ∈ facets p a b := by
  rw [facet_iff, toLeft_disjSum, toRight_disjSum]
  exact ⟨hl,hr,hc⟩

/-- A ridge exchange on the first side gives a facet exchange provided
both labels are compatible with the fixed opposite support. -/
theorem facet_adj_left (hl : L ∈ supports p a b) (hl' : L' ∈ supports p a b)
    (hr : R ∈ supports p b a) (hp : P.toLeft ⊆ L) (hp' : P.toLeft ⊆ L')
    (hq : P.toRight ⊆ R) (ne : L ≠ L') (card : (L ∩ L').card + 1 = L'.card)
    (hc : compatible p (label L) (label R))
    (hc' : compatible p (label L') (label R)) :
    Adj a b P (L.disjSum R) (L'.disjSum R) := by
  refine ⟨facet_of_compatible hl hr hc, facet_of_compatible hl' hr hc',
    fun h => ne (disjSum_inj.mp h).1, subset_disjSum.mpr ⟨hp,hq⟩,
    subset_disjSum.mpr ⟨hp',hq⟩, ?_⟩
  rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter]
  simp only [toLeft_disjSum, toRight_disjSum, inter_self, card_disjSum]
  omega

/-- A ridge exchange on the second side gives a facet exchange under the
same compatibility test in the original left and right order. -/
theorem facet_adj_right (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (hr' : R' ∈ supports p b a) (hp : P.toLeft ⊆ L) (hq : P.toRight ⊆ R)
    (hq' : P.toRight ⊆ R') (ne : R ≠ R') (card : (R ∩ R').card + 1 = R'.card)
    (hc : compatible p (label L) (label R))
    (hc' : compatible p (label L) (label R')) :
    Adj a b P (L.disjSum R) (L.disjSum R') := by
  refine ⟨facet_of_compatible hl hr hc, facet_of_compatible hl hr' hc',
    fun h => ne (disjSum_inj.mp h).2, subset_disjSum.mpr ⟨hp,hq⟩,
    subset_disjSum.mpr ⟨hp,hq'⟩, ?_⟩
  rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter]
  simp only [toLeft_disjSum, toRight_disjSum, inter_self, card_disjSum]
  omega

/-- **Corollary 6**, fixed-pair assertion. Two facets over the
same prescribed sites with the same labels are connected by exchanges
over those sites, preserving both labels at every step. -/
theorem fixed_pair_connected (hf : F ∈ facets p a b) (hg : G ∈ facets p a b)
    (hp : P ⊆ F) (hq : P ⊆ G) (he : labels F = labels G) :
    ReflTransGen (fun X Y => Adj a b P X Y ∧ labels X = labels F ∧ labels Y = labels F)
      F G := by
  obtain ⟨hl,hr,hc⟩ := facet_iff.mp hf
  obtain ⟨hl',hr',_⟩ := facet_iff.mp hg
  unfold labels at he
  obtain ⟨el,er⟩ := Prod.mk.inj he
  have hpl := toLeft_subset_toLeft hp
  have hpr := toRight_subset_toRight hp
  have hql := toLeft_subset_toLeft hq
  have hqr := toRight_subset_toRight hq
  have left := fixed_label_connected hl hl' hpl hql rfl el.symm
  have right := fixed_label_connected hr hr' hpr hqr rfl er.symm
  let step := fun X Y => Adj a b P X Y ∧ labels X = labels F ∧ labels Y = labels F
  have path₁ : ReflTransGen step (F.toLeft.disjSum F.toRight) (G.toLeft.disjSum F.toRight) := by
    refine ReflTransGen.lift (fun A => A.disjSum F.toRight) ?_ _ _ left
    rintro A B ⟨ha,hb,ea,eb,ne,pa,pb,card⟩
    exact ⟨facet_adj_left ha hb hr pa pb hpr ne card (by simpa only [ea] using hc)
      (by simpa only [eb] using hc),
      by simp only [labels, toLeft_disjSum, toRight_disjSum, ea],
      by simp only [labels, toLeft_disjSum, toRight_disjSum, eb]⟩
  have path₂ : ReflTransGen step (G.toLeft.disjSum F.toRight) (G.toLeft.disjSum G.toRight) := by
    refine ReflTransGen.lift (fun A => G.toLeft.disjSum A) ?_ _ _ right
    rintro A B ⟨ha,hb,ea,eb,ne,pa,pb,card⟩
    exact ⟨facet_adj_right hl' ha hb hql pa pb ne card (by simpa only [← el, ea] using hc)
      (by simpa only [← el, eb] using hc),
      by simp only [labels, toLeft_disjSum, toRight_disjSum, ea, el],
      by simp only [labels, toLeft_disjSum, toRight_disjSum, eb, el]⟩
  simpa only [toLeft_disjSum_toRight] using path₁.trans path₂

/-- Forgetting the label constraint on each step gives a
facet path for equal labels. -/
theorem facet_path_of_labels (hf : F ∈ facets p a b) (hg : G ∈ facets p a b)
    (hp : P ⊆ F) (hq : P ⊆ G) (he : labels F = labels G) :
    ReflTransGen (Adj a b P) F G :=
  ReflTransGen.mono (fun _ _ h => h.1) _ _ (fixed_pair_connected hf hg hp hq he)

/-- Contraction in §5, Corollary 6 of the subwords note. On the right, an edge
between label pairs is witnessed by *some* adjacent representatives over `P`.
Consecutive edges need not use the same representative of their common pair.
The fixed-pair theorem joins those representatives. This equivalence leaves
connectivity between distinct label pairs open. -/
theorem facet_path_iff (hf : F ∈ facets p a b) (hg : G ∈ facets p a b)
    (hp : P ⊆ F) (hq : P ⊆ G) :
    ReflTransGen (Adj a b P) F G ↔
      ReflTransGen (Relation.Map (Adj a b P) labels labels) (labels F) (labels G) := by
  constructor
  · exact ReflTransGen.lift labels (fun X Y h => ⟨X, Y, h, rfl, rfl⟩) F G
  · intro path
    have lift : ∀ v, ReflTransGen (Relation.Map (Adj a b P) labels labels) (labels F) v →
        ∀ H, H ∈ facets p a b → P ⊆ H → labels H = v → ReflTransGen (Adj a b P) F H := by
      intro v h
      induction h with
      | refl =>
        intro H hh ph eh
        exact facet_path_of_labels hf hh hp ph eh.symm
      | tail _ step ih =>
        intro H hh ph eh
        obtain ⟨X, Y, e, ex, ey⟩ := step
        have ⟨hx, hy, _, px, py, _⟩ := e
        have h₁ := (ih X hx px ex).tail e
        exact h₁.trans (facet_path_of_labels hy hh py ph (ey.trans eh.symm))
    exact lift _ path G hg hq rfl

end Pairs

variable {P F G : Finset (Site (a+b+1))} {L L' R R' : Finset (LSite (a+b+1))}

/-- Membership in the ordinary facet family in terms of the two projections. -/
theorem facet_iff :
    F ∈ circularFacets a b ↔ F.toLeft ∈ supports (a+b+1) a b ∧
      F.toRight ∈ supports (a+b+1) b a ∧
      compatible (a+b+1) (label F.toLeft) (label F.toRight) :=
  Pairs.facet_iff (p := a+b+1) (a := a) (b := b) (F := F)

/-- A pair of ordinary supports with compatible labels gives a facet. -/
theorem facet_of_compatible (hl : L ∈ supports (a+b+1) a b)
    (hr : R ∈ supports (a+b+1) b a) (hc : compatible (a+b+1) (label L) (label R)) :
    L.disjSum R ∈ circularFacets a b :=
  Pairs.facet_of_compatible (p := a+b+1) (a := a) (b := b) hl hr hc

/-- A ridge exchange on the first side gives a facet exchange provided
both labels are compatible with the fixed opposite support. -/
theorem facet_adj_left (hl : L ∈ supports (a+b+1) a b) (hl' : L' ∈ supports (a+b+1) a b)
    (hr : R ∈ supports (a+b+1) b a) (hp : P.toLeft ⊆ L) (hp' : P.toLeft ⊆ L')
    (hq : P.toRight ⊆ R) (ne : L ≠ L') (card : (L ∩ L').card + 1 = L'.card)
    (hc : compatible (a+b+1) (label L) (label R))
    (hc' : compatible (a+b+1) (label L') (label R)) :
    FacetAdj a b P (L.disjSum R) (L'.disjSum R) :=
  Pairs.facet_adj_left (p := a+b+1) (a := a) (b := b) hl hl' hr hp hp' hq ne card hc hc'

/-- A ridge exchange on the second side gives a facet exchange under the
same compatibility test in the original left and right order. -/
theorem facet_adj_right (hl : L ∈ supports (a+b+1) a b) (hr : R ∈ supports (a+b+1) b a)
    (hr' : R' ∈ supports (a+b+1) b a) (hp : P.toLeft ⊆ L) (hq : P.toRight ⊆ R)
    (hq' : P.toRight ⊆ R') (ne : R ≠ R') (card : (R ∩ R').card + 1 = R'.card)
    (hc : compatible (a+b+1) (label L) (label R))
    (hc' : compatible (a+b+1) (label L) (label R')) :
    FacetAdj a b P (L.disjSum R) (L.disjSum R') :=
  Pairs.facet_adj_right (p := a+b+1) (a := a) (b := b) hl hr hr' hp hq hq' ne card hc hc'

/-- **Corollary 6**, fixed-pair assertion. Two ordinary facets over the
same prescribed sites with the same labels are connected by exchanges
over those sites, preserving both labels at every step. -/
theorem fixed_pair_connected (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hp : P ⊆ F) (hq : P ⊆ G) (he : labels F = labels G) :
    ReflTransGen (fun X Y => FacetAdj a b P X Y ∧ labels X = labels F ∧ labels Y = labels F)
      F G :=
  Pairs.fixed_pair_connected (p := a+b+1) (a := a) (b := b) hf hg hp hq he

/-- Forgetting the label constraint on each step gives the ordinary
facet path for equal labels. -/
theorem facet_path_of_labels (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hp : P ⊆ F) (hq : P ⊆ G) (he : labels F = labels G) :
    ReflTransGen (FacetAdj a b P) F G :=
  Pairs.facet_path_of_labels (p := a+b+1) (a := a) (b := b) hf hg hp hq he

/-- Contraction in §5, Corollary 6 of the subwords note. On the right, an edge
between label pairs is witnessed by *some* adjacent representatives over `P`.
Consecutive edges need not use the same representative of their common pair.
The fixed-pair theorem joins those representatives. This equivalence leaves
connectivity between distinct label pairs open. -/
theorem facet_path_iff (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hp : P ⊆ F) (hq : P ⊆ G) :
    ReflTransGen (FacetAdj a b P) F G ↔
      ReflTransGen (Relation.Map (FacetAdj a b P) labels labels) (labels F) (labels G) :=
  Pairs.facet_path_iff (p := a+b+1) (a := a) (b := b) hf hg hp hq

end SymFun.HookRibbon.Circular.Connected
