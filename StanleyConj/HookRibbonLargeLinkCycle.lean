import StanleyConj.HookRibbonLargeLinkEnds
import StanleyConj.HookRibbonLargeLinkHexagon
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Large bipartite links with at most three choices on each side

The common link argument for GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, Theorem 7, §6, "Two disks", and *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `8709e14`, §5
(unpublished). Interiority and opposite signs imply degree two. Counting
completing pairs on both sides forces the use of all six switches.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {E Z : Type*} [DecidableEq E] {X : Finset (Finset E)} {M : Machine E Z}
  {T F G : Finset E} {x y : E} {d : ℕ}

/-- Every facet above this face is obtained by adding a completing pair. -/
theorem pair_of_facet (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hf : F ∈ X) (sub : T ⊆ F) :
    ∃ x y, Joins X T x y ∧ F = insert y (insert x T) := by
  have hc : (F \ T).card = 2 := by rw [card_sdiff_of_subset sub, pure _ hf]; omega
  obtain ⟨x, y, ne, e⟩ := card_eq_two.mp hc
  have nx := (mem_sdiff.mp (e.symm ▸ mem_insert_self x {y} : x ∈ F \ T)).2
  have ny := (mem_sdiff.mp (show y ∈ F \ T by rw [e]; simp)).2
  have eq : F = insert y (insert x T) := by
    calc
      F = F \ T ∪ T := (sdiff_union_of_subset sub).symm
      _ = _ := by rw [e, insert_comm y]; simp
  exact ⟨x, y, ⟨ne, nx, ny, eq ▸ hf⟩, eq⟩

/-- Over an interior face each link vertex has exactly two neighbours,
provided the two alternative repairs at a ridge have opposite signs. -/
theorem degree_two (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hi : Interior X T) (opp : M.Opposite X) (hx : x ∈ vertices X T) :
    ∃ y z, y ≠ z ∧ ∀ u, Joins X T x u ↔ u = y ∨ u = z := by
  obtain ⟨y, py⟩ := partner pure ht hx
  obtain ⟨z, ne, pz⟩ := py.alternative pure hi
  refine ⟨y, z, ne, fun u => ⟨fun pu => ?_, ?_⟩⟩
  · by_contra! h
    have a := py.opposite pz ne opp
    have b := pu.opposite py h.1 opp
    have c := pu.opposite pz h.2 opp
    tauto
  · rintro (rfl | rfl) <;> assumption

/-- A labelling by the two triples of possible repairs, with one site
from each triple in every completion. -/
structure Bipartite (X : Finset (Finset E)) (T : Finset E) where
  mark : E → Hexagon.Input
  inj : Set.InjOn mark ↑(vertices X T)
  parts : ∀ x y, Joins X T x y → (mark x).1 ≠ (mark y).1

namespace Bipartite

variable (B : Bipartite X T)

/-- The sites of a fixed part that occur in some completing pair. -/
def part (side : Bool) : Finset E :=
  (vertices X T).filter fun x => (B.mark x).1 = side

/-- Both parts have the same size by counting completing pairs. -/
theorem balance (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hi : Interior X T) (opp : M.Opposite X) :
    (B.part false).card = (B.part true).card := by
  classical
  have count (b : Bool) (x) (hx : x ∈ B.part b) :
      ((B.part (!b)).filter (Joins X T x)).card = 2 := by
    obtain ⟨xv, xb⟩ := mem_filter.mp hx
    obtain ⟨y,z,ne,p⟩ := degree_two pure ht hi opp xv
    apply card_eq_two.mpr
    refine ⟨y,z,ne,?_⟩
    ext u
    rw [mem_filter, mem_insert, mem_singleton, ← p]
    exact and_iff_right_of_imp fun hu =>
      mem_filter.mpr ⟨hu.symm.vertex, by
        have h := B.parts _ _ hu
        rw [xb] at h
        cases b <;> cases e : (B.mark u).1 <;> simp_all only [Bool.not_true, Bool.not_false,
          ne_eq, not_true_eq_false]⟩
  have a (x) (hx : x ∈ B.part false) :
      ((B.part true).bipartiteAbove (Joins X T) x).card = 2 := count false x hx
  have c (y) (hy : y ∈ B.part true) :
      ((B.part false).bipartiteBelow (Joins X T) y).card = 2 := by
    have eq : (B.part false).bipartiteBelow (Joins X T) y =
        (B.part false).filter (Joins X T y) := by
      ext u
      simp only [mem_bipartiteBelow, mem_filter]
      exact and_congr_right fun _ => ⟨Joins.symm, Joins.symm⟩
    rw [eq]
    exact count true y hy
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (Joins X T)
    (s := B.part false) (t := B.part true)
  rw [sum_congr rfl a, sum_congr rfl c] at eq
  simp at eq
  omega

/-- In a large link the two parts exhaust the six choices. This uses
only the degree computation and the injection into two triples. -/
theorem onto (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hi : Interior X T) (opp : M.Opposite X) (hv : 5 ≤ (vertices X T).card)
    (u : Hexagon.Input) : ∃ x ∈ vertices X T, B.mark x = u := by
  have sum : (B.part false).card + (B.part true).card = (vertices X T).card := by
    simpa [part] using card_filter_add_card_filter_not
      (s := vertices X T) (fun x => (B.mark x).1 = false)
  have eq := B.balance pure ht hi opp
  have im : (vertices X T).image B.mark = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn B.inj]
    have size : (univ : Finset Hexagon.Input).card = 6 := by simp [Hexagon.Input]
    omega
  exact mem_image.mp (im.symm ▸ mem_univ u : u ∈ (vertices X T).image B.mark)


/-- The two names of the omitted sites in a completion. -/
def Codes (F : Finset E) (p : Hexagon.Choice) : Prop :=
  (F \ T).image B.mark = {(false,p.1), (true,p.2)}

/-- A completion with one omission on each side has such a code. -/
theorem code (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hf : F ∈ X) (hs : T ⊆ F) : ∃ p, B.Codes F p := by
  obtain ⟨x,y,hxy,rfl⟩ := pair_of_facet pure ht hf hs
  have e : insert y (insert x T) \ T = {y,x} := by
    ext u
    simp only [mem_sdiff, mem_insert, mem_singleton]
    have := hxy.2.1
    have := hxy.2.2.1
    grind
  have diff := B.parts x y hxy
  unfold Codes
  rw [e, image_insert, image_singleton]
  cases ax : B.mark x with
  | mk a i =>
    cases ay : B.mark y with
    | mk b j =>
      rw [ax, ay] at diff
      cases a <;> cases b
      · exact (diff rfl).elim
      · exact ⟨(i,j), Finset.pair_comm ..⟩
      · exact ⟨(j,i), rfl⟩
      · exact (diff rfl).elim

/-- The names distinguish the two omitted sites and hence the full facet. -/
theorem code_inj {p : Hexagon.Choice} (hf : F ∈ X) (hg : G ∈ X) (sf : T ⊆ F)
    (sg : T ⊆ G) (cf : B.Codes F p) (cg : B.Codes G p) : F = G := by
  have e : (F \ T).image B.mark = (G \ T).image B.mark := cf.trans cg.symm
  have aux {U V : Finset E} (hu : U ∈ X) (hv : V ∈ X) (su : T ⊆ U) (sv : T ⊆ V)
      (eq : (U \ T).image B.mark = (V \ T).image B.mark) : U ⊆ V := by
    intro x hx
    by_cases h : x ∈ T
    · exact sv h
    have m : x ∈ U \ T := mem_sdiff.mpr ⟨hx,h⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp (eq ▸ mem_image_of_mem B.mark m :
      B.mark x ∈ (V \ T).image B.mark)
    obtain rfl := B.inj (sdiff_subset_vertices hv sv hy) (sdiff_subset_vertices hu su m) he
    exact (mem_sdiff.mp hy).1
  exact Subset.antisymm (aux hf hg sf sg e) (aux hg hf sg sf e.symm)

end Bipartite

/-- A two-disk representation. The geometric data are the common exterior
and cut, the order reversal for a full annulus, and the correspondence
between each completed tour and its traversal of the six inputs. -/
structure TwoDisks (M : Machine E Z) (X : Finset (Finset E)) (T : Finset E)
    extends Bipartite X T where
  exterior : Hexagon.Input → Hexagon.Input
  root : Hexagon.Input
  annulus : Hexagon.Annular exterior
  circuit : ∀ F ∈ X, T ⊆ F → ∀ p, toBipartite.Codes F p → Hexagon.Circuit exterior p
  visits : ∀ F ∈ X, T ⊆ F → ∀ p, toBipartite.Codes F p → ∀ u, u ∈ Hexagon.visits exterior root p
  signs : ∀ F ∈ X, M.PositiveOver T F → ∀ p, toBipartite.Codes F p →
    Hexagon.Positive exterior root p

namespace TwoDisks

variable (B : TwoDisks M X T)

/-- Every switch occurs in a completed circuit because the link is
bipartite, large and of degree two. -/
theorem repairs (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hi : Interior X T) (opp : M.Opposite X) (hv : 5 ≤ (vertices X T).card) :
    Hexagon.AllRepairs B.exterior := by
  intro b i
  obtain ⟨x, hx, e⟩ := B.onto pure ht hi opp hv (b,i)
  obtain ⟨F,hf,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  obtain ⟨p,hp⟩ := B.code pure ht hf hs
  refine ⟨p, ?_, B.circuit F hf hs p hp⟩
  have mem := mem_image_of_mem B.mark hx
  rw [e, show (F \ T).image B.mark = _ from hp] at mem
  cases b <;> simp [Hexagon.edge] at mem ⊢ <;> exact mem.symm

/-- The large interior link test for any representation by two disks.
This includes the separate lines and the disconnected active graph,
once their disk representations have been supplied. -/
theorem unique (B : TwoDisks M X T) (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hi : Interior X T) (opp : M.Opposite X) (hv : 5 ≤ (vertices X T).card)
    (hf : F ∈ X) (hg : G ∈ X) (pf : M.PositiveOver T F) (pg : M.PositiveOver T G) :
    F = G := by
  obtain ⟨p,cp⟩ := B.code pure ht hf pf.1
  obtain ⟨q,cq⟩ := B.code pure ht hg pg.1
  obtain rfl := Hexagon.unique B.annulus (B.repairs pure ht hi opp hv)
    (B.visits F hf pf.1 p cp) (B.visits G hg pg.1 q cq)
    (B.signs F hf pf p cp) (B.signs G hg pg q cq)
  exact B.code_inj hf hg pf.1 pg.1 cp cq

end TwoDisks

end SymFun.HookRibbon.Circular.Tours.LargeLink
