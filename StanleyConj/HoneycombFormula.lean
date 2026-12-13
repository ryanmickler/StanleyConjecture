import StanleyConj.HoneycombIncidence
import StanleyConj.HoneycombRational
import StanleyConj.HoneycombTree

/-!
# The Stanley diagram of a multiplicity-one boundary

This module formalizes the binary version of the rule in
`notes/stanley_8_5/canonical_diagram/canonical_diagram.md` (6d4d077). The induction uses
`RowCollision`, the tangent inclusion in §3 of `notes/stanley_8_5/canonical_diagram/interval_rule.md`.
`StanleyConj.HoneycombProduct` proves the inclusion and applies the induction
to the diagram chosen by `boundaryTree`.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT
variable {T A B : Triple} {n : ℕ}

/-- A row vector at first weight k is realized if a union tangent has
the specified entries at all kept rows. The remaining entries are free.
At k = 0 there are no constraints. -/
def Realized (T : Triple) (l : ℕ) (v : Rows ℂ n) : ℕ → Prop
  | 0 => True
  | a+1 => ∃ z : Piece T a l, ∀ r, Kept T a l r → observe T n a l z r = v r

/-- **Row collision.** At a horizontal cut, if the same row
vector occurs through weights (i,−l) and (j,−l) on the two children,
it occurs at (i+j,−l) on the parent. This is the inclusion by separation
and collision in §3 of the honeycomb hooks note. -/
def RowCollision : Prop :=
  ∀ {n : ℕ} {T A B : Triple}, T.One → A.One → B.One → T.Fits n → Split T A B →
    ∀ (l i j : ℕ) (v : Rows ℂ n), (∀ b ≤ i, Realized A l v b) → (∀ b ≤ j, Realized B l v b) →
      Realized T l v (i+j)

/-- Coefficients of a row functional in the standard basis. -/
def coordinates (f : Dual ℂ (Rows ℂ n)) : Rows ℂ n :=
  fun r => f (Pi.single r 1)

/-- Evaluation in the coordinate basis is the bilinear dot product. -/
theorem coordinates_eval (f : Dual ℂ (Rows ℂ n)) (u : Rows ℂ n) :
    f u = ∑ r, u r * coordinates f r := by
  have he (r : Row n) : Pi.single r (u r) = u r • (Pi.single r 1 : Rows ℂ n) := by
    ext i
    simp [Pi.single_apply]
  calc
    f u = f (∑ r, Pi.single r (u r)) := by rw [Finset.univ_sum_single]
    _ = _ := by simp only [map_sum, he, map_smul, smul_eq_mul, coordinates]

/-- The free-axis convention is equivalent to annihilating the
geometric relations. The converse uses ordinary double annihilation. -/
theorem mem_flag_iff (T : Triple) (l k : ℕ) (f : Dual ℂ (Rows ℂ n)) :
    f ∈ flag (fun a => geometric n T a l) k ↔ Realized T l (coordinates f) k := by
  cases k with
  | zero => simp [flag, Realized]
  | succ a =>
    rw [flag, Realized, Submodule.mem_dualAnnihilator]
    constructor
    · intro h
      have he : f.comp (eligible ℂ n T a l).subtype ∈ LinearMap.range (rowDual T n a l) := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
          (W := LinearMap.range (rowDual T n a l))]
        exact (Submodule.mem_dualAnnihilator _).mpr fun u hu => h _ ⟨u,hu,rfl⟩
      obtain ⟨z,hz⟩ := he
      refine ⟨z,?_⟩
      rintro ⟨s,i⟩ hi
      rw [← rowDual_unit z s i hi,hz]
      simp [unitRow, coordinates]
    · rintro ⟨z,hz⟩ u hu
      rw [coordinates_eval, ← (mem_geometric.mp hu).2 z]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : Kept T a l r
      · rw [hz r hr]
      · rw [geometric_le _ _ _ _ hu r hr,zero_mul,zero_mul]

/-- For a child where the comparison is known, all smaller first
weights of a realized row are available for the expansion at that center. -/
theorem realized_through (t : Tree n T) (h : ∀ a l, relations ℂ t a l = geometric n T a l)
    {i l : ℕ} {f : Dual ℂ (Rows ℂ n)}
    (hf : f ∈ flag (fun a => geometric n T a l) i) :
    ∀ b ≤ i, Realized T l (coordinates f) b := by
  intro b hb
  rw [← mem_flag_iff]
  cases b with
  | zero => simp [flag]
  | succ b =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [flag, ← h] at hf ⊢
      exact Submodule.dualAnnihilator_anti (relations_mono ℂ t l (Nat.le_of_succ_le_succ hb)) hf

/-- The geometric relations of two already evaluated children are
nested by the purely combinatorial shift lemma. The only geometric
input for the next split is the common-vector inclusion. -/
theorem collision_of_children (hc : RowCollision) (ht : T.One) (ft : T.Fits n)
    (cut : Split T A B) (x : Tree n A) (y : Tree n B)
    (hx : ∀ a l, relations ℂ x a l = geometric n A a l)
    (hy : ∀ a l, relations ℂ y a l = geometric n B a l) :
    CollisionAt n T A B := by
  intro l
  refine ⟨?_,?_,?_⟩
  · simp_rw [← hx]; exact relations_mono ℂ x l
  · simp_rw [← hy]; exact relations_mono ℂ y l
  · intro a i j he f hf
    have hv := hc ht x.one y.one ft cut l i j (coordinates f)
      (realized_through x hx hf.1) (realized_through y hy hf.2)
    rw [he] at hv
    exact (mem_flag_iff T l (a+1) f).mpr hv

/-- **Geometric correctness of every tree, conditional on RowCollision.**
The induction uses the diagonal calculation, the total degree test and
the signed transpose theorem. -/
theorem relations_eq_geometric (hc : RowCollision) (t : Tree n T) (a l : ℕ) :
    relations ℂ t a l = geometric n T a l := by
  induction t generalizing a l with
  | leaf h _ hs => exact (geometric_leaf h hs a l).symm
  | split h fit cut x y hx hy =>
    rw [relations, geometric_split cut h x.one y.one fit x.fits y.fits
      (collision_of_children hc h fit cut x y hx hy)]
    simp only [joint, hx, hy]
  | dual h _ x hx =>
    rw [relations, hx, geometric_dual h x.one x.fits]

/-- Every permitted choice of cuts with the same padding gives the
same greedy diagram, provided the collision inclusion holds. -/
theorem diagram_eq (hc : RowCollision) (x y : Tree n T) : diagram ℚ x = diagram ℚ y := by
  classical
  rw [diagram_rat, diagram_rat]
  have he : ∀ a l, relations ℂ x a l = relations ℂ y a l := fun a l =>
    (relations_eq_geometric hc x a l).trans (relations_eq_geometric hc y a l).symm
  unfold diagram
  congr 1
  apply Finset.filter_congr
  intro b _
  unfold isLower
  dsimp only
  rw [he]

/-- The rational codimensions are the canonical lower counts under
the collision inclusion. This statement also compares different paddings. -/
theorem lower_eq_canonical (hc : RowCollision) (t : Tree n T) (a l : ℕ) :
    lower ℚ t a l = countFromTriple T.μ T.ν T.lam (a,l) .L := by
  rw [lower_rat, lower, relations_eq_geometric hc, geometric_count t.fits t.one]

/-- **Honeycomb product formula under the one-sided collision inclusion.**
The greedy labels of any supplied tree give a weight-zero diagram for
both norm-cleared pairings. All tree operations use rational coefficients. -/
theorem common_of_rowCollision (hc : RowCollision) (t : Tree n T) :
    Common T (diagram ℚ t) := by
  rw [common_iff_tangent_rank]
  rintro ⟨a,l⟩
  exact (lower_eq_canonical hc t a l).trans (lower_count_eq_finrank t.one _)

/-- The physical Stanley diagram chosen by the binary boundary rule,
using output size as the padding bound. -/
def stanleyDiagram (T : Triple) (h : T.One) : StanleyDiagram T.μ T.ν T.lam :=
  diagram ℚ (boundaryTree T h)

/-- For every multiplicity-one triple the boundary diagram gives the
two common products if the collision inclusion holds. Existence of a
finite tree is proved separately and is not assumed here. -/
theorem stanleyDiagram_common (hc : RowCollision) (h : T.One) :
    Common T (stanleyDiagram T h) :=
  common_of_rowCollision hc (boundaryTree T h)

/-- Assuming the collision inclusion, all permutations of the effective
labels in each arm and leg class, and only these assignments, give the
common product. The number of lower labels is a rational codimension. -/
theorem common_iff_lower (hc : RowCollision) (t : Tree n T)
    (D : StanleyDiagram T.μ T.ν T.lam) :
    Common T D ↔ ∀ a l, armLegCount D (a,l) .L = lower ℚ t a l := by
  constructor
  · intro h a l
    rw [((canonical_arm_leg_counts t.one).2 D).mpr h, lower_eq_canonical hc]
  · intro h
    apply common_of_lower_count t.one D
    rintro ⟨a,l⟩
    rw [h, lower_eq_canonical hc, lower_count_eq_finrank t.one]

end UnionCorr.StanleySmooth.Honeycomb
end
