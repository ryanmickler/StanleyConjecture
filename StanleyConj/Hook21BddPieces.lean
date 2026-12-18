import StanleyConj.Hook21BddCut
import StanleyConj.Hook21BddRealization
import Mathlib.Data.Pi.Interval

/-!
# Lattice points of the half-open pieces

For §6 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), membership
records an integral demand vector at the graph exponent and rational
coordinates in the cell. After clearing all the rays the remaining
lattice points form a finite set. We bound each full coordinate by
the sum of the absolute values on the generators.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset Subdivision

variable {m : ℕ} {b : Vertex (m+1) → ℚ} {F S : Finset (Index (m+1))}
  {p : Demands (m+2)} {i : Index (m+1)}

/-- A point of the lattice graph in a cell after the differences
indexed by `S`. The two endpoint demands are included in `p`. -/
def Piece (b : Vertex (m+1) → ℚ) (F S : Finset (Index (m+1))) (p : Demands (m+2)) : Prop :=
  ∃ x, Cut (project (m+1)) b F S x ∧ Realizes x p (interior m p).data.T

/-- Membership places the full vector on the graph. -/
theorem Piece.graph (hf : Subdivision.Cell (project (m+1)) (objective m) F) (h : Piece b F S p) :
    Balanced p ∧ total p = target (interior m p) := by
  obtain ⟨x, hx, hr⟩ := h
  have ho := hf.optimal hx.assigned.1 hx.assigned.2.1
  exact ⟨hr.balanced, ((realizes_iff ho).mp hr).2.2.1⟩

/-- Any realized integral exponent with the appropriate coordinates
is the graph exponent. -/
theorem piece_of_realizes (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    {x : Index (m+1) → ℚ} {t : ℤ} (hx : Cut (project (m+1)) b F S x)
    (hr : Realizes x p t) : Piece b F S p ∧ t = (interior m p).data.T := by
  have ho := hf.optimal hx.assigned.1 hx.assigned.2.1
  have he := ((realizes_iff ho).mp hr).2.2.2
  exact ⟨⟨x, hx, he ▸ hr⟩, he⟩

/-- The displacement assigns each graph point to one and only one
minimizing support. -/
theorem unique_piece (b : Vertex (m+1) → ℚ) (hb : Balanced p)
    (ht : total p = target (interior m p)) :
    ∃! F, Subdivision.Cell (project (m+1)) (objective m) F ∧ Piece b F ∅ p := by
  obtain ⟨F, x, hf, hx, he⟩ := exists_assigned (objective m) project_surjective b
    (rational (m+1) (trim (m+1) p))
  have hr := (realizes_iff (hf.optimal hx.1 hx.2.1)).mpr ⟨hb, he, ht, rfl⟩
  refine ⟨F, ⟨hf, x, cut_empty.mpr hx, hr⟩, ?_⟩
  rintro G ⟨hg, y, hy, hr'⟩
  exact hy.assigned.unique hx hg hf (hr'.projection.trans he.symm)

/-- Where the predecessor belongs to the piece, adding its ray restores
the original graph point and increases the first exponent by its cost. -/
theorem Piece.forward (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    (hi : i ∈ F) (hn : i ∉ S) (h : Piece b F S (p - vector i)) :
    Piece b F S p ∧ (interior m (p - vector i)).data.T + cost i = (interior m p).data.T := by
  obtain ⟨x, hx, hr⟩ := h
  have hs := hr.add (realizes_atom i)
  rw [sub_add_cancel] at hs
  exact piece_of_realizes hf (hx.add hi hn) hs

/-- A difference in a new direction removes exactly those points
whose predecessor belongs to the previous region. -/
theorem piece_insert (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    (hi : i ∈ F) (hn : i ∉ S) :
    Piece b F (insert i S) p ↔ Piece b F S p ∧ ¬Piece b F S (p - vector i) := by
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨hx', hneg⟩ := (cut_insert hf.independent hi hn).mp hx
    refine ⟨⟨x, hx', hr⟩, ?_⟩
    rintro ⟨y, hy, hr'⟩
    have hs := hr'.add (realizes_atom i)
    rw [sub_add_cancel] at hs
    have he := hf.independent.unique hx'.assigned.2.1 (hy.add hi hn).assigned.2.1
      (hr.projection.trans hs.projection.symm)
    apply hneg
    rw [he, add_sub_cancel_right]
    exact hy
  · rintro ⟨⟨x, hx, hr⟩, hneg⟩
    refine ⟨x, (cut_insert hf.independent hi hn).mpr ⟨hx, ?_⟩, hr⟩
    exact fun hy => hneg (piece_of_realizes hf hy (hr.sub (realizes_atom i))).1

/-- The coordinate at any full vertex is an integral linear functional. -/
def entry {n : ℕ} (j : Vertex n) : Demands n →+ ℤ where
  toFun p := coord p j
  map_zero' := by cases j <;> rfl
  map_add' p q := coord_add p q j

/-- A uniform bound on a linear functional over the closed unit
parallelepiped. -/
theorem Piece.bound (h : Piece b F F p) (f : Demands (m+2) →+ ℤ) :
    |f p| ≤ ∑ i : Index (m+1), |f (vector i)| := by
  obtain ⟨x, hx, hr⟩ := h
  have he := hr.evaluate hx.assigned.1 f
  have hq : |(f p : ℚ)| ≤ ∑ i : Index (m+1), |(f (vector i) : ℚ)| := by
    rw [← he, price, Fintype.linearCombination_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (hx.bounds i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx.bounds i).2
  exact_mod_cast hq

/-- Only finitely many integral demands belong to the half-open
parallelepiped, with no assumption on its lattice index. -/
theorem finite_piece (b : Vertex (m+1) → ℚ) (F : Finset (Index (m+1))) :
    {p | Piece b F F p}.Finite := by
  let M := fun j : Vertex (m+2) => ∑ i : Index (m+1), |entry j (vector i)|
  refine Set.Finite.of_injOn (f := coord) ?_ ?_ (Set.finite_Icc (-M) M)
  · intro p hp
    exact ⟨fun j => (abs_le.mp (Piece.bound hp (entry j))).1,
      fun j => (abs_le.mp (Piece.bound hp (entry j))).2⟩
  · intro p _ q _ he
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun i => congrFun he (.inr i))

end UnionCorr.Zeta.HookFan.Lattice
