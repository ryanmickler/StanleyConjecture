import StanleyConj.MacdonaldSchubertOrbit

/-!
# Invariance of the ordered vanishing test under rotation

For the ordered operators of `marker_row.md` (17 December 2026, version
`af56f14ba8bd`), (1), the joint orbit kernel is invariant under inverse
rotation. We need the reverse implication as well: a prefix shift can
be removed by rotating the whole product.
-/

noncomputable section
open Finset MvPolynomial KnopInterp
namespace SymFun.ColumnSplit

variable {n : ℕ} {α : Fin n → ℕ} {f g : Alphabet n}

/-- The orbit test is equivalent to vanishing of the unscaled coordinates. -/
theorem orbitZero_iff : OrbitZero α f ↔ ∀ β, InOrbit α β → orderedCoordinate β f = 0 := by
  simp only [OrbitZero, scaledCoordinate, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, eval_E_self_ne_zero generic_macQ_macT, false_or]

/-- Addition preserves vanishing on the orbit. -/
theorem OrbitZero.add (hf : OrbitZero α f) (hg : OrbitZero α g) : OrbitZero α (f+g) := by
  intro β hb
  rw [map_add, hf _ hb, hg _ hb, add_zero]

/-- The zero polynomial passes every orbit test. -/
theorem OrbitZero.zero (α : Fin n → ℕ) : OrbitZero α 0 := fun _ _ => map_zero _

/-- The orbit test is linear over the plane field. -/
theorem OrbitZero.smul (hf : OrbitZero α f) (c : QQt) : OrbitZero α (c • f) := by
  intro β hb
  rw [map_smul, hf _ hb, smul_zero]

/-- A nonzero scalar can be cancelled in the orbit test. -/
theorem orbitZero_smul_iff {c : QQt} (hc : c ≠ 0) : OrbitZero α (c • f) ↔ OrbitZero α f := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹

/-- A sum of polynomials vanishing on the orbit also vanishes there. -/
theorem OrbitZero.sum {ι : Type*} {s : Finset ι} {p : ι → Alphabet n}
    (h : ∀ i ∈ s, OrbitZero α (p i)) : OrbitZero α (∑ i ∈ s, p i) := by
  intro β hb
  rw [map_sum]
  exact sum_eq_zero fun i hi => h i hi β hb

/-- Each inverse Cherednik operator acts diagonally by nonzero scalars
on the test coordinates. -/
theorem orbitZero_orderedInv (i : Fin n) : OrbitZero α (orderedInv n i f) ↔ OrbitZero α f := by
  rw [orbitZero_iff, orbitZero_iff]
  exact forall_congr' fun β => forall_congr' fun _ => by
    rw [orderedCoordinate_spectrum β i f]
    exact mul_eq_zero_iff_left (inv_ne_zero (bar_ne_zero generic_macQ_macT β i))

variable {β : Fin (n+1) → ℕ} {p : Alphabet (n+1)}

/-- Invariance in both directions under a normalized adjacent operator.
The inverse direction uses the quadratic relation. -/
theorem orbitZero_heckeBar (i : Fin n) :
    OrbitZero β (heckeBar macT i p) ↔ OrbitZero β p := by
  have step {u : Alphabet (n+1)} (h : OrbitZero β u) : OrbitZero β (heckeBar macT i u) := by
    have he := h.hecke i.val
    rw [positionHecke, heckeBarN_of_lt, LinearMap.smul_apply,
      orbitZero_smul_iff (inv_ne_zero _root_.macT_ne_zero)] at he
    exact he
  refine ⟨fun h => ?_, step⟩
  have he := (step h).add (h.smul (macT - 1))
  rw [← hecke_eq_heckeBar_add, hecke_heckeBar, orbitZero_smul_iff _root_.macT_ne_zero] at he
  exact he

/-- An entire word of normalized adjacent operators preserves the test. -/
theorem orbitZero_heckeBarWord (l : List ℕ) :
    OrbitZero β ((l.map (heckeBarN n macT)).prod p) ↔ OrbitZero β p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, heckeBarN]
    split
    · rw [orbitZero_heckeBar, ih]
    exact ih

/-- Knop's inverse rotation preserves the entire orbit kernel in both
directions. This is the first inverse eigenoperator with its left
Hecke string removed. -/
theorem orbitZero_delta : OrbitZero β (delta macQ n p) ↔ OrbitZero β p := by
  have he := orbitZero_orderedInv (α := β) (f := p) 0
  rw [orderedInv, xiInv, Module.End.mul_apply, Module.End.mul_apply, Fin.val_zero,
    hProd_self, Module.End.one_apply, AlgHom.toLinearMap_apply, hbProd,
    orbitZero_heckeBarWord] at he
  exact he

end SymFun.ColumnSplit
