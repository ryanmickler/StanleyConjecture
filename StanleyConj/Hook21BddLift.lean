import StanleyConj.Hook21BddAttain

/-!
# The unique balanced lift at both minimum costs

Section 4 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026) specifies
the two exponents of a projected demand. Here we recover the endpoints
from the common total, and show that for an integral demand any
representation of a positive multiple attaining the two minima gives
that same multiple of its lift.
-/

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {m n : ℕ}

/-- Projection to the interior vertices omits row `m` and column zero. -/
def trim (m : ℕ) : Demands (m+1) →+ Demands m where
  toFun p := (fun i => p.1 i.castSucc, fun i => p.2 i.succ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The path depends only on the projected demands. -/
theorem interior_congr {p q : Demands (m + 2)} (h : trim (m+1) p = trim (m+1) q) :
    interior m p = interior m q := by
  have hu : ∀ k : Fin (m+1), p.1 k.castSucc = q.1 k.castSucc :=
    congrFun (congrArg Prod.fst h)
  have hv : ∀ k : Fin (m+1), p.2 k.succ = q.2 k.succ :=
    congrFun (congrArg Prod.snd h)
  clear h
  induction m with
  | zero =>
    rw [interior, interior]
    exact congrArg₂ Path.pair (hu 0) (hv 0)
  | succ m ih =>
    rw [interior, interior, hu]
    congr 1
    · exact ih (fun k => hu k.castSucc) (fun k => hv k.castSucc)
    · exact hv (Fin.last _)

/-- Complete the two sides of the vector independently to total `δ`. -/
def complete (r : Demands m) (δ : ℤ) : Demands (m + 1) :=
  (Fin.lastCases (δ - ∑ i, r.1 i) r.1, Fin.cases (δ - ∑ i, r.2 i) r.2)

/-- Completion keeps every interior entry. -/
theorem trim_complete (r : Demands m) (δ : ℤ) : trim m (complete r δ) = r := by
  ext i <;> simp [trim, complete]

/-- The two sums of the completed vector equal the prescribed total. -/
theorem complete_totals (r : Demands m) (δ : ℤ) :
    Balanced (complete r δ) ∧ total (complete r δ) = δ := by
  have hu : (∑ i, (complete r δ).1 i) = δ := by
    rw [Fin.sum_univ_castSucc]
    simp [complete]
  have hv : (∑ i, (complete r δ).2 i) = δ := by
    rw [Fin.sum_univ_succ]
    simp [complete]
  exact ⟨hu.trans hv.symm, hu⟩

/-- On the balanced lattice, the projection and common total determine
both endpoints. -/
theorem balanced_ext {p q : Demands (m + 1)} (hp : Balanced p) (hq : Balanced q)
    (hr : trim m p = trim m q) (ht : total p = total q) : p = q := by
  have hu : ∀ k : Fin m, p.1 k.castSucc = q.1 k.castSucc := congrFun (congrArg Prod.fst hr)
  have hv : ∀ k : Fin m, p.2 k.succ = q.2 k.succ := congrFun (congrArg Prod.snd hr)
  have hs : (∑ i, p.2 i) = ∑ i, q.2 i := Eq.trans hp.symm (Eq.trans ht hq)
  unfold total at ht
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, show (∑ i, p.1 i.castSucc) =
    ∑ i : Fin m, q.1 i.castSucc from sum_congr rfl fun i _ => hu i] at ht
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, show (∑ i : Fin m, p.2 i.succ) =
    ∑ i : Fin m, q.2 i.succ from sum_congr rfl fun i _ => hv i] at hs
  exact Prod.ext (funext (Fin.lastCases (by exact add_left_cancel ht) hu))
    (funext (Fin.cases (by exact add_right_cancel hs) hv))

/-- Every projected demand has a balanced lift at the prescribed
total. It admits an integral representation attaining both minima. -/
theorem exists_lift (r : Demands (m + 1)) :
    ∃ p : Demands (m + 2), trim (m+1) p = r ∧ Balanced p ∧
      total p = target (interior m p) ∧ Represents (m+1) p (interior m p).data.T := by
  let δ := target (interior m (complete r 0))
  obtain ⟨hb, ht⟩ := complete_totals r δ
  have h : total (complete r δ) = target (interior m (complete r δ)) := by
    rw [interior_congr (p := complete r δ) (q := complete r 0) (by simp [trim_complete])]
    exact ht
  exact ⟨_, trim_complete r δ, hb, h, attain hb h⟩

/-- Dilation of the full vector multiplies every interior demand. -/
theorem interior_dilate (p : Demands (m+2)) (a : ℕ) :
    interior m (a • p) = Path.dilate a (interior m p) := by
  induction m with
  | zero => simp [interior, Path.dilate]
  | succ m ih =>
    rw [interior, interior, Path.dilate, ← ih]
    congr 1

/-- The common total scales with the vector. -/
theorem total_nsmul (p : Demands n) (a : ℕ) : total (a • p) = a * total p := by
  simp [total, mul_sum]

/-- At any integral multiple of the same projection, the costs are
bounded below by the corresponding multiples of the two minima. -/
theorem scaled_bounds {p q : Demands (m+2)} {a : ℕ} {t : ℤ}
    (hp : total p = target (interior m p)) (hq : Represents (m+1) q t)
    (h : trim (m+1) q = a • trim (m+1) p) :
    a * (interior m p).data.T ≤ t ∧
    a * ((interior m p).data.T - total p) ≤ t - total q := by
  obtain ⟨hl, hr⟩ := hq.feasible.bounds
  rw [← map_nsmul] at h
  rw [interior_congr h, interior_dilate, Path.data_dilate, Path.Data.dilate] at hl
  rw [interior_congr h, interior_dilate, Path.second_dilate] at hr
  rw [show (interior m p).data.T - total p =
      (interior m p).data.e - (interior m p).data.g by unfold target at hp; omega]
  exact ⟨hl, hr⟩

end UnionCorr.Zeta.HookFan.Lattice
