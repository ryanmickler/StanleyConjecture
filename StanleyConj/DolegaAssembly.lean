import StanleyConj.DolegaSlices
import StanleyConj.DolegaExactDiagram

/-!
# The relative resolution from a diagram of endpoint modules

This file combines §§3–6 of `notes/macdonald_cumulants/schur_positivity.md` for an abstract diagram
of modules on set partitions. The hypotheses concern the endpoint modules and their refinement maps:
the modules are finite and flat over the ring of shifts, the refinement maps become isomorphisms
where the split inputs have different shifts, and there are graded projections with known Hilbert
series. The conclusion is the relative resolution of one Schur multiplicity in every bidegree.
Exactness and the finiteness of the last cokernel are proved here from those hypotheses.
-/

namespace Dolega
noncomputable section
open Dolega.Complex MvPolynomial

namespace Slices

variable {ι σ : Type} [Fintype ι] [Fintype σ]
  {A : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι)}
  {V : Bidegree → Diagram.{0,0,0} ℂ (Setoid ι)}
  {f : Setoid ι → MvPolynomial (Fin 2) ℤ}

/-- For a finite flat diagram, separated refinements suffice for both
exactness below the top and finiteness of the top degree support. The
index of a summand can record one Schur label at a fixed bidegree. -/
theorem Pieces.exact_and_support (G : Pieces A V)
    (hsize : Fintype.card ι = Fintype.card σ + 1)
    (hfin : ∀ π, Module.Finite (MvPolynomial σ ℂ) (A.obj π))
    (hflat : ∀ π, Module.Flat (MvPolynomial σ ℂ) (A.obj π))
    (u : ι → MvPolynomial σ ℂ) (hz : ∃ i, u i = 0) (hx : ∀ j, ∃ i, u i = X j)
    (hiso : Exact.IsomorphismsOnSeparation A u) :
    (∀ b, ExactBelow (d (V b)) (Fintype.card ι - 1)) ∧
    (Function.support fun b =>
      Module.finrank ℂ (Cochain (V b) (Fintype.card ι - 1) ⧸
        boundaries (d (V b)) (Fintype.card ι - 1))).Finite := by
  let := Exact.finite_cochain A hfin (Fintype.card σ)
  rw [hsize, Nat.add_sub_cancel]
  exact graded_of_contractions (d A) G.retracts
    (fun _ c => d_d A c) (fun i _ => Exact.flat_cochain A hflat i)
    (Exact.d_eq_zero_of_no_chains A (Exact.no_chains_above_top hsize))
    (Exact.contractsOffOrigin_of_localizedCuts A
      (Exact.localizedCuts_of_separation A u hz hx hiso))

/-- The relative resolution (5) constructed from hypotheses on the endpoint modules alone. The
numerators are those of the Hilbert series of the graded pieces. -/
def Pieces.resolution [∀ b π, FiniteDimensional ℂ ((V b).obj π)]
    (G : Pieces A V)
    (hsize : Fintype.card ι = Fintype.card σ + 1)
    (hfin : ∀ π, Module.Finite (MvPolynomial σ ℂ) (A.obj π))
    (hflat : ∀ π, Module.Flat (MvPolynomial σ ℂ) (A.obj π))
    (u : ι → MvPolynomial σ ℂ) (hz : ∃ i, u i = 0) (hx : ∀ j, ∃ i, u i = X j)
    (hiso : Exact.IsomorphismsOnSeparation A u)
    (hnum : ∀ π, HasNumerator (Fintype.card ι - 1)
      (fun b => Module.finrank ℂ ((V b).obj π)) (f π)) :
    RelativeResolution f :=
  let h := G.exact_and_support hsize hfin hflat u hz hx hiso
  Chains.relativeResolution V hnum h.1 h.2

end Slices
end
end Dolega
