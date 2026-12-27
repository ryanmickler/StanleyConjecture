import StanleyConj.HookRibbonInitialFiltered
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Certifying a cumulative Hilbert bound by a matrix rank

An ordinary degree comparison as in Codex, `bdd_circular_heights.md` §3
at 52e4bc7 can use a subspace of explicit equations. The coefficient
matrix of any such family of bounded-degree relations gives an upper
bound on the dimension of the filtered quotient, whether or not the
relations generate.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial Module

variable {E K : Type} [Field K] [Finite E]

/-- The number of columns of the coefficient matrix through ordinary
degree `n` is the dimension of the polynomial filtration. -/
theorem finrank_degreeBall (E K : Type) [Field K] [Finite E] (n : ℕ) :
    finrank K (restrictTotalDegree E K n) = (degreeBall E n).card := by
  classical
  let D := {d : E →₀ ℕ | d.degree ≤ n}
  let : Fintype D := (Finsupp.finite_of_degree_le n).fintype
  change finrank K (restrictSupport K D) = _
  rw [finrank_eq_card_basis (basisRestrictSupport K D)]
  have e : D ≃ degreeBall E n := Equiv.subtypeEquivRight (fun _ => mem_degreeBall.symm)
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- Coefficients through degree `n`, with one row per supplied relation. -/
def relationMatrix {ι : Type} (P : ι → MvPolynomial E K) (n : ℕ) :
    Matrix ι (degreeBall E n) K :=
  Matrix.of fun i d => coeff d.val (P i)

/-- Rank-nullity bound for any family of rows in the relation space
through degree `n`. No linear independence or generation hypothesis
is required of the rows. -/
theorem filteredHilbert_add_rank_le {ι : Type} [Finite ι] (V : Submodule K (MvPolynomial E K))
    (P : ι → MvPolynomial E K) (n : ℕ) (hp : ∀ i, P i ∈ V) (hd : ∀ i, (P i).totalDegree ≤ n) :
    filteredHilbert V n + (relationMatrix P n).rank ≤ (degreeBall E n).card := by
  classical
  let T := restrictTotalDegree E K n
  let L := V.mkQ.comp T.subtype
  let C : T →ₗ[K] (degreeBall E n → K) :=
    LinearMap.pi fun d => (lcoeff K d.val).comp T.subtype
  have hs : Submodule.span K (Set.range (relationMatrix P n).row) ≤
      (LinearMap.ker L).map C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨P i,(mem_restrictTotalDegree _ _ _).mpr (hd i)⟩,?_,rfl⟩
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero V).mpr (hp i))
  have hr : (relationMatrix P n).rank ≤ finrank K (LinearMap.ker L) := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le C _)
  have he : LinearMap.range L = T.map V.mkQ := by
    rw [show L = V.mkQ.comp T.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have hh := L.finrank_range_add_finrank_ker
  rw [he] at hh
  rw [← finrank_degreeBall E K n]
  exact (Nat.add_le_add_left hr _).trans_eq hh

end SymFun.HookRibbon.Circular
