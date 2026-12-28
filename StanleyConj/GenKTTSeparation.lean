import StanleyConj.GenKTTIncidence
import StanleyConj.GenKTTTranslation
import StanleyConj.SmoothHornFixedDecomposition

/-!
# Hamiltonian separation by invariant linear forms

Section 3 of `notes/geometric_ktt/horn_separation.md` separates the rows of a
monomial triple with a Hamiltonian vector field, and detects the separation by
the symplectic pairing with motions of single columns. This module proves the
separation for a general class of tests. A test consists of a direction in the
tangent space of the three Hilbert charts and a linear form that agrees there
with the pairing with this direction. The form is invariant under horizontal
scaling and vanishes on common vertical translates of the monomial triple.

If the direction of a test is not tangent to the union, `SeparationTest.split`
gives a point of the union with the same tangent dimension as the monomial
triple whose support has two disjoint groups. The proof uses the polynomial
field of `SmoothHornField` and the determinant tests of `GenKTTIncidence`. The
two groups of rows need not be those of a prescribed Horn split.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA Module StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow
open Matrix Window.AidealAux

variable {μ ν lam : YoungDiagram}

/-- A separation test for a triple: a direction in the tangent space of the
product of the three Hilbert charts, and a linear form on all chart coordinates
that extends the symplectic pairing with this direction. The last two
conditions say that the form is invariant under horizontal doubling and
vanishes at a point supported at a single ordinate. By `fixed_decomposition`, a
horizontally fixed point of the union where the form is nonzero then has at
least two ordinates in its support. -/
structure SeparationTest (μ ν lam : YoungDiagram) where
  /-- The direction, in the coordinates of the three charts. -/
  direction : TVar μ ν lam → ℂ
  /-- The linear form on the coordinates of the three charts. -/
  form : Module.Dual ℂ (TVar μ ν lam → ℂ)
  /-- The direction satisfies the linearized equations of the three Hilbert
  charts. -/
  ambient : direction ∈ vT μ ν lam
  /-- On the tangent space of the three Hilbert charts the form is the
  symplectic pairing with the direction. -/
  pairing : ∀ z ∈ vT μ ν lam, sympT μ ν lam direction z = form z
  /-- The form does not change when all abscissas are multiplied by two. -/
  invariant : ∀ z, form (scale (xScale μ ν lam two) z) = form z
  /-- The form vanishes at every point whose relative trace is zero and which a
  common vertical translation takes to the monomial triple. -/
  punctual : ∀ z, relativeTrace μ ν lam z = 0 → ∀ P : Fin 2 → ℂ, P 0 = 0 →
    Move.triple P z = 0 → form z = 0

/-- The separation test whose direction translates the two inputs horizontally,
the first at speed |ν| and the second at speed -|μ|, and whose form is the
relative trace. It is defined for every triple. -/
def relativeTest (μ ν lam : YoungDiagram) : SeparationTest μ ν lam where
  direction := relativeX μ ν lam μ.size ν.size
  form := traceForm μ ν lam
  ambient := relativeX_mem _ _ _ _ _
  pairing _ h := symp_relativeX h
  invariant := traceForm_scale _
  punctual _ h _ _ _ := h

namespace SeparationTest

variable (D : SeparationTest μ ν lam)

/-- If the direction of a test is not tangent to the union at the monomial
point of a size-matched triple, there is a polynomial vector field that
preserves the union ideal and on whose value at that point the form is nonzero.
The monomial point need not lie on the union. -/
theorem field (hs : lam.size = μ.size + ν.size)
    (hne : D.direction ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ H : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ,
      Stable H (vanishingIdeal ℂ (unionSet μ ν lam)) ∧ D.form (eval 0 ∘ H) ≠ 0 := by
  let Ω := Matrix.toBilin'.symm (sympL μ ν lam)
  have he (x y : TVar μ ν lam → ℂ) : x ⬝ᵥ Ω *ᵥ y = sympT μ ν lam x y := by
    rw [← Matrix.toBilin'_apply']
    simp only [Ω, LinearEquiv.apply_symm_apply, sympL_apply]
  have hnd : ∀ y ∈ vT μ ν lam, (∀ x ∈ vT μ ν lam, x ⬝ᵥ Ω *ᵥ y = 0) → y = 0 :=
    fun y hy h => sympT_nondeg hy fun x hx => (he x y).symm.trans (h x hx)
  have hdim : ∀ p ∈ unionSet μ ν lam, finrank ℂ (vT μ ν lam) ≤
      2 * finrank ℂ (tanAt (unionIdeal μ ν lam) p) := by
    intro p hp
    have := tangent_lower_bound hs hp
    rw [finrank_vT]
    omega
  obtain ⟨H, hH, hV, ht⟩ := Horn.Field.exists_field Ω _ _ _ _ _ hnd
    (chartIdealT_le_unionIdeal μ ν lam) (tanAt_chartIdealT_le_vT μ ν lam) hdim
    (fun _ hp x hx y hy =>
      (he x y).trans (SmoothLag.sympT_eq_zero_of_mem_unionSet hs hp hx hy))
    D.ambient hne
  rw [he, D.pairing _ hV] at ht
  refine ⟨H, ?_, ht⟩
  intro f hf
  rw [mem_vanishingIdeal_iff]
  intro p hp
  rw [aeval_eq_eval, eval_along]
  exact mem_tanAt.mp (hH p hp) _ hf

/-- If the direction of a test is not tangent to the union at a supported
monomial triple, some horizontally fixed point of the union has a nonzero value
of the form and the same tangent dimension as the monomial triple. -/
theorem fixed_point (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    (hne : D.direction ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ q ∈ zeroLocus ℂ (unionIdeal μ ν lam), XFixedTriple q ∧ D.form q ≠ 0 ∧
      finrank ℂ (tanAt (unionIdeal μ ν lam) 0) = finrank ℂ (tanAt (unionIdeal μ ν lam) q) := by
  obtain ⟨H, hJ, hd⟩ := D.field hs hne
  let c := xScale μ ν lam two
  have hback : Set.MapsTo (scale c⁻¹) (unionSet μ ν lam) (unionSet μ ν lam) := by
    rw [show c⁻¹ = xScale μ ν lam two⁻¹ by funext i; simp [c, xScale]]
    exact mapsTo_xScale _ _ _ _
  obtain ⟨G,hg,hd',hk⟩ := restrict_field (mapsTo_xScale _ _ _ two) hback D.form
    D.invariant hJ hd
  have hp : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ (unionIdeal μ ν lam) := by
    rw [mem_zeroLocus_iff]
    intro f hf
    rw [aeval_eq_eval, eval_zero]
    exact hon f hf
  let K := vanishingIdeal ℂ (fixed (fun i => c i ≠ 1))
  have hp' : (0 : TVar μ ν lam → ℂ) ∈ zeroLocus ℂ K :=
    mem_zeroLocus_iff.mpr fun _ hf => mem_vanishingIdeal_iff.mp hf 0 (fun _ _ => rfl)
  have det : eval 0 (along G (linPoly 0 D.form)) ≠ 0 := by
    rw [eval_along, derivAt_linPoly]
    exact hd'
  obtain ⟨q,hq,hK,hn,hqD⟩ := separate_of_stable_finrank_eq hg hk hp hp' det
  rw [eval_lin] at hn
  refine ⟨q,hq,?_,hn,hqD⟩
  intro i hi
  have hci : c i ≠ 1 := (two_ne_one _).mpr hi
  have hx : X i ∈ K := mem_vanishingIdeal_iff.mpr fun z hz => by
    rw [aeval_X]
    exact hz i hci
  simpa using mem_zeroLocus_iff.mp hK _ hx

/-- **Separation at equal tangent dimension.** Let the direction of a test not
be tangent to the union at a supported size-matched triple with nonempty output.
Then some point of the union has the same tangent dimension as the monomial
triple and splits, in the sense of `FixedSplit`, into points of two smaller
triples. These have nonempty outputs, and their column heights add to those of
the original triple. -/
theorem split (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam) (hne : D.direction ∉ tanAt (unionIdeal μ ν lam) 0) :
    ∃ q ∈ zeroLocus ℂ (unionIdeal μ ν lam),
      finrank ℂ (tanAt (unionIdeal μ ν lam) 0) = finrank ℂ (tanAt (unionIdeal μ ν lam) q) ∧
      ∃ (a b c a' b' c' : YoungDiagram) (x : TVar a b c → ℂ) (y : TVar a' b' c' → ℂ),
        FixedSplit q x y := by
  obtain ⟨q, hq, hf, hn, hd⟩ := D.fixed_point hs hon hne
  refine ⟨q, hq, hd, ?_⟩
  rcases fixed_decomposition hp hq hf with ⟨P, hP, ht, ha, hb, hc⟩ | s
  · exact (hn (D.punctual _ ht P hP (Move.triple_zero hq hP ha hb hc))).elim
  · exact s

end SeparationTest
end UnionCorr.KTT
