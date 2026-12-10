import StanleyConj.WGADenseOpen

/-!
# Proposition 5.2 of the algebraic window germ note (density)

Proves that every polynomial on `𝔸` that vanishes on `Π°_dis` vanishes on `Π°` (`denseDis`). The
statement is `DenseDis` (`WGADenseDefs.lean`). It is Proposition 5.2 of `window_germ_algebraic.tex`
(called the note below).

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished), §5,
Proposition 5.2 (`prop:dense`, lines 711–747), and the result of Gangopadhyay–Rasul–Sebastian
named at the end.

The files:
* `WGADenseDefs.lean`: the statements `DenseDis`, `PiOIrreducible`, `PiDisOpen`, and the form
  `IsIrrSet` of irreducibility;
* `WGADenseAlg.lean`: irreducible subsets of `ℂ^σ` (products, permutations of coordinates, images
  under maps with denominators);
* `WGADensePoints.lean`: a point of `𝔏°_T` from distinct points of the plane;
* `WGADenseChart.lean`: step 2 of the proof, `piOIrreducible`;
* `WGADenseOpen.lean`: step 3, `piDisOpen`;
* this file: steps 1 and 4, `denseDis`.

The one outside input is the cited `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds` (`WGANested.lean`): the set `N` of the
pairs `(z_1, z_3)` of chart points with `I(z_3) ⊆ I(z_1)` is irreducible (Gangopadhyay–Rasul–
Sebastian, Theorem 3.8, with Haiman's description of the charts).
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open DenseChart DenseOpen

/-- For `ν = ∅` every point of `Π°` lies in `Π°_dis`: the chart of `ν` has the single point `z_2`
with `I(z_2) = ℂ[x, y]`. -/
theorem mem_piDisSet_of_size_eq_zero {μ ν lam : YoungDiagram} (hν : ν.size = 0)
    {y : AVar μ ν lam → ℂ} (hy : y ∈ piOSet μ ν lam) : y ∈ piDisSet μ ν lam := by
  refine ⟨hy, ?_⟩
  have hcard : Fintype.card (Cell ν) = 0 := (Fintype.card_coe _).trans hν
  haveI : IsEmpty (Cell ν) := Fintype.card_eq_zero_iff.mp hcard
  have h1 : (1 : Plane) ∈ pointIdeal ν (zTwo μ ν lam y) :=
    Ideal.subset_span (show evalPair _ _ 1 = 0 from Subsingleton.elim _ _)
  rw [Ideal.eq_top_iff_one]
  exact Ideal.mem_sup_right h1

/- Proof (source). Note, proof of Proposition 5.2 (lines 715–747). In TeX:

If $\nu=\varnothing$, the chart of $\nu$ has one point $z_2$, with $I(z_2)=R$, so
$\Pi^\circ_{\rm dis}=\Pi^\circ$ (`mem_piDisSet_of_size_eq_zero`). Let $\nu\neq\varnothing$, so
$|\mu|<|\lambda|$.

(1) $N$ is irreducible: the cited `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds` (note lines 716–723; (E3), (E6)).
(2) $\Pi^\circ$ is irreducible (`piOIrreducible`, note lines 725–734).
(3) There is a polynomial $h$ on $\mathbb A$ such that every point of $\Pi^\circ$ with $h\neq0$
lies in $\Pi^\circ_{\rm dis}$, and $h(y_0)\neq0$ for some $y_0\in\Pi^\circ_{\rm dis}$
(`piDisOpen`, note lines 736–746).
(4) Let $f$ vanish on $\Pi^\circ_{\rm dis}$. Then $fh$ vanishes on $\Pi^\circ$: at a point with
$h\neq0$ the point lies in $\Pi^\circ_{\rm dis}$ and $f=0$ there. By (2), $f$ or $h$ vanishes on
$\Pi^\circ$, and $h(y_0)\neq0$ with $y_0\in\Pi^\circ$. So $f$ vanishes on $\Pi^\circ$.

Departures: (2) and (3) are proved with irreducibility in the form "a product of two polynomials
vanishes on the set only if a factor does" (`IsIrrSet`), without a topology; the step "a nonempty
open subset of an irreducible space is dense" of the note (lines 745–746) is (4). In (3) the note's
criterion for $I(z_1)+I(z_2)=R$ (injectivity of $s\mapsto(Xs-sX_\mu(z_1),Ys-sY_\mu(z_1))$) is
replaced by the polynomial $h=\det\chi(X)$, $\chi$ the characteristic polynomial of
$X_\mu(z_1)$ (see `mem_piDis_of_hPoly`). -/
/-- **Proposition 5.2** (`prop:dense`): every polynomial on `𝔸` that vanishes on `Π°_dis` vanishes
on `Π°`. -/
theorem denseDis : DenseDis := by
  intro μ ν lam hle h0 hsize f hf y hy
  by_cases hν : ν.size = 0
  · exact hf y (mem_piDisSet_of_size_eq_zero hν hy)
  have hlt : μ.size < lam.size := by omega
  obtain ⟨h, hopen, y0, hy0, hh0⟩ := piDisOpen μ ν lam hle h0 hsize
  have hfh : ∀ y' ∈ piOSet μ ν lam, eval y' (f * h) = 0 := by
    intro y' hy'
    rw [map_mul]
    by_cases hh : eval y' h = 0
    · rw [hh, mul_zero]
    · rw [hf y' (hopen y' hy' hh), zero_mul]
  rcases piOIrreducible μ ν lam hle h0 hsize hlt f h hfh with hf' | hh'
  · exact hf' y hy
  · exact absurd (hh' y0 hy0.1) hh0

end WGA

end UnionCorr
