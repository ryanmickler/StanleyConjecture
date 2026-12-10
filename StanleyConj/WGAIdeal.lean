import StanleyConj.WGAIdealMatch
import StanleyConj.WGAFlat
import StanleyConj.WGADimCited
import StanleyConj.WGADense
import StanleyConj.WGAOpen

/-!
# Proposition 6.1 of the algebraic window germ note

Proves Proposition 6.1 (`prop:ideal`) of `window_germ_algebraic.tex` (called the note below) with
the paragraph before it (the case `a_T ∉ 𝒜_T`): the ideal `𝔞` and the ideal of the Zariski closure
`Π` of `Π°_dis` have the same tangent cone at `p`. The statement is `IdealLocal`
(`WGAIdealDefs.lean`).

**Sources.**
* `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished), §6, Proposition 6.1
  and its proof.
* Gangopadhyay–Rasul–Sebastian, *Irreducibility of Some Nested Hilbert Schemes*,
  arXiv:2209.09003v2, Theorem 3.8 (through `WGANested.lean`).
* The Stacks Project (version of 14 July 2026), Chapter 10, through `WGAFlatStacks.lean`.

* `aIdeal_le_piIdeal`: every element of `𝔞` vanishes on `Π°_dis`, part (ii).
* `nzd_aIdeal`, `reduced_aIdeal`: Lemma 4.2 (iii) and (ii) for `B = ℂ[𝔸]_p/𝔞`, from
  `nzdTransfer`, `reducedTransfer` and `localRegular` with the data of `WGAIdealMatch.lean`.
* `mem_piOSet_of_mem_zeroLocus`: a point of the zero set of `𝔞` with `a(y) det G(y) ≠ 0` lies in
  `Π°`.
* `idealLocal : IdealLocal`, and its form for the tangent cones, `tcAt_aIdeal_eq_piIdeal`.

The inputs: Proposition 5.2 (`denseDis`, with the cited `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`), Lemma 5.1 (`aOpen`,
`aOpenAvoid`), Lemma 4.1 (`localRegular`, from `dimLowerBound`), Lemma 4.2 (ii), (iii)
(`reducedTransfer`, `nzdTransfer`, with cited lemmas of the Stacks Project), Proposition 3.2
(`derivativeOnto`, through `linIndepMod_fEnt`), Lemma 2.1 (`calE_col_eq_zero`), `G(p) = 1`
(`ChartNum.gM_aPt`), and the Nullstellensatz of Mathlib (`vanishingIdeal_zeroLocus_eq_radical`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window IdealMatch

noncomputable section

variable (μ ν lam : YoungDiagram)

/-! ## Evaluation of the generators of `𝔞` -/

/-- The polynomial `det G` on `𝔸`. -/
def detG : MvPolynomial (AVar μ ν lam) ℂ :=
  (gM μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ)).det

theorem eval_detG (y : AVar μ ν lam → ℂ) : eval y (detG μ ν lam) = (gM μ ν lam y).det := by
  rw [detG, ChartNum.map_det', ChartNum.map_gM, ChartNum.eval_comp_X]

theorem eval_calE (y : AVar μ ν lam → ℂ) (k : Skew μ lam) (c : Cell μ) :
    eval y (calE μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) k c) =
      calE μ ν lam y k c := by
  have h := congrFun (congrFun (map_calE μ ν lam (eval y)
    (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ)) k) c
  rw [ChartNum.eval_comp_X] at h
  exact h

variable {μ} in
/-- The entries of `X_μ(z) Y_μ(z) - Y_μ(z) X_μ(z)` are the values at `z` of the generators of
`𝔠_μ`. -/
theorem eval_chartGen (z : ChartVar μ → ℂ) :
    (genMat μ .x * genMat μ .y - genMat μ .y * genMat μ .x).map (eval z) =
      mulMat μ z .x * mulMat μ z .y - mulMat μ z .y * mulMat μ z .x := by
  rw [Matrix.map_sub _ (map_sub (eval z)), Matrix.map_mul, Matrix.map_mul]
  simp only [genMat, ChartNum.map_mulMat, ChartNum.eval_comp_X]

variable {μ} in
/-- `𝔠_μ` vanishes at a point `z` of `U_μ`. -/
theorem eval_chartIdeal {z : ChartVar μ → ℂ} (hz : IsChartPoint μ z) :
    ∀ g ∈ chartIdeal μ, eval z g = 0 := by
  have hle : chartIdeal μ ≤ RingHom.ker (eval z) := by
    rw [chartIdeal, Ideal.span_le]
    rintro _ ⟨⟨b, c⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have h := congrFun (congrFun (eval_chartGen z) b) c
    rw [Matrix.map_apply] at h
    rw [h, hz, sub_self]
    rfl
  exact fun g hg => RingHom.mem_ker.mp (hle hg)

variable {μ} in
/-- A point at which `𝔠_μ` vanishes lies in `U_μ`. -/
theorem isChartPoint_of_eval {z : ChartVar μ → ℂ} (hz : ∀ g ∈ chartIdeal μ, eval z g = 0) :
    IsChartPoint μ z := by
  rw [IsChartPoint, ← sub_eq_zero, ← eval_chartGen]
  ext b c
  rw [Matrix.map_apply]
  exact hz _ (Ideal.subset_span ⟨(b, c), rfl⟩)

/-! ## Part (ii): `𝔞` vanishes on `Π°_dis` -/

/- Proof (source). The note, proof of Proposition 6.1, first sentence: "Every generator of
$\mathfrak a$ vanishes on $\Pi^\circ_{\rm dis}$." In TeX: at a point of $\Pi^\circ$, $z_1\in U_\mu$,
so $\mathfrak c_\mu$ vanishes; $\mathcal E=0$; and $(X,Y,z_2)\in\mathcal A^\circ_T$, where
$\mathfrak j$ vanishes by its definition. So $\mathfrak a$ vanishes on $\Pi^\circ$, which contains
$\Pi^\circ_{\rm dis}$. -/
/-- **Proposition 6.1, part (ii)**: every element of `𝔞` vanishes on `Π°_dis`. -/
theorem aIdeal_le_piIdeal : aIdeal μ ν lam ≤ piIdeal μ ν lam := by
  have h : aIdeal μ ν lam ≤ vanishingIdeal ℂ (piOSet μ ν lam) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
      intro y hy
      rw [aeval_eq_eval, eval_rename]
      exact eval_chartIdeal hy.2.1 g hg
    · rw [Ideal.span_le]
      rintro _ ⟨⟨k, c⟩, rfl⟩
      rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
      intro y hy
      dsimp only
      rw [aeval_eq_eval, eval_calE, hy.2.2.1]
      rfl
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
      intro y hy
      rw [aeval_eq_eval, eval_rename]
      exact mem_vanishingIdeal_iff.mp hg _ hy.2.2.2
  exact h.trans (vanishingIdeal_anti_mono fun y hy => hy.1)

/-! ## Lemma 4.2 (iii) and (ii) for `B = ℂ[𝔸]_p/𝔞` -/

variable {μ ν lam}

/-- **Lemma 4.2 (iii) for `B`**: for `μ ⊆ λ` and `(0, 0) ∈ μ`, a polynomial `u` in `(X, Y, z_2)`
that is a nonzerodivisor of
`A = ℂ[α]_{a_T}/𝔧` is a nonzerodivisor of `B = ℂ[𝔸]_p/𝔞`. From `nzdTransfer` with the data of
`WGAIdealMatch.lean`. -/
theorem nzd_aIdeal (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (u : MvPolynomial (ACoord μ ν lam) ℂ)
    (hu : ∀ g, LocMem (Aideal μ ν lam) 0 (u * g) → LocMem (Aideal μ ν lam) 0 g)
    (g : MvPolynomial (AVar μ ν lam) ℂ)
    (hg : LocMem (aIdeal μ ν lam) (aPt μ ν lam) (rename (Sum.inr ∘ Sum.inr) u * g)) :
    LocMem (aIdeal μ ν lam) (aPt μ ν lam) g := by
  rw [← locMem_rename_equiv (avarEquiv μ ν lam), aIdeal_map_eq, aPt_comp_symm] at hg ⊢
  rw [map_mul, rename_rename, avarEquiv_comp_inr_inr] at hg
  exact nzdTransfer (ACoord μ ν lam) (TPQVar μ lam) (Aideal μ ν lam) (cPQ μ lam) _
    (fEnt μ ν lam) 0 (Sum.elim 0 (pqPt μ lam)) (localRegular μ (PQVar μ lam) (pqPt μ lam)).1
    (linIndepMod_fEnt μ ν lam hle h0) u hu _ hg

/-- **Lemma 4.2 (ii) for `B`**: for `μ ⊆ λ` and `(0, 0) ∈ μ`, the ring `B = ℂ[𝔸]_p/𝔞` is reduced:
`g^N ∈ 𝔞 ℂ[𝔸]_p` implies `g ∈ 𝔞 ℂ[𝔸]_p`. From `reducedTransfer` with the data of
`WGAIdealMatch.lean`; `𝔧` is radical because it is the ideal of a set. -/
theorem reduced_aIdeal (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (g : MvPolynomial (AVar μ ν lam) ℂ)
    (N : ℕ) (hg : LocMem (aIdeal μ ν lam) (aPt μ ν lam) (g ^ N)) :
    LocMem (aIdeal μ ν lam) (aPt μ ν lam) g := by
  rw [← locMem_rename_equiv (avarEquiv μ ν lam), aIdeal_map_eq, aPt_comp_symm] at hg ⊢
  rw [map_pow] at hg
  exact reducedTransfer (ACoord μ ν lam) (TPQVar μ lam) (Aideal μ ν lam) (cPQ μ lam) _
    (fEnt μ ν lam) 0 (Sum.elim 0 (pqPt μ lam)) (localRegular μ (PQVar μ lam) (pqPt μ lam)).1
    (linIndepMod_fEnt μ ν lam hle h0) (fun _ hf => mem_Aideal_of_mem_radical hf) _ N hg

/-! ## Part (i) -/

/-- A point `y` of the zero set of `𝔞` with `det G(y) ≠ 0` and `a_v(X, Y) ≠ 0` for some `v` lies in
`Π°` (proof of Proposition 6.1: "A point `y` of the zero set of `𝔞` with `a(y) det G(y) ≠ 0` has
`z_1 ∈ U_μ`, `ℰ(y) = 0`, `(X, Y, z_2) ∈ 𝒜_T` and `a_{v_j}(X, Y) ≠ 0` for some `j`, so
`(X, Y, z_2) ∈ 𝒜°_T` by Lemma 5.1; hence `y ∈ Π°`"). -/
theorem mem_piOSet_of_mem_zeroLocus (e : Cell ν ≃ Skew μ lam) {y : AVar μ ν lam → ℂ}
    (hy : y ∈ zeroLocus ℂ (aIdeal μ ν lam)) (hG : (gM μ ν lam y).det ≠ 0)
    {v : Skew μ lam → ℂ} (hv : eval (fun w => y (.inr (.inr w))) (aPoly e v) ≠ 0) :
    y ∈ piOSet μ ν lam := by
  refine ⟨hG, ?_, ?_, ?_⟩
  · refine isChartPoint_of_eval fun g hg => ?_
    have h := hy _ (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem
      (rename (Sum.inl : ChartVar μ → AVar μ ν lam)) hg)))
    rwa [aeval_eq_eval, eval_rename] at h
  · ext k c
    have h := hy _ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨(k, c), rfl⟩)))
    dsimp only at h
    rw [aeval_eq_eval, eval_calE] at h
    exact h
  · have hz : (fun w => y (.inr (.inr w))) ∈ zeroLocus ℂ (Aideal μ ν lam) := by
      intro g hg
      have h := hy _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem
        (rename (Sum.inr ∘ Sum.inr : ACoord μ ν lam → AVar μ ν lam)) hg))
      rwa [aeval_eq_eval, eval_rename] at h
    exact (aOpen μ ν lam e _ hz).mpr ⟨v, hv⟩

/-- If `a f ∈ 𝔧` implies `f ∈ 𝔧` for every polynomial `f`, then every power `a^N` is a
nonzerodivisor of the local ring `A = ℂ[α]_{a_T}/𝔧`: `a^N g ∈ 𝔧 A` implies `g ∈ 𝔧 A`. -/
theorem locMem_of_pow_mul {a : MvPolynomial (ACoord μ ν lam) ℂ}
    (ha : ∀ f, a * f ∈ Aideal μ ν lam → f ∈ Aideal μ ν lam) (N : ℕ) (g : MvPolynomial _ ℂ)
    (hg : LocMem (Aideal μ ν lam) 0 (a ^ N * g)) : LocMem (Aideal μ ν lam) 0 g := by
  obtain ⟨h, hh, hm⟩ := hg
  refine ⟨h, hh, ?_⟩
  have key : ∀ (n : ℕ) (F : MvPolynomial (ACoord μ ν lam) ℂ),
      a ^ n * F ∈ Aideal μ ν lam → F ∈ Aideal μ ν lam := by
    intro n
    induction n with
    | zero => intro F hF; simpa using hF
    | succ n ih =>
      intro F hF
      exact ih F (ha _ (by rw [← mul_assoc, ← pow_succ']; exact hF))
  exact key N _ (by rw [mul_left_comm]; exact hm)

/- Proof (source). The note, proof of Proposition 6.1, after the first sentence. In TeX:

Let $f$ vanish on $\Pi^\circ_{\rm dis}$; by Proposition 5.2 it vanishes on $\Pi^\circ$. Fix a
bijection $e\colon B_\nu\to S$ (`nonempty_cellEquiv`), so that the polynomials $a_v=\det M_v$ are
defined. By Lemma 5.1 (`aOpenAvoid`) there is a polynomial $a$ in the ideal generated by the
$a_v$ that is a nonzerodivisor modulo $\mathfrak j$, and such that $a(z)\ne0$ implies $a_v(z)\ne0$
for some $v$. A point $y$ of the zero set of $\mathfrak a$ with $a(y)\det G(y)\ne0$ lies in
$\Pi^\circ$ (`mem_piOSet_of_mem_zeroLocus`, with Lemma 5.1 `aOpen`), so $f(y)=0$. Hence
$a\cdot\det G\cdot f$ vanishes on the zero set of $\mathfrak a$, and by the Nullstellensatz
$a^N(\det G)^Nf^N\in\mathfrak a$ for some $N$. The polynomial $a$ is a nonzerodivisor of
$A=\mathbb C[\alpha]_{a_T}/\mathfrak j$ (`locMem_of_pow_mul`), hence of
$B=\mathbb C[\mathbb A]_p/\mathfrak a$ by Lemma 4.2 (iii) (`nzd_aIdeal`); so
$(\det G)^Nf^N=0$ in $B$. Since $\det G(p)=1$ (`ChartNum.gM_aPt`), $\det G$ is a unit of $B$, and
$f^N=0$ in $B$. Since $B$ is reduced (Lemma 4.2 (ii), `reduced_aIdeal`), $f=0$ in $B$.

Departures from the note. The note chooses $a=\sum_jc_ja_{v_j}$ with complex $c_j$; here $a$ has
polynomial coefficients (Lemma 5.1 as formalized). The note assumes $a_T\in\mathcal A_T$; the
argument does not use it, since the Lean forms of Lemma 4.2 (ii), (iii) hold without it, so the
case $a_T\notin\mathcal A_T$ of the paragraph before Proposition 6.1 is included. -/
/-- **Proposition 6.1, part (i)**: for `μ ⊆ λ`, `(0, 0) ∈ μ` and `|λ| = |μ| + |ν|`, every polynomial
that vanishes on `Π°_dis` lies in the ideal that `𝔞` generates in `ℂ[𝔸]_p`. -/
theorem locMem_aIdeal_of_mem_piIdeal (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
    (hsize : lam.size = μ.size + ν.size) (f : MvPolynomial (AVar μ ν lam) ℂ)
    (hf : f ∈ piIdeal μ ν lam) : LocMem (aIdeal μ ν lam) (aPt μ ν lam) f := by
  obtain ⟨e⟩ := nonempty_cellEquiv hle hsize
  obtain ⟨a, -, -, ha_nzd, ha_pt⟩ := aOpenAvoid μ ν lam e
  have hfO : ∀ y ∈ piOSet μ ν lam, eval y f = 0 :=
    denseDis μ ν lam hle h0 hsize f fun y hy => mem_vanishingIdeal_iff.mp hf y hy
  have hF : rename (Sum.inr ∘ Sum.inr : ACoord μ ν lam → AVar μ ν lam) a * detG μ ν lam * f ∈
      (aIdeal μ ν lam).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro y hy
    rw [map_mul, map_mul, aeval_eq_eval]
    by_cases ha : eval y (rename (Sum.inr ∘ Sum.inr : ACoord μ ν lam → AVar μ ν lam) a) = 0
    · rw [ha, zero_mul, zero_mul]
    by_cases hd : eval y (detG μ ν lam) = 0
    · rw [hd, mul_zero, zero_mul]
    rw [eval_rename] at ha
    obtain ⟨v, hv⟩ := ha_pt _ ha
    rw [eval_detG] at hd
    rw [hfO y (mem_piOSet_of_mem_zeroLocus e hy hd hv), mul_zero]
  obtain ⟨N, hN⟩ := hF
  rw [mul_pow, mul_pow, mul_assoc, ← map_pow] at hN
  have h1 : LocMem (aIdeal μ ν lam) (aPt μ ν lam) (detG μ ν lam ^ N * f ^ N) :=
    nzd_aIdeal hle h0 (a ^ N) (locMem_of_pow_mul ha_nzd N) _ (LocMem.of_mem hN)
  have hdet : eval (aPt μ ν lam) (detG μ ν lam ^ N) ≠ 0 := by
    rw [map_pow, eval_detG, ChartNum.gM_aPt μ ν lam hle h0, Matrix.det_one, one_pow]
    exact one_ne_zero
  exact reduced_aIdeal hle h0 f N (LocMem.of_mul hdet h1)

/-! ## Proposition 6.1 -/

/- Proof (source). Part (i) is `locMem_aIdeal_of_mem_piIdeal`, part (ii) is `aIdeal_le_piIdeal`;
see their proof blocks. -/
/-- **Proposition 6.1** of the window germ note (`prop:ideal`), in the form `IdealLocal`: for
`μ ⊆ λ`, `(0, 0) ∈ μ` and `|λ| = |μ| + |ν|`, the ideal of the polynomials that vanish on `Π°_dis`
and the ideal `𝔞` generate the same ideal of the local ring `ℂ[𝔸]_p`. -/
theorem idealLocal : IdealLocal := fun μ ν lam hle h0 hsize =>
  ⟨locMem_aIdeal_of_mem_piIdeal hle h0 hsize, aIdeal_le_piIdeal μ ν lam⟩

/-- **The use of Proposition 6.1 in the proof of Theorem 1.2** (note lines 792–797,
`gr_p(Π) = gr(B)`): for `μ ⊆ λ`, `(0, 0) ∈ μ` and `|λ| = |μ| + |ν|`, the ideals of lowest forms
at `p` of `𝔞` and of the ideal of `Π` are equal.
From `idealLocal` and `tcLocalIdeal`. -/
theorem tcAt_aIdeal_eq_piIdeal (hle : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells)
    (hsize : lam.size = μ.size + ν.size) :
    tcAt (aIdeal μ ν lam) (aPt μ ν lam) = tcAt (piIdeal μ ν lam) (aPt μ ν lam) := by
  obtain ⟨h1, h2⟩ := idealLocal μ ν lam hle h0 hsize
  exact tcLocalIdeal _ _ _ _ h1 fun f hf => ⟨1, by simp, by rw [one_mul]; exact h2 hf⟩

end

end WGA

end UnionCorr
