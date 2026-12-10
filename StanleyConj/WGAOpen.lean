import StanleyConj.WGAOpenPoint
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Lemma 5.1 of the algebraic window germ note

Proves Lemma 5.1 (`lem:open`) of `window_germ_algebraic.tex` (version of 8 December 2026, ours,
unpublished, called the note below; §5, lines 686–708). The statements are in
`WGAOpenDefs.lean`, the linear algebra at one point in `WGAOpenPoint.lean`.

* `aOpen : AOpen`: a point of the zero set of `Aideal` lies in `Aset` exactly when some `a_v` is
  nonzero at it.
* `aOpenComponents : AOpenComponents`: no minimal prime of `Aideal` contains all the `a_v`.
* `aOpenAvoid : AOpenAvoid`: the element `a` of the proof of Proposition 6.1.

## Departure from the note

The note proves that the entries of `a_v (a_v X_ν(z_2) - adj(M_v) X M_v)` vanish on `𝒜°_T`
(proof of Lemma 5.1, note lines 698–703). Here the stronger statement without the outer factor
`a_v` is proved (`relMat_mem_Aideal`): the relation `x m_c ≡ Σ_b X_ν(z_2)_{bc} m_b` modulo
`I(z_2)` of Haiman's chart gives `X M_v = M_v X_ν(z_2)` at every point of `𝒜°_T` and for every
`v` (`OpenPoint.mvOf_intertwine`). The extra factor is then
not needed, and the polynomials of `relMat` do not have it. The last sentence of the lemma, on the
components, is proved from the first direction only (every point of `𝒜°_T` has some `a_v ≠ 0`)
and the fact that `Aideal` is the vanishing ideal of `Aset`, in the language of minimal primes.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open Window OpenPoint

open scoped Matrix

noncomputable section

variable {μ ν lam : YoungDiagram}

/-- For `μ ⊆ λ` with `|λ| = |μ| + |ν|` there is a bijection between the cells of `ν` and the boxes
of `λ/μ`, so the statements of `WGAOpenDefs.lean` apply to every triple of the note. -/
theorem nonempty_cellEquiv (hle : μ ≤ lam) (hsize : lam.size = μ.size + ν.size) :
    Nonempty (Cell ν ≃ Skew μ lam) := by
  rw [← Fintype.card_eq]
  have hsub : μ.cells ⊆ lam.cells := YoungDiagram.cells_subset_iff.mpr hle
  have h1 : Fintype.card (Cell ν) = ν.size := Fintype.card_coe _
  have h2 : Fintype.card (Skew μ lam) = (lam.cells \ μ.cells).card := Fintype.card_coe _
  rw [h1, h2, Finset.card_sdiff_of_subset hsub]
  unfold YoungDiagram.size at hsize ⊢
  omega

/-! ## Evaluation at a point -/

/-- The generic matrix `X` (for `.x`) or `Y` (for `.y`), with polynomial entries, evaluated at a
point `z` is the matrix `X` or `Y` of `z` (`matAt z d`). -/
theorem map_genXY (z : ACoord μ ν lam → ℂ) (d : Dir) :
    (genXY μ ν lam d).map (eval z) = matAt z d := by
  ext k l
  simp [genXY, matAt]

theorem map_genNu (z : ACoord μ ν lam → ℂ) (d : Dir) :
    (genNu μ ν lam d).map (eval z) = mulMat ν (z ∘ Sum.inr) d := by
  ext b c
  simp only [genNu, mulMat, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp <;> rfl

/-- A ring homomorphism `f`, applied entrywise to the matrix `M_v = mvOf M e v`, gives the matrix
`M_v` of the matrices `f(M d)` and the vector `f ∘ v`. -/
theorem map_mvOf {S R R' : Type*} [Fintype S] [DecidableEq S] [CommRing R] [CommRing R']
    (f : R →+* R') (M : Dir → Matrix S S R) (e : Cell ν ≃ S) (v : S → R) :
    (mvOf M e v).map f = mvOf (fun d => (M d).map f) e (f ∘ v) := by
  ext b c
  simp only [mvOf, Matrix.map_apply, RingHom.map_mulVec, cellPow]
  rw [← RingHom.mapMatrix_apply, map_mul, map_pow, map_pow]
  rfl

/-- The matrix `mvMat e v` of polynomials (the matrix `M_v` of the generic `X`, `Y`), evaluated at
a point `z`, is the matrix `M_v` of the matrices `X`, `Y` of `z`. -/
theorem map_mvMat (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (z : ACoord μ ν lam → ℂ) :
    (mvMat e v).map (eval z) = mvOf (matAt z) e v := by
  have h1 : (fun d => (genXY μ ν lam d).map (eval z)) = matAt z := funext (map_genXY z)
  have h2 : (eval z) ∘ (fun k => C (v k)) = v := by
    funext k
    simp
  rw [mvMat, map_mvOf, h1, h2]

/-- The value of `a_v = aPoly e v` at a point `z` is `det M_v` for the matrices `X`, `Y` of `z`. -/
theorem eval_aPoly (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (z : ACoord μ ν lam → ℂ) :
    eval z (aPoly e v) = (mvOf (matAt z) e v).det := by
  rw [aPoly, RingHom.map_det, RingHom.mapMatrix_apply, map_mvMat]

theorem map_relMat (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (d : Dir)
    (z : ACoord μ ν lam → ℂ) :
    (relMat e v d).map (eval z) =
      (mvOf (matAt z) e v).det • mulMat ν (z ∘ Sum.inr) d -
        (mvOf (matAt z) e v).adjugate * (matAt z d).submatrix e e * mvOf (matAt z) e v := by
  have hsmul : ∀ (a : MvPolynomial (ACoord μ ν lam) ℂ)
      (A : Matrix (Cell ν) (Cell ν) (MvPolynomial (ACoord μ ν lam) ℂ)),
      (eval z).mapMatrix (a • A) = eval z a • (eval z).mapMatrix A := by
    intro a A
    ext b c
    simp [Matrix.smul_apply]
  rw [relMat, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, hsmul, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    ← Matrix.submatrix_map, map_genNu, map_genXY, map_mvMat, ← eval_aPoly]

theorem map_commMat (z : ACoord μ ν lam → ℂ) :
    (commMat μ ν lam).map (eval z) = matAt z .x * matAt z .y - matAt z .y * matAt z .x := by
  rw [commMat, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, map_genXY, map_genXY]

/-! ## Polynomials that vanish on `𝒜°_T` -/

/-- The entries of `XY - YX` lie in `Aideal`. -/
theorem commMat_mem_Aideal (k l : Skew μ lam) : commMat μ ν lam k l ∈ Aideal μ ν lam := by
  rw [Aideal, mem_vanishingIdeal_iff]
  intro z hz
  have h := congrFun (congrFun (map_commMat z) k) l
  rw [Matrix.map_apply] at h
  show eval z (commMat μ ν lam k l) = 0
  rw [h, hz.1, sub_self]
  rfl

/- Proof (source). Note lines 697–703, with the departure listed in the header of this file: the
entries of $a_vX_\nu(z_2)-\operatorname{adj}(M_v)XM_v$ vanish at every point of
$\mathcal A^\circ_T$. In TeX: at such a point $XM_v=M_vX_\nu(z_2)$ (`mvOf_intertwine`), so
$\operatorname{adj}(M_v)XM_v=\operatorname{adj}(M_v)M_vX_\nu(z_2)=a_vX_\nu(z_2)$. The same holds
for $Y$. -/
/-- The entries of `a_v X_ν(z_2) - adj(M_v) X M_v` and `a_v Y_ν(z_2) - adj(M_v) Y M_v` lie in
`Aideal`. -/
theorem relMat_mem_Aideal (e : Cell ν ≃ Skew μ lam) (v : Skew μ lam → ℂ) (d : Dir)
    (b c : Cell ν) : relMat e v d b c ∈ Aideal μ ν lam := by
  rw [Aideal, mem_vanishingIdeal_iff]
  intro z hz
  have h := congrFun (congrFun (map_relMat e v d z) b) c
  rw [Matrix.map_apply] at h
  show eval z (relMat e v d b c) = 0
  rw [h, Matrix.mul_assoc,
    mvOf_intertwine hz.1 hz.2.2.1 hz.2.2.2 e v d, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul, sub_self]
  rfl

/-! ## Lemma 5.1 -/

/-- Every point of `Aset` has `a_v ≠ 0` for some `v` (note lines 693–694). -/
theorem exists_aPoly_ne_zero (e : Cell ν ≃ Skew μ lam) {z : ACoord μ ν lam → ℂ}
    (hz : z ∈ Aset μ ν lam) : ∃ v : Skew μ lam → ℂ, eval z (aPoly e v) ≠ 0 := by
  obtain ⟨v, hv⟩ := hz.2.1
  exact ⟨v, by rw [eval_aPoly]; exact mvOf_det_ne_zero hz.1 hz.2.2.1 hz.2.2.2 e hv⟩

/- Proof (source). Note lines 692–707. In TeX: if $(X,Y,z_2)\in\mathcal A^\circ_T$, then for a
cyclic vector $v$ the columns $m_b(X,Y)v$, $b\in B_\nu$, are the image of the basis of the $m_b$
of $R/I(z_2)\cong\mathbb C^S$, so $a_v\neq0$ (`exists_aPoly_ne_zero`). Conversely, the entries of
$XY-YX$ (`commMat_mem_Aideal`) and of $a_vX_\nu(z_2)-\operatorname{adj}(M_v)XM_v$,
$a_vY_\nu(z_2)-\operatorname{adj}(M_v)YM_v$ (`relMat_mem_Aideal`) vanish on $\mathcal A^\circ_T$,
hence at every point of the zero set $\mathcal A_T$ of its vanishing ideal. At such a point with
$a_v\neq0$, multiplying $a_vX_\nu(z_2)=\operatorname{adj}(M_v)XM_v$ by $M_v$ on the left and
dividing by $a_v$ gives $M_vX_\nu(z_2)=XM_v$, and the same for $Y$; then `chart_of_intertwine`
gives $z_2\in U_\nu$, $v$ cyclic, and $I(z_2)$ the annihilator. The note divides by $a_v^2$
because of its extra factor $a_v$; here one division by $a_v$ suffices. -/
/-- **Lemma 5.1**, first sentence (note lines 686–687), in the form `AOpen`: for every bijection
`e : B_ν ≃ S`, a point of the zero set of `Aideal` lies in `Aset` exactly when `a_v = aPoly e v` is
nonzero there for some `v`. -/
theorem aOpen : AOpen := by
  intro μ ν lam e z hz
  refine ⟨exists_aPoly_ne_zero e, ?_⟩
  rintro ⟨v, hv⟩
  rw [eval_aPoly] at hv
  set N := mvOf (matAt z) e v with hNdef
  have hcomm : matAt z .x * matAt z .y = matAt z .y * matAt z .x := by
    rw [← sub_eq_zero, ← map_commMat]
    ext k l
    exact hz _ (commMat_mem_Aideal k l)
  have hint : ∀ d, (matAt z d).submatrix e e * N = N * mulMat ν (z ∘ Sum.inr) d := by
    intro d
    have hrel : N.det • mulMat ν (z ∘ Sum.inr) d = N.adjugate * (matAt z d).submatrix e e * N := by
      rw [← sub_eq_zero, ← map_relMat]
      ext b c
      exact hz _ (relMat_mem_Aideal e v d b c)
    have h2 : N.det • (N * mulMat ν (z ∘ Sum.inr) d) =
        N.det • ((matAt z d).submatrix e e * N) := by
      rw [← Matrix.mul_smul, hrel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    exact (smul_right_injective _ hv h2).symm
  obtain ⟨hchart, hcyc, hann⟩ := chart_of_intertwine (M := matAt z) hcomm e hv hint
  exact ⟨hcomm, hcyc, hchart, hann⟩

/-! ## The components -/

/-- `Aideal` is a radical ideal: a polynomial whose power vanishes on `Aset` vanishes on `Aset`. -/
theorem mem_Aideal_of_mem_radical {f : MvPolynomial (ACoord μ ν lam) ℂ}
    (hf : f ∈ (Aideal μ ν lam).radical) : f ∈ Aideal μ ν lam := by
  obtain ⟨n, hn⟩ := hf
  rw [Aideal, mem_vanishingIdeal_iff] at hn ⊢
  intro z hz
  have := hn z hz
  rw [map_pow] at this
  exact pow_eq_zero_iff'.mp this |>.1

/-- `Aideal` has finitely many minimal primes. -/
theorem finite_minimalPrimes_Aideal : (Aideal μ ν lam).minimalPrimes.Finite := by
  rw [Ideal.minimalPrimes_eq_comap]
  exact (minimalPrimes.finite_of_isNoetherianRing _).image _

/- Proof (source). Note lines 688–689 and 707: "every irreducible component of $\mathcal A_T$
contains a point with $a_v\neq0$ for some $v$", from "A dense open subset of a variety meets every
irreducible component". In TeX, with minimal primes in place of components: let $\mathfrak q$ be a
minimal prime of $\mathfrak j=\operatorname{Aideal}$ that contains every $a_v$. The minimal primes
of $\mathfrak j$ are finitely many, and their intersection $\mathfrak q'$ over those
$\neq\mathfrak q$ is not contained in $\mathfrak q$ (otherwise $\mathfrak q$ would contain one of
them, hence equal it by minimality). Take $g\in\mathfrak q'\setminus\mathfrak q$. Then $g\,a_v$
lies in every minimal prime, hence in $\sqrt{\mathfrak j}=\mathfrak j$, for every $v$. At a point
of $\mathcal A^\circ_T$ some $a_v$ is nonzero (first direction of the lemma), so $g$ vanishes
there; thus $g\in\mathfrak j\subseteq\mathfrak q$, a contradiction. Only the first direction of the
lemma is used. -/
/-- **Lemma 5.1**, last sentence (note lines 688–689): no minimal prime of `Aideal` contains every
`a_v`. -/
theorem aOpenComponents : AOpenComponents := by
  classical
  intro μ ν lam e 𝔮 h𝔮
  by_contra hall
  push_neg at hall
  have hfin := finite_minimalPrimes_Aideal (μ := μ) (ν := ν) (lam := lam)
  set s := hfin.toFinset.erase 𝔮 with hs
  have hprime : 𝔮.IsPrime := h𝔮.1.1
  have hnot : ¬ s.inf id ≤ 𝔮 := by
    intro hle
    obtain ⟨𝔭, h𝔭s, h𝔭le⟩ := (Ideal.IsPrime.inf_le' hprime).mp hle
    rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset] at h𝔭s
    exact h𝔭s.1 (le_antisymm h𝔭le (h𝔮.2 h𝔭s.2.1 h𝔭le))
  obtain ⟨g, hg, hg𝔮⟩ := SetLike.not_le_iff_exists.mp hnot
  have hga : ∀ v, g * aPoly e v ∈ Aideal μ ν lam := by
    intro v
    apply mem_Aideal_of_mem_radical
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro 𝔭 h𝔭
    by_cases h : 𝔭 = 𝔮
    · rw [h]
      exact 𝔮.mul_mem_left g (hall v)
    · have h𝔭s : 𝔭 ∈ s := by
        rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨h, h𝔭⟩
      exact 𝔭.mul_mem_right _ (Finset.inf_le (f := id) h𝔭s hg)
  have hg0 : g ∈ Aideal μ ν lam := by
    rw [Aideal, mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨v, hv⟩ := exists_aPoly_ne_zero e hz
    have h : eval z (g * aPoly e v) = 0 := by
      have hgv := hga v
      rw [Aideal, mem_vanishingIdeal_iff] at hgv
      exact hgv z hz
    rw [map_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hv
  exact hg𝔮 (h𝔮.1.2 hg0)

/- Proof (source). Note lines 777–782 (proof of Proposition 6.1), which choose
$a=\sum_jc_ja_{v_j}$ outside the minimal primes $\mathfrak p_1,\dots,\mathfrak p_s$, with two
facts of (E7) (lines 871–873): "a vector space over $\mathbb C$ is not a finite union of proper
subspaces", and "in a reduced Noetherian ring the zero divisors are the elements of the minimal
primes". In TeX: the
ideal $J$ generated by the $a_v$ is contained in no minimal prime of $\mathfrak j$
(`aOpenComponents`), and these are finitely many, so by prime avoidance $J$ is not contained in
their union: there is $a\in J$ outside every minimal prime. If $af\in\mathfrak j$, then $f$ lies in
every minimal prime, hence in $\sqrt{\mathfrak j}=\mathfrak j$. If all $a_v(z)=0$, then $J$ lies in
the kernel of the evaluation at $z$, so $a(z)=0$. Departure: $a$ is a combination of the $a_v$ with
polynomial coefficients, by prime avoidance (Mathlib's `Ideal.subset_union_prime`), instead of
complex coefficients. -/
/-- **The element `a` of Proposition 6.1**, from Lemma 5.1, in the form `AOpenAvoid`: for every
bijection `e : B_ν ≃ S` there is a polynomial `a` in the ideal generated by the `a_v = aPoly e v`
that lies in no minimal prime of `Aideal`, is a
nonzerodivisor modulo `Aideal`, and at whose nonzeros some `a_v` is nonzero. -/
theorem aOpenAvoid : AOpenAvoid := by
  intro μ ν lam e
  have hfin := finite_minimalPrimes_Aideal (μ := μ) (ν := ν) (lam := lam)
  set J : Ideal (MvPolynomial (ACoord μ ν lam) ℂ) := Ideal.span (Set.range (aPoly e)) with hJ
  have hnot : ¬ (J : Set (MvPolynomial (ACoord μ ν lam) ℂ)) ⊆
      ⋃ 𝔮 ∈ (↑hfin.toFinset : Set (Ideal (MvPolynomial (ACoord μ ν lam) ℂ))),
        (𝔮 : Set (MvPolynomial (ACoord μ ν lam) ℂ)) := by
    intro hsub
    obtain ⟨𝔮, h𝔮, hle⟩ := (Ideal.subset_union_prime (f := fun i => i) ⊥ ⊥
      (fun 𝔮 h𝔮 _ _ => ((Set.Finite.mem_toFinset hfin).mp h𝔮).1.1)).mp hsub
    obtain ⟨v, hv⟩ := aOpenComponents μ ν lam e 𝔮 ((Set.Finite.mem_toFinset hfin).mp h𝔮)
    exact hv (hle (Ideal.subset_span ⟨v, rfl⟩))
  obtain ⟨a, haJ, ha⟩ := Set.not_subset.mp hnot
  have ha' : ∀ 𝔮 ∈ (Aideal μ ν lam).minimalPrimes, a ∉ 𝔮 := fun 𝔮 h𝔮 h =>
    ha (Set.mem_biUnion ((Set.Finite.mem_toFinset hfin).mpr h𝔮) h)
  refine ⟨a, haJ, ha', ?_, ?_⟩
  · intro f haf
    apply mem_Aideal_of_mem_radical
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro 𝔮 h𝔮
    exact (h𝔮.1.1.mem_or_mem (h𝔮.1.2 haf)).resolve_left (ha' 𝔮 h𝔮)
  · intro z hz
    by_contra hall
    push_neg at hall
    apply hz
    have hle : J ≤ RingHom.ker (eval z) := by
      rw [hJ, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      exact hall v
    exact hle haJ

end

end WGA

end UnionCorr
