import StanleyConj.WGAFlatDefs
import StanleyConj.GeoKrullProofs
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Window germ note: the lower bound on the dimension of the chart at the monomial ideal

Proves the statement `DimLowerBound` (`WGAFlatDefs.lean`) with no `sorry`, which is what the proof of
Lemma 4.1 (`lem:reg`) of `window_germ_algebraic.tex` (called the note below) needs: that `U_μ` has
dimension at least `2m` at `0`. For a Young diagram `μ` with
`m = |μ|` cells, a finite type `γ` and `c : γ → ℂ`, the local ring
`ℂ[ChartVar μ ⊕ γ]_{(0,c)}/𝔠_μ` has Krull dimension at least `2m + |γ|`. This is the lower bound
in the proof of Fogarty's theorem (the Hilbert scheme of `m` points of the plane is smooth of
dimension `2m`), in Haiman's chart. The proof follows the note, with its geometric steps replaced
by algebra.

1. `A = ℂ[x_i, y_i, w_j]` (`i` a cell of `μ`, `j ∈ γ`), `E` the matrix of the values of the
   monomials `m_b = x^{b.2} y^{b.1}`, `b ∈ μ`, at the points `(x_i, y_i)`, `g = det E`, and
   `φ : ℂ[ChartVar μ ⊕ γ] → A[g⁻¹]` the map that sends the chart coordinate `z^d_{b,c}` to the
   entry `(b, c)` of `E⁻¹ D_d E` (`D_d` the diagonal matrix of the coordinates `d` of the points)
   and the coordinate `j ∈ γ` to `w_j`. Its kernel `P` is prime (`DimLB.Pid`).
2. `𝔠_μ ⊆ P`: `φ` sends the generic matrices `X_μ`, `Y_μ` to `E⁻¹ D_x E`, `E⁻¹ D_y E`
   (`DimLB.genMat_map_phi0`), which commute (`DimLB.chartIdeal_le_Pid`).
3. `trdeg_ℂ ℂ[ChartVar μ ⊕ γ]/P ≥ 2m + |γ|` (`DimLB.le_trdeg`): `x_i`, `y_i` are eigenvalues of
   `E⁻¹ D_x E`, `E⁻¹ D_y E`, hence roots of the images under `φ` of the characteristic
   polynomials of `X_μ`, `Y_μ` (Cayley–Hamilton). So `A` embeds into the integral closure of
   `ℂ[ChartVar μ ⊕ γ]/P` in `A[g⁻¹]`.
4. Every element of `P` vanishes at `(0, c)` (`DimLB.Pid_le_ptIdeal`). The specialization
   `x_i ↦ t · (column of i)`, `y_i ↦ t · (row of i)`, `w_j ↦ c_j` sends the chart coordinate
   `z^d_{b,c}` to `t^{1+|c|-|b|}` times the chart coordinate of the ideal of the points
   `Γ_μ = {(column, row)}`, and the latter is `0` unless `|b| ≤ |c|`
   (`DimLB.MGam_eq_zero_of_not_mem`). So the specialized coordinates are polynomials in `t` with
   value `0` at `t = 0`. The matrix `E(Γ_μ)` is invertible (`DimLB.EGam_isUnit`).
5. For a prime `P ⊇ J` of `ℂ[σ]` whose elements vanish at `p`,
   `dim ℂ[σ]_p/J ≥ trdeg_ℂ ℂ[σ]/P` (`DimLB.le_ringKrullDim_locQuot`). With a Noether
   normalization `ℂ[y_1, …, y_s] → ℂ[σ]/P` (`Geo.KrullAux.exists_noether`; `s` is the
   transcendence degree by `Geo.KrullAux.trdeg_eq_of_integral`), the chain of primes
   `(y_1 - a_1, …, y_k - a_k)`, `0 ≤ k ≤ s`, ends at the contraction of the maximal ideal `𝔐` of
   `p` in `ℂ[σ]/P`. Going down for the integral extension of the integrally closed domain `ℂ[y]`
   (Mathlib's instance in `Mathlib.RingTheory.IntegralClosure.GoingDown`, Stacks 00H8, and
   `Ideal.exists_ltSeries_of_hasGoingDown`) gives a chain of length `s` in `ℂ[σ]/P` ending at
   `𝔐`, so `ht 𝔐 ≥ s`. The local ring `ℂ[σ]_p/J` maps onto `(ℂ[σ]/P)_𝔐`, whose dimension is
   `ht 𝔐` (`IsLocalization.AtPrime.ringKrullDim_eq_height`).

The set `Ω_μ` of the note, the dimension of the fibres of a morphism, and the closure of its
image are not used: step 3 replaces the finiteness of the fibres, step 4 the closure, and step 5
the local dimension of an affine variety at a point.

**Sources.**
* `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished), proof of Lemma 4.1
  (`lem:reg`, lines 482–524).
* J. Fogarty, *Algebraic families on an algebraic surface*, Amer. J. Math. 90 (1968), 511–521,
  Theorem 2.4, and M. Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Discrete Math. 193
  (1998), 201–224, Proposition 2.4 (see `WGADimCited.lean` for the statements and pages).
* Stacks Project (version of 14 July 2026), Proposition 10.38.7 (tag 00H8, going down).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace DimLB

noncomputable section

/-! ## A chain of primes of length `s` in `ℂ[y_1, …, y_s]` ending at a point -/

section Chain

variable {s : ℕ} (a : Fin s → ℂ)

/-- The substitution `y_j ↦ a_j` for `j < k`, `y_j ↦ y_j` for `j ≥ k`. -/
def substLt (k : ℕ) : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
  aeval fun j => if (j : ℕ) < k then C (a j) else X j

/-- `substLt a (k + 1) ∘ substLt a k = substLt a (k + 1)`, checked on the variables
(`MvPolynomial.algHom_ext`). -/
theorem substLt_comp (k : ℕ) : (substLt a (k + 1)).comp (substLt a k) = substLt a (k + 1) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  simp only [AlgHom.comp_apply, substLt, aeval_X]
  by_cases hj : (j : ℕ) < k
  · rw [if_pos hj, aeval_C, if_pos (Nat.lt_succ_of_lt hj)]; rfl
  · rw [if_neg hj, aeval_X]

/-- The kernel of `substLt a k`, the ideal `(y_1 - a_1, …, y_k - a_k)`. -/
def chainIdeal (k : ℕ) : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker (substLt a k)

/-- `chainIdeal a k` is prime: it is the kernel of a map into a domain (`RingHom.ker_isPrime`). -/
instance chainIdeal.isPrime (k : ℕ) : (chainIdeal a k).IsPrime := RingHom.ker_isPrime _

/-- `chainIdeal a k < chainIdeal a (k + 1)` for `k < s`. The inclusion is `substLt_comp`; the
polynomial `y_{k+1} - a_{k+1}` lies in the second ideal and not in the first (evaluate at
`a + 1`). -/
theorem chainIdeal_lt (k : ℕ) (hk : k < s) : chainIdeal a k < chainIdeal a (k + 1) := by
  refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
  · change substLt a (k + 1) f = 0
    rw [← substLt_comp a k, AlgHom.comp_apply]
    change substLt a k f = 0 at hf
    rw [hf, map_zero]
  · have hmem : X ⟨k, hk⟩ - C (a ⟨k, hk⟩) ∈ chainIdeal a (k + 1) := by
      change substLt a (k + 1) _ = 0
      simp [substLt]
    rw [← h] at hmem
    change substLt a k _ = 0 at hmem
    have h1 : substLt a k (X ⟨k, hk⟩ - C (a ⟨k, hk⟩)) = X ⟨k, hk⟩ - C (a ⟨k, hk⟩) := by
      simp [substLt]
    rw [h1] at hmem
    have h2 := congrArg (eval fun j => a j + 1) hmem
    simp at h2

/-- `chainIdeal a s` is the maximal ideal of the point `a`, the kernel of evaluation at `a`:
`substLt a s` is evaluation at `a` followed by the inclusion of constants, and `C` is injective
(`MvPolynomial.C_eq_zero`). -/
theorem chainIdeal_top : chainIdeal a s = RingHom.ker (aeval a) := by
  have h : substLt a s = (Algebra.ofId ℂ (MvPolynomial (Fin s) ℂ)).comp (aeval a) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [substLt]
  ext f
  change substLt a s f = 0 ↔ aeval a f = 0
  rw [h, AlgHom.comp_apply]
  change C (aeval a f) = 0 ↔ _
  exact C_eq_zero

/-- The chain `chainIdeal a 0 < chainIdeal a 1 < ⋯ < chainIdeal a s` as an `LTSeries`
(`LTSeries.mk`, `Fin.strictMono_iff_lt_succ`). -/
def chainSeries : LTSeries (PrimeSpectrum (MvPolynomial (Fin s) ℂ)) :=
  LTSeries.mk s (fun i => ⟨chainIdeal a i, inferInstance⟩)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      change chainIdeal a i < chainIdeal a (i + 1)
      exact chainIdeal_lt a i i.isLt)

/-- The length of `chainSeries a` is `s`. -/
theorem chainSeries_length : (chainSeries a).length = s := rfl

/-- The last prime of `chainSeries a` is the kernel of evaluation at `a` (`chainIdeal_top`). -/
theorem chainSeries_last : (chainSeries a).last.asIdeal = RingHom.ker (aeval a) :=
  chainIdeal_top a

end Chain

/-! ## The height of the maximal ideal of a point of an affine domain -/

section Height

variable {σ : Type}

/-- Evaluation at `p` on `ℂ[σ]/P`, for an ideal `P` of polynomials that vanish at `p`
(`Ideal.Quotient.liftₐ`). -/
def evQ (P : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) (hPp : P ≤ ptIdeal p) :
    (MvPolynomial σ ℂ ⧸ P) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ P (aeval p) fun f hf => by simpa using mem_ptIdeal.1 (hPp hf)

/-- `evQ` on the class of `f` is `f(p)`. -/
theorem evQ_mk (P : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) (hPp : P ≤ ptIdeal p)
    (f : MvPolynomial σ ℂ) : evQ P p hPp (Ideal.Quotient.mk P f) = eval p f :=
  rfl

/-- **Height of the maximal ideal of a point.** For a prime `P` of `ℂ[σ]` (`σ` finite) whose
elements vanish at `p`, the maximal ideal `𝔐 = ker evQ` of `p` in `ℂ[σ]/P` has height at least
`d` whenever `d ≤ trdeg_ℂ ℂ[σ]/P`. Proof: a Noether normalization
`g : ℂ[y_1, …, y_s] → ℂ[σ]/P` (`Geo.KrullAux.exists_noether`) has `s = trdeg_ℂ ℂ[σ]/P`
(`Geo.KrullAux.trdeg_eq_of_integral`). The contraction of `𝔐` is the kernel of evaluation at
`a = evQ ∘ g ∘ y`, the last prime of `chainSeries a`, of length `s`. Since `ℂ[σ]/P` is a domain
integral over the integrally closed `ℂ[y]` (Mathlib's instance `Algebra.HasGoingDown` of
`Mathlib.RingTheory.IntegralClosure.GoingDown`), `Ideal.exists_ltSeries_of_hasGoingDown` gives a
chain of length `s` in `ℂ[σ]/P` ending at `𝔐`, and `Order.length_le_height`,
`PrimeSpectrum.height_eq_orderHeight` conclude. -/
theorem le_height_ker_evQ [Fintype σ] (P : Ideal (MvPolynomial σ ℂ)) [hP : P.IsPrime]
    (p : σ → ℂ) (hPp : P ≤ ptIdeal p) (d : ℕ)
    (hd : (d : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial σ ℂ ⧸ P)) :
    (d : ℕ∞) ≤ (RingHom.ker (evQ P p hPp)).height := by
  have : Nontrivial (MvPolynomial σ ℂ ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have hker : (RingHom.ker (evQ P p hPp)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, g, hinj, hint, -⟩ := Geo.KrullAux.exists_noether ℂ (MvPolynomial σ ℂ ⧸ P)
  have htr := Geo.KrullAux.trdeg_eq_of_integral s g hinj hint
  have hds : d ≤ s := by
    rw [htr] at hd; exact_mod_cast hd
  set a : Fin s → ℂ := fun j => evQ P p hPp (g (X j)) with ha
  have hcomp : (evQ P p hPp).comp g = aeval a := MvPolynomial.algHom_ext fun j => by
    rw [AlgHom.comp_apply, aeval_X]
  let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ P) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ P) := ⟨hint⟩
  have hlo : (RingHom.ker (evQ P p hPp)).LiesOver (chainSeries a).last.asIdeal := by
    constructor
    rw [chainSeries_last]
    ext f
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker]
    change aeval a f = 0 ↔ evQ P p hPp (g f) = 0
    rw [← hcomp]; rfl
  obtain ⟨L, hlen, hlast, -⟩ :=
    Ideal.exists_ltSeries_of_hasGoingDown (chainSeries a) (RingHom.ker (evQ P p hPp))
  calc (d : ℕ∞) ≤ s := by exact_mod_cast hds
    _ = L.length := by rw [hlen, chainSeries_length]
    _ ≤ Order.height (⟨RingHom.ker (evQ P p hPp), inferInstance⟩ :
          PrimeSpectrum (MvPolynomial σ ℂ ⧸ P)) := Order.length_le_height (le_of_eq hlast)
    _ = _ := (PrimeSpectrum.height_eq_orderHeight _).symm

/-- **From the height to the local ring.** For ideals `J ≤ P` of `ℂ[σ]`, `P` prime, whose
elements vanish at `p`, `ht 𝔐 ≤ dim ℂ[σ]_p/J` for the maximal ideal `𝔐 = ker evQ` of `p` in
`ℂ[σ]/P`. The map `ℂ[σ]_p → (ℂ[σ]/P)_𝔐` (`Localization.localRingHom`) is onto
(`IsLocalization.mk'_surjective`) and vanishes on `J`, so it factors through a surjection from
`ℂ[σ]_p/J` (`Ideal.Quotient.lift`). Then `ringKrullDim_le_of_surjective` and
`IsLocalization.AtPrime.ringKrullDim_eq_height`. -/
theorem height_le_ringKrullDim_locQuot (J P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime]
    (hJP : J ≤ P) (p : σ → ℂ) (hPp : P ≤ ptIdeal p) :
    ((RingHom.ker (evQ P p hPp)).height : WithBot ℕ∞) ≤ ringKrullDim (LocQuot J p) := by
  set Mb := RingHom.ker (evQ P p hPp)
  have : Mb.IsPrime := RingHom.ker_isPrime _
  have hc : ptIdeal p = Mb.comap (Ideal.Quotient.mk P) := by
    ext f
    rw [mem_ptIdeal, Ideal.mem_comap, RingHom.mem_ker, evQ_mk]
  let h0 := Localization.localRingHom (ptIdeal p) Mb (Ideal.Quotient.mk P) hc
  have hJ : J.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime (ptIdeal p))) ≤
      RingHom.ker h0 := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change Localization.localRingHom (ptIdeal p) Mb (Ideal.Quotient.mk P) hc _ = 0
    rw [Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 (hJP hx), map_zero]
  let h : LocQuot J p →+* Localization.AtPrime Mb :=
    Ideal.Quotient.lift _ h0 fun a ha => hJ ha
  have hsurj0 : Function.Surjective h0 := by
    intro y
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective Mb.primeCompl y
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective (t : MvPolynomial σ ℂ ⧸ P)
    have ht'' : t' ∈ (ptIdeal p).primeCompl := by
      intro hmem
      have h2 : t' ∈ Mb.comap (Ideal.Quotient.mk P) := hc ▸ hmem
      rw [Ideal.mem_comap, ht'] at h2
      exact t.2 h2
    refine ⟨IsLocalization.mk' _ a' ⟨t', ht''⟩, ?_⟩
    rw [Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext ht'
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj0 y
    exact ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.lift_mk _ _ _⟩
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Mb (Localization.AtPrime Mb)]
  exact ringKrullDim_le_of_surjective h hsurj

/-- **The general lower bound.** For ideals `J ≤ P` of `ℂ[σ]` (`σ` finite), `P` prime, and a
point `p` at which every element of `P` vanishes, the local ring `ℂ[σ]_p/J` (`LocQuot J p`) has
Krull dimension at least `d` whenever `d ≤ trdeg_ℂ ℂ[σ]/P`. It combines `le_height_ker_evQ`
and `height_le_ringKrullDim_locQuot`. -/
theorem le_ringKrullDim_locQuot [Fintype σ] (J P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime]
    (hJP : J ≤ P) (p : σ → ℂ) (hPp : P ≤ ptIdeal p) (d : ℕ)
    (hd : (d : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial σ ℂ ⧸ P)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (LocQuot J p) := by
  refine le_trans ?_ (height_le_ringKrullDim_locQuot J P hJP p hPp)
  exact_mod_cast le_height_ker_evQ P p hPp d hd

end Height

/-! ## The points `Γ_μ` and the values of the monomials on them -/

section Points

variable (μ : YoungDiagram)

/-- The coordinate `d` of the point `(c, r)` of the cell `(r, c)`: the `x`-coordinate is the
column `c`, the `y`-coordinate is the row `r`. -/
def ptc : Dir → ℕ × ℕ → ℂ
  | .x, c => c.2
  | .y, c => c.1

/-- The value of the monomial `m_n = x^{n.2} y^{n.1}` at the point of the cell `i`. -/
def monVal (n i : ℕ × ℕ) : ℂ := (i.2 : ℂ) ^ n.2 * (i.1 : ℂ) ^ n.1

/-- The function on `Γ_μ` (the points of the cells of `μ`) given by the monomial `m_n`. -/
def monVec (n : ℕ × ℕ) : Cell μ → ℂ := fun i => monVal n i.1

/-- The total degree `|n| = n.1 + n.2` of the monomial `m_n`. -/
def cdeg (n : ℕ × ℕ) : ℕ := n.1 + n.2

/-- The span of the functions `m_b` on `Γ_μ` for the cells `b` of `μ` with `|b| < k`. -/
def lowSpan (k : ℕ) : Submodule ℂ (Cell μ → ℂ) :=
  Submodule.span ℂ ((fun b : Cell μ => monVec μ b.1) '' {b | cdeg b.1 < k})

/-- `lowSpan μ k ≤ lowSpan μ l` for `k ≤ l` (`Submodule.span_mono`). -/
theorem lowSpan_mono {k l : ℕ} (h : k ≤ l) : lowSpan μ k ≤ lowSpan μ l :=
  Submodule.span_mono (Set.image_mono fun _ hb => lt_of_lt_of_le hb h)

/-- For a cell `b` with `|b| < k`, `m_b ∈ lowSpan μ k`. -/
theorem monVec_cell_mem (b : Cell μ) {k : ℕ} (hk : cdeg b.1 < k) : monVec μ b.1 ∈ lowSpan μ k :=
  Submodule.subset_span ⟨b, hk, rfl⟩

/-- The polynomial `∏_{j < N} (t - j)`. -/
def qpoly (N : ℕ) : Polynomial ℂ := ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C (j : ℂ))

/-- The polynomial `qpoly N = ∏_{j < N} (t - j)` is monic (`Polynomial.monic_prod_of_monic`). -/
theorem qpoly_monic (N : ℕ) : (qpoly N).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

/-- `qpoly N` has degree `N` (`Polynomial.natDegree_prod_of_monic`). -/
theorem qpoly_natDegree (N : ℕ) : (qpoly N).natDegree = N := by
  rw [qpoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

/-- `qpoly N` vanishes at `j` for `j < N`. -/
theorem qpoly_eval_nat (N j : ℕ) (hj : j < N) : (qpoly N).eval (j : ℂ) = 0 := by
  rw [qpoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.2 hj) (by simp)

/-- `qpoly N (t) = Σ_{j ≤ N} q_j t^j` with the coefficients `q_j` of `qpoly N`
(`Polynomial.eval_eq_sum_range'`). -/
theorem qpoly_eval_sum (N : ℕ) (t : ℂ) :
    (qpoly N).eval t = ∑ j ∈ Finset.range (N + 1), (qpoly N).coeff j * t ^ j :=
  Polynomial.eval_eq_sum_range' (by rw [qpoly_natDegree]; omega) t

/-- The coefficient of `t^N` in `qpoly N` is `1` (`Polynomial.Monic.coeff_natDegree`). -/
theorem qpoly_coeff_top (N : ℕ) : (qpoly N).coeff N = 1 := by
  have h := (qpoly_monic N).coeff_natDegree
  rwa [qpoly_natDegree] at h

/-- The polynomial `x^e ∏_{j < μ_r} (x - j) ∏_{i < r} (y - i)` vanishes on `Γ_μ`: at the point
`(c', r')` of a cell, the second product vanishes if `r' < r`, and otherwise
`c' < μ_{r'} ≤ μ_r` (`YoungDiagram.mem_iff_lt_rowLen`, `YoungDiagram.rowLen_anti`) and the first
product vanishes. -/
theorem vanish (r e : ℕ) (i : Cell μ) :
    (i.1.2 : ℂ) ^ e * (qpoly (μ.rowLen r)).eval (i.1.2 : ℂ) * (qpoly r).eval (i.1.1 : ℂ) = 0 := by
  by_cases hr : i.1.1 < r
  · rw [qpoly_eval_nat r _ hr, mul_zero]
  · have hi : i.1.2 < μ.rowLen i.1.1 := YoungDiagram.mem_iff_lt_rowLen.1 i.2
    have h2 : i.1.2 < μ.rowLen r := lt_of_lt_of_le hi (μ.rowLen_anti _ _ (not_lt.1 hr))
    rw [qpoly_eval_nat _ _ h2, mul_zero, zero_mul]

/-- **The monomials outside `μ` on `Γ_μ`.** For `(r, a) ∉ μ`, the function `m_{(r,a)}` on `Γ_μ`
lies in every submodule `S` that contains the functions `m_n` with `|n| < r + a`. Expand
`x^{a - μ_r} ∏_{j < μ_r} (x - j) ∏_{i < r} (y - i)`, which vanishes on `Γ_μ` (`vanish`) and
whose only term of degree `r + a` is `x^a y^r` (`qpoly_eval_sum`, `qpoly_coeff_top`,
`Finset.add_sum_erase`). -/
theorem monVec_outside (S : Submodule ℂ (Cell μ → ℂ)) (r a : ℕ) (hra : (r, a) ∉ μ.cells)
    (hS : ∀ n : ℕ × ℕ, cdeg n < r + a → monVec μ n ∈ S) : monVec μ (r, a) ∈ S := by
  have hN : μ.rowLen r ≤ a := by
    by_contra h
    exact hra (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 h))
  set N := μ.rowLen r
  set e := a - N
  set s := Finset.range (N + 1) ×ˢ Finset.range (r + 1)
  set f : ℕ × ℕ → (Cell μ → ℂ) := fun x =>
    ((qpoly N).coeff x.1 * (qpoly r).coeff x.2) • monVec μ (x.2, e + x.1)
  have hsum : ∑ x ∈ s, f x = 0 := by
    funext i
    have h := vanish μ r e i
    rw [qpoly_eval_sum, qpoly_eval_sum] at h
    rw [Finset.sum_apply, Pi.zero_apply, ← h, Finset.sum_product]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [f, monVec, monVal, Pi.smul_apply, smul_eq_mul, pow_add]
    ring
  have hmem : (N, r) ∈ s := Finset.mem_product.2 ⟨Finset.self_mem_range_succ N,
    Finset.self_mem_range_succ r⟩
  have htop : f (N, r) = monVec μ (r, a) := by
    simp only [f, qpoly_coeff_top, mul_one, one_smul]
    congr 2
    omega
  rw [← Finset.add_sum_erase s f hmem, htop] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  refine S.neg_mem (S.sum_mem fun x hx => S.smul_mem _ (hS _ ?_))
  obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
  rw [Finset.mem_range] at h1 h2
  simp only [cdeg]
  rcases Nat.lt_or_ge x.1 N with h | h
  · omega
  · have : x.2 ≠ r := fun h' => hne (Prod.ext (by omega) h')
    omega

/-- **Degree bound on `Γ_μ`.** For `n ∉ μ` with `|n| = k`, the function `m_n` on `Γ_μ` lies in
the span of the `m_b`, `b ∈ μ`, `|b| < k`. By strong induction on `k` (`Nat.strong_induction_on`),
from `monVec_outside`. -/
theorem monVec_mem_lowSpan_of_not_mem :
    ∀ (k : ℕ) (n : ℕ × ℕ), cdeg n = k → n ∉ μ.cells → monVec μ n ∈ lowSpan μ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hn hnot
    obtain ⟨r, a⟩ := n
    refine monVec_outside μ _ r a hnot fun n' hn' => ?_
    have hk : cdeg n' < k := by rw [← hn]; exact hn'
    by_cases hc : n' ∈ μ.cells
    · exact monVec_cell_mem μ ⟨n', hc⟩ hk
    · exact lowSpan_mono μ (le_of_lt hk) (ih _ hk n' rfl hc)

/-- For every `n`, the function `m_n` on `Γ_μ` lies in the span of the `m_b`, `b ∈ μ`,
`|b| ≤ |n|`. -/
theorem monVec_mem_lowSpan (n : ℕ × ℕ) : monVec μ n ∈ lowSpan μ (cdeg n + 1) := by
  by_cases hc : n ∈ μ.cells
  · exact monVec_cell_mem μ ⟨n, hc⟩ (Nat.lt_succ_self _)
  · exact lowSpan_mono μ (Nat.le_succ _) (monVec_mem_lowSpan_of_not_mem μ _ n rfl hc)

/-! ### The matrix of values `E(Γ_μ)` is invertible -/

/-- The span of the functions `m_b` on `Γ_μ`, `b ∈ μ`. -/
def allSpan : Submodule ℂ (Cell μ → ℂ) :=
  Submodule.span ℂ (Set.range fun b : Cell μ => monVec μ b.1)

/-- Every `m_n` lies in `allSpan μ` (`monVec_mem_lowSpan`). -/
theorem monVec_mem_allSpan (n : ℕ × ℕ) : monVec μ n ∈ allSpan μ :=
  Submodule.span_mono (Set.image_subset_range _ _) (monVec_mem_lowSpan μ n)

/-- `m_n m_{n'} = m_{n + n'}` on `Γ_μ`. -/
theorem monVec_mul (n n' : ℕ × ℕ) : monVec μ n * monVec μ n' = monVec μ (n + n') := by
  funext i
  simp only [monVec, monVal, Pi.mul_apply, Prod.fst_add, Prod.snd_add, pow_add]
  ring

/-- The monomial `m_{(0,0)} = 1` is the constant function `1` on `Γ_μ`. -/
theorem monVec_zero : monVec μ (0, 0) = 1 := by
  funext i
  simp [monVec, monVal]

/-- `allSpan μ` is closed under products (`Submodule.span_induction`, `monVec_mul`). -/
theorem mul_mem_allSpan (v w : Cell μ → ℂ) (hv : v ∈ allSpan μ) (hw : w ∈ allSpan μ) :
    v * w ∈ allSpan μ := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b', rfl⟩ := hy
      rw [monVec_mul]
      exact monVec_mem_allSpan μ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

/-- `allSpan μ` as a subalgebra of the functions on `Γ_μ` (`Submodule.toSubalgebra`). -/
def allAlg : Subalgebra ℂ (Cell μ → ℂ) :=
  (allSpan μ).toSubalgebra (monVec_zero μ ▸ monVec_mem_allSpan μ (0, 0)) (mul_mem_allSpan μ)

/-- Membership in `allAlg μ` is membership in `allSpan μ`. -/
theorem mem_allAlg {v : Cell μ → ℂ} : v ∈ allAlg μ ↔ v ∈ allSpan μ := Iff.rfl

/-- A linear function equal to `1` at the point of `i` and `0` at the point of `j`, for `j ≠ i`:
`(x - x_j)/(x_i - x_j)` if the columns differ, `(y - y_j)/(y_i - y_j)` otherwise. -/
def sepFun (i j : Cell μ) : Cell μ → ℂ :=
  if (i.1.2 : ℂ) ≠ j.1.2 then ((i.1.2 : ℂ) - j.1.2)⁻¹ • (monVec μ (0, 1) - (j.1.2 : ℂ) • 1)
  else ((i.1.1 : ℂ) - j.1.1)⁻¹ • (monVec μ (1, 0) - (j.1.1 : ℂ) • 1)

/-- `sepFun μ i j ∈ allAlg μ`. -/
theorem sepFun_mem (i j : Cell μ) : sepFun μ i j ∈ allAlg μ := by
  unfold sepFun
  split_ifs
  · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (monVec_mem_allSpan μ _)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _
  · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (monVec_mem_allSpan μ _)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _

/-- `sepFun μ i j` is `1` at `i` for `i ≠ j`: distinct cells have distinct points. -/
theorem sepFun_self (i j : Cell μ) (hij : i ≠ j) : sepFun μ i j i = 1 := by
  unfold sepFun
  split_ifs with h
  · simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, monVec, monVal]
    field_simp
  · have h1 : (i.1.1 : ℂ) - j.1.1 ≠ 0 := by
      intro h1
      apply hij
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact_mod_cast sub_eq_zero.1 h1
      · exact_mod_cast not_not.1 h
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, monVec, monVal]
    field_simp

/-- `sepFun μ i j` is `0` at `j`. -/
theorem sepFun_other (i j : Cell μ) : sepFun μ i j j = 0 := by
  unfold sepFun
  split_ifs <;> simp [monVec, monVal]

/-- The indicator function of the point of `i` is the product of the `sepFun μ i j`, `j ≠ i`,
so it lies in `allSpan μ` (`Subalgebra.prod_mem`). -/
theorem single_mem_allSpan (i : Cell μ) : Pi.single i (1 : ℂ) ∈ allSpan μ := by
  have h : Pi.single i (1 : ℂ) = ∏ j ∈ Finset.univ.erase i, sepFun μ i j := by
    funext k
    rw [Finset.prod_apply]
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same]
      exact (Finset.prod_eq_one fun j hj => sepFun_self μ k j (Finset.ne_of_mem_erase hj).symm).symm
    · rw [Pi.single_eq_of_ne hk]
      exact (Finset.prod_eq_zero (f := fun c => sepFun μ i c k)
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (sepFun_other μ i k)).symm
  rw [h]
  exact Subalgebra.prod_mem (allAlg μ) fun j _ => sepFun_mem μ i j

/-- The functions `m_b`, `b ∈ μ`, span all functions on `Γ_μ` (`single_mem_allSpan`). -/
theorem allSpan_eq_top : allSpan μ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_allSpan μ i)

/-- The matrix `E(Γ_μ)` of the values of the monomials `m_b`, `b ∈ μ` (columns), at the points of
`Γ_μ` (rows). -/
def EGam : Matrix (Cell μ) (Cell μ) ℂ := fun i b => monVal b.1 i.1

/-- **`E(Γ_μ)` is invertible** (first paragraph of the proof of Lemma 4.1 of the note): its
columns span all functions on `Γ_μ` (`allSpan_eq_top`, `Matrix.range_mulVecLin`), and a square
matrix with surjective `mulVec` is a unit (`Matrix.mulVec_surjective_iff_isUnit`). -/
theorem EGam_isUnit : IsUnit (EGam μ) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro v
  have hr : LinearMap.range (EGam μ).mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin]
    exact allSpan_eq_top μ
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 hr v
  exact ⟨w, hw⟩

/-- `det E(Γ_μ)` is a unit (`Matrix.isUnit_iff_isUnit_det`). -/
theorem EGam_det_isUnit : IsUnit (EGam μ).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (EGam_isUnit μ)

/-! ### The matrices `E(Γ_μ)⁻¹ D_d E(Γ_μ)` -/

/-- The diagonal matrix of the coordinates `d` of the points of `Γ_μ`. -/
def DGam (d : Dir) : Matrix (Cell μ) (Cell μ) ℂ := Matrix.diagonal fun i => ptc d i.1

/-- The matrix `E(Γ_μ)⁻¹ D_d E(Γ_μ)` of multiplication by `x` (or `y`) on the functions on
`Γ_μ`, in the basis `m_b`, `b ∈ μ`. -/
def MGam (d : Dir) : Matrix (Cell μ) (Cell μ) ℂ := (EGam μ)⁻¹ * DGam μ d * EGam μ

/-- `|step d c| = |c| + 1`. -/
theorem cdeg_step (d : Dir) (c : ℕ × ℕ) : cdeg (step d c) = cdeg c + 1 := by
  cases d <;> simp [cdeg, step] <;> omega

/-- `m_{step d c} = (coordinate d) · m_c` at every point. -/
theorem monVal_step (d : Dir) (c i : ℕ × ℕ) : monVal (step d c) i = ptc d i * monVal c i := by
  cases d <;> simp only [monVal, step, ptc, pow_succ] <;> ring

/-- The column `c` of `D_d E(Γ_μ)` is the function `m_{step d c}` on `Γ_μ`. -/
theorem DE_apply (d : Dir) (i c : Cell μ) :
    (DGam μ d * EGam μ) i c = monVal (step d c.1) i.1 := by
  rw [DGam, Matrix.diagonal_mul, monVal_step]
  rfl

/-- `E(Γ_μ) M_d = D_d E(Γ_μ)` (`Matrix.mul_nonsing_inv`). -/
theorem EGam_mul_MGam (d : Dir) : EGam μ * MGam μ d = DGam μ d * EGam μ := by
  rw [MGam, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ (EGam_det_isUnit μ), one_mul]

/-- For `w ∈ lowSpan μ k`, the coordinates of `w` in the basis `m_b` vanish at the cells `b'`
with `|b'| ≥ k`: `E(Γ_μ)⁻¹` sends `m_b` to the basis vector `e_b` (`Matrix.nonsing_inv_mul`),
then `Submodule.span_induction`. -/
theorem inv_mulVec_lowSpan (k : ℕ) (w : Cell μ → ℂ) (hw : w ∈ lowSpan μ k) (b' : Cell μ)
    (hb' : k ≤ cdeg b'.1) : ((EGam μ)⁻¹ *ᵥ w) b' = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    have hne : b' ≠ b := by
      rintro rfl
      exact absurd hb (not_lt.2 hb')
    have h1 : ((EGam μ)⁻¹ * EGam μ) b' b = 0 := by
      rw [Matrix.nonsing_inv_mul _ (EGam_det_isUnit μ), Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply] at h1
    rw [← h1]
    rfl
  | zero => rw [Matrix.mulVec_zero]; rfl
  | add x y _ _ hx hy => rw [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]

/-- The entry `(b', c)` of `M_d` is the coordinate `b'` of `m_{step d c}` (`DE_apply`). -/
theorem MGam_apply (d : Dir) (b' c : Cell μ) :
    MGam μ d b' c = ((EGam μ)⁻¹ *ᵥ monVec μ (step d c.1)) b' := by
  rw [MGam, mul_assoc, Matrix.mul_apply]
  simp only [DE_apply]
  rfl

/-- `E(Γ_μ)⁻¹ D_d E(Γ_μ)` has entry `0` in row `b'`, column `c` when `|b'| > |c| + 1`
(`monVec_mem_lowSpan`, `inv_mulVec_lowSpan`). -/
theorem MGam_eq_zero (d : Dir) (b' c : Cell μ) (h : cdeg c.1 + 2 ≤ cdeg b'.1) :
    MGam μ d b' c = 0 := by
  rw [MGam_apply]
  refine inv_mulVec_lowSpan μ _ _ (monVec_mem_lowSpan μ _) b' ?_
  rw [cdeg_step]; exact h

/-- If `step d c ∉ μ`, then `E(Γ_μ)⁻¹ D_d E(Γ_μ)` has entry `0` in row `b'`, column `c` when
`|b'| > |c|` (the second half of the last paragraph of the proof of Lemma 4.1 of the note;
`monVec_mem_lowSpan_of_not_mem`, `inv_mulVec_lowSpan`). -/
theorem MGam_eq_zero_of_not_mem (d : Dir) (b' c : Cell μ) (hs : step d c.1 ∉ μ.cells)
    (h : cdeg c.1 + 1 ≤ cdeg b'.1) : MGam μ d b' c = 0 := by
  rw [MGam_apply]
  refine inv_mulVec_lowSpan μ _ _ (monVec_mem_lowSpan_of_not_mem μ _ _ rfl hs) b' ?_
  rw [cdeg_step]; exact h

end Points

/-! ## The chart coordinates of the ideal of `m` points with generic coordinates -/

section Generic

variable (μ : YoungDiagram) (γ : Type)

/-- The variables of `A = ℂ[x_i, y_i, w_j]`: the coordinate `d` of the point `i` (`i` a cell of
`μ`), and the further variables `w_j`, `j ∈ γ`. -/
abbrev PVar : Type := (Dir × Cell μ) ⊕ γ

/-- The polynomial ring `A`. -/
abbrev PRing : Type := MvPolynomial (PVar μ γ) ℂ

/-- The matrix `E` of the values of the monomials `m_b`, `b ∈ μ` (columns), at the points
`(x_i, y_i)` (rows). -/
def EMat : Matrix (Cell μ) (Cell μ) (PRing μ γ) :=
  fun i b => X (.inl (.x, i)) ^ b.1.2 * X (.inl (.y, i)) ^ b.1.1

/-- The diagonal matrix `D_d` of the coordinates `d` of the points. -/
def DMat (d : Dir) : Matrix (Cell μ) (Cell μ) (PRing μ γ) :=
  Matrix.diagonal fun i => X (.inl (d, i))

/-- `g = det E`. -/
def gdet : PRing μ γ := (EMat μ γ).det

/-- The ring `A[g⁻¹]`. -/
abbrev KRing : Type := Localization.Away (gdet μ γ)

/-- `E` over `A[g⁻¹]`. -/
def EK : Matrix (Cell μ) (Cell μ) (KRing μ γ) := (EMat μ γ).map (algebraMap _ _)

/-- `D_d` over `A[g⁻¹]`. -/
def DK (d : Dir) : Matrix (Cell μ) (Cell μ) (KRing μ γ) := (DMat μ γ d).map (algebraMap _ _)

/-- The matrix `E⁻¹ D_d E` over `A[g⁻¹]`. -/
def PhiK (d : Dir) : Matrix (Cell μ) (Cell μ) (KRing μ γ) := (EK μ γ)⁻¹ * DK μ γ d * EK μ γ

/-- The map `φ` from the coordinate ring of `𝔸_μ × ℂ^γ` to `A[g⁻¹]`: it sends a chart
coordinate `z^d_{b,c}` to the entry `(b, c)` of `E⁻¹ D_d E`, and the coordinate `j ∈ γ` to
`w_j`. -/
def phi : MvPolynomial (ChartVar μ ⊕ γ) ℂ →ₐ[ℂ] KRing μ γ :=
  aeval (Sum.elim (fun v => PhiK μ γ v.1.1 v.1.2.1 v.1.2.2)
    fun j => algebraMap (PRing μ γ) (KRing μ γ) (X (.inr j)))

/-- The ideal `P = ker φ` (prime: `Pid.isPrime`). -/
def Pid : Ideal (MvPolynomial (ChartVar μ ⊕ γ) ℂ) := RingHom.ker (phi μ γ)

/-- `det (E over A[g⁻¹])` is the image of `g` (`RingHom.map_det`). -/
theorem EK_det : (EK μ γ).det = algebraMap (PRing μ γ) (KRing μ γ) (gdet μ γ) :=
  (RingHom.map_det (algebraMap (PRing μ γ) (KRing μ γ)) (EMat μ γ)).symm

/-- `det E` is a unit in `A[g⁻¹]` (`IsLocalization.Away.algebraMap_isUnit`). -/
theorem EK_det_isUnit : IsUnit (EK μ γ).det := by
  rw [EK_det]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `(A⁻¹ B A)(A⁻¹ C A) = A⁻¹ (B C) A` for a matrix `A` with invertible determinant
(`Matrix.mul_nonsing_inv_cancel_left`). -/
theorem conj_mul_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A B C : Matrix n n R) (h : IsUnit A.det) :
    (A⁻¹ * B * A) * (A⁻¹ * C * A) = A⁻¹ * (B * C) * A := by
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h]

/-- `E (E⁻¹ D_d E) = D_d E` over `A[g⁻¹]` (`Matrix.mul_nonsing_inv`). -/
theorem EK_mul_PhiK (d : Dir) : EK μ γ * PhiK μ γ d = DK μ γ d * EK μ γ := by
  rw [PhiK, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ (EK_det_isUnit μ γ), one_mul]

/-- If `step d c ∈ μ`, the column `c` of `D_d E` is the column `step d c` of `E`. -/
theorem DMat_mul_EMat (d : Dir) (i c : Cell μ) (h : step d c.1 ∈ μ.cells) :
    (DMat μ γ d * EMat μ γ) i c = EMat μ γ i ⟨step d c.1, h⟩ := by
  rw [DMat, Matrix.diagonal_mul, EMat, EMat]
  cases d <;> simp only [step, pow_succ] <;> ring

/-- The columns `c` of `E⁻¹ D_d E` with `step d c ∈ μ` are the basis vectors `e_{step d c}`
(`DMat_mul_EMat`, `Matrix.nonsing_inv_mul`). -/
theorem PhiK_of_mem (d : Dir) (b c : Cell μ) (h : step d c.1 ∈ μ.cells) :
    PhiK μ γ d b c = if b.1 = step d c.1 then 1 else 0 := by
  have h1 : ∀ i, (DK μ γ d * EK μ γ) i c = EK μ γ i ⟨step d c.1, h⟩ := by
    intro i
    rw [DK, EK, ← Matrix.map_mul, Matrix.map_apply, Matrix.map_apply, DMat_mul_EMat μ γ d i c h]
  rw [PhiK, mul_assoc, Matrix.mul_apply]
  simp only [h1]
  have h2 := congrFun (congrFun (Matrix.nonsing_inv_mul _ (EK_det_isUnit μ γ)) b) ⟨step d c.1, h⟩
  rw [Matrix.mul_apply] at h2
  rw [h2, Matrix.one_apply]
  by_cases hb : b.1 = step d c.1
  · rw [if_pos (Subtype.ext hb), if_pos hb]
  · rw [if_neg (fun h' => hb (congrArg Subtype.val h')), if_neg hb]

/-- `φ ∘ rename inl`, the map on the coordinate ring of the chart space `𝔸_μ`. -/
def phi0 : MvPolynomial (ChartVar μ) ℂ →ₐ[ℂ] KRing μ γ :=
  (phi μ γ).comp (rename Sum.inl)

/-- `φ` sends the chart coordinate `z^d_{b,c}` to the entry `(b, c)` of `E⁻¹ D_d E`. -/
theorem phi0_X (v : ChartVar μ) : phi0 μ γ (X v) = PhiK μ γ v.1.1 v.1.2.1 v.1.2.2 := by
  rw [phi0, AlgHom.comp_apply, rename_X, phi, aeval_X, Sum.elim_inl]

/-- `φ` sends the generic matrices `X_μ`, `Y_μ` (`genMat`) to `E⁻¹ D_x E`, `E⁻¹ D_y E`
(`phi0_X`, `PhiK_of_mem`). -/
theorem genMat_map_phi0 (d : Dir) : (genMat μ d).map (phi0 μ γ) = PhiK μ γ d := by
  ext b c
  rw [Matrix.map_apply, genMat, mulMat]
  by_cases h : step d c.1 ∉ μ.cells
  · rw [dif_pos h]
    exact phi0_X μ γ ⟨(d, b, c), h⟩
  · rw [dif_neg h, PhiK_of_mem μ γ d b c (not_not.1 h)]
    split_ifs <;> simp

/-- **The chart ideal lies in `P`.** `φ` sends the entries of `X_μ Y_μ - Y_μ X_μ` to those of
`(E⁻¹ D_x E)(E⁻¹ D_y E) - (E⁻¹ D_y E)(E⁻¹ D_x E) = E⁻¹ (D_x D_y - D_y D_x) E = 0`
(`genMat_map_phi0`, `conj_mul_conj`, `Matrix.diagonal_mul_diagonal`). -/
theorem chartIdeal_le_Pid :
    (chartIdeal μ).map (rename (Sum.inl : ChartVar μ → ChartVar μ ⊕ γ)) ≤ Pid μ γ := by
  rw [Ideal.map_le_iff_le_comap, chartIdeal, Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, Pid, RingHom.mem_ker]
  change phi0 μ γ _ = 0
  have hM : ∀ M : Matrix (Cell μ) (Cell μ) (MvPolynomial (ChartVar μ) ℂ),
      phi0 μ γ (M p.1 p.2) = ((phi0 μ γ).mapMatrix M) p.1 p.2 := fun M => rfl
  have hD : DK μ γ .x * DK μ γ .y = DK μ γ .y * DK μ γ .x := by
    rw [DK, DK, DMat, DMat, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have key : PhiK μ γ .x * PhiK μ γ .y = PhiK μ γ .y * PhiK μ γ .x := by
    rw [PhiK, PhiK, conj_mul_conj _ _ _ (EK_det_isUnit μ γ),
      conj_mul_conj _ _ _ (EK_det_isUnit μ γ), hD]
  rw [hM, map_sub, map_mul, map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
    genMat_map_phi0, genMat_map_phi0, key, sub_self, Matrix.zero_apply]

end Generic

/-! ## The specialization at the scaled points `t Γ_μ` -/

section Special

variable (μ : YoungDiagram) (γ : Type) (cpt : γ → ℂ)

/-- The specialization `σ_t : A → ℂ[t]`: `x_i ↦ t · (column of i)`, `y_i ↦ t · (row of i)`,
`w_j ↦ c_j`. It sends the points `(x_i, y_i)` to the points `t Γ_μ`. -/
def sigmaT : PRing μ γ →ₐ[ℂ] Polynomial ℂ :=
  aeval (Sum.elim (fun p => Polynomial.C (ptc p.1 p.2.1) * Polynomial.X)
    fun j => Polynomial.C (cpt j))

/-- `E(t Γ_μ) = E(Γ_μ) diag(t^{|b|})`, entrywise. -/
def Et : Matrix (Cell μ) (Cell μ) (Polynomial ℂ) :=
  fun i b => Polynomial.C (EGam μ i b) * Polynomial.X ^ cdeg b.1

/-- `D_d(t Γ_μ) = t D_d(Γ_μ)`. -/
def Dt (d : Dir) : Matrix (Cell μ) (Cell μ) (Polynomial ℂ) :=
  Matrix.diagonal fun i => Polynomial.C (ptc d i.1) * Polynomial.X

/-- The specialization `σ_t` sends the matrix `E` of the values of the `m_b` at the points
`(x_i, y_i)` to the matrix `E(t Γ_μ)` of their values at the scaled points `t Γ_μ`. -/
theorem EMat_map_sigmaT : (EMat μ γ).map (sigmaT μ γ cpt) = Et μ := by
  refine Matrix.ext fun i b => ?_
  simp only [Matrix.map_apply, EMat, map_mul, map_pow, sigmaT, aeval_X, Sum.elim_inl, ptc, Et,
    EGam, monVal, cdeg, mul_pow, pow_add]
  ring

/-- The specialization `σ_t` sends the diagonal matrix `D_d` of the coordinates `d` of the points
`(x_i, y_i)` to the diagonal matrix `D_d(t Γ_μ)` of the coordinates `d` of the scaled points. -/
theorem DMat_map_sigmaT (d : Dir) : (DMat μ γ d).map (sigmaT μ γ cpt) = Dt μ d := by
  rw [DMat, Matrix.diagonal_map (map_zero _), Dt]
  congr 1
  funext i
  simp [sigmaT]

/-- `E(t Γ_μ) = E(Γ_μ) · diag(t^{|b|})` as a product of matrices (`Matrix.mul_diagonal`). -/
theorem Et_eq : Et μ = (EGam μ).map Polynomial.C *
    Matrix.diagonal fun b : Cell μ => (Polynomial.X : Polynomial ℂ) ^ cdeg b.1 := by
  refine Matrix.ext fun i b => ?_
  rw [Matrix.mul_diagonal]
  rfl

/-- `det E(t Γ_μ) = det E(Γ_μ) · t^{Σ|b|} ≠ 0` (`Matrix.det_mul`, `Matrix.det_diagonal`,
`EGam_det_isUnit`). -/
theorem Et_det_ne_zero : (Et μ).det ≠ 0 := by
  rw [Et_eq, Matrix.det_mul, Matrix.det_diagonal]
  have h1 : ((EGam μ).map Polynomial.C).det = Polynomial.C (EGam μ).det :=
    (RingHom.map_det Polynomial.C (EGam μ)).symm
  rw [h1]
  exact mul_ne_zero (Polynomial.C_ne_zero.2 (EGam_det_isUnit μ).ne_zero)
    (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ Polynomial.X_ne_zero)

/-- `σ_t(g) = det E(t Γ_μ)` (`AlgHom.map_det`). -/
theorem sigmaT_gdet : sigmaT μ γ cpt (gdet μ γ) = (Et μ).det := by
  rw [gdet, AlgHom.map_det, AlgHom.mapMatrix_apply, EMat_map_sigmaT]

/-- `g = det E ≠ 0` in `A`, since `σ_t(g) ≠ 0` (`sigmaT_gdet`, `Et_det_ne_zero`). -/
theorem gdet_ne_zero : gdet μ γ ≠ 0 := fun h =>
  Et_det_ne_zero μ (by rw [← sigmaT_gdet μ γ (fun _ => 0), h, map_zero])

/-- The matrix with entry `t^{1 + |c| - |b|} (E(Γ_μ)⁻¹ D_d E(Γ_μ))_{b,c}` for `|b| ≤ |c| + 1`,
and `0` for `|b| > |c| + 1` (where that entry of `E(Γ_μ)⁻¹ D_d E(Γ_μ)` is `0`,
`MGam_eq_zero`). -/
def Zt (d : Dir) : Matrix (Cell μ) (Cell μ) (Polynomial ℂ) := fun b c =>
  if cdeg b.1 ≤ cdeg c.1 + 1 then
    Polynomial.C (MGam μ d b c) * Polynomial.X ^ (cdeg c.1 + 1 - cdeg b.1)
  else 0

/-- `E(t Γ_μ) Z_d = D_d(t Γ_μ) E(t Γ_μ)` in `ℂ[t]` (`EGam_mul_MGam`, `MGam_eq_zero`). -/
theorem Et_mul_Zt (d : Dir) : Et μ * Zt μ d = Dt μ d * Et μ := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Dt, Matrix.diagonal_mul]
  have hterm : ∀ b, Et μ i b * Zt μ d b c =
      Polynomial.C (EGam μ i b * MGam μ d b c) * Polynomial.X ^ (cdeg c.1 + 1) := by
    intro b
    simp only [Et, Zt]
    split_ifs with h
    · calc Polynomial.C (EGam μ i b) * Polynomial.X ^ cdeg b.1 *
            (Polynomial.C (MGam μ d b c) * Polynomial.X ^ (cdeg c.1 + 1 - cdeg b.1))
          = Polynomial.C (EGam μ i b) * Polynomial.C (MGam μ d b c) *
            (Polynomial.X ^ cdeg b.1 * Polynomial.X ^ (cdeg c.1 + 1 - cdeg b.1)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' h, Polynomial.C_mul]
    · simp [MGam_eq_zero μ d b c (by omega)]
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply,
    EGam_mul_MGam, DGam, Matrix.diagonal_mul, Et, Polynomial.C_mul, pow_succ]
  ring

/-- The field `ℂ(t)`. -/
abbrev LField : Type := FractionRing (Polynomial ℂ)

/-- `σ_t(g)` is a unit in `ℂ(t)` (`sigmaT_gdet`, `Et_det_ne_zero`, `IsFractionRing.injective`). -/
theorem sigmaT_gdet_unit :
    IsUnit (((algebraMap (Polynomial ℂ) (LField)).comp (sigmaT μ γ cpt).toRingHom) (gdet μ γ)) := by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigmaT_gdet]
  exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (Et_det_ne_zero μ))

/-- The ring map `τ : A[g⁻¹] → ℂ(t)` extending `σ_t` (`IsLocalization.Away.lift`). -/
def tau : KRing μ γ →+* LField :=
  IsLocalization.Away.lift (gdet μ γ) (sigmaT_gdet_unit μ γ cpt)

/-- The map `τ : A[g⁻¹] → ℂ(t)` extends `σ_t`: for `f ∈ A`, `τ(f/1)` is the image of
`σ_t(f) ∈ ℂ[t]` in `ℂ(t)` (`IsLocalization.Away.lift_eq`). -/
theorem tau_algebraMap (f : PRing μ γ) :
    tau μ γ cpt (algebraMap (PRing μ γ) (KRing μ γ) f) =
      algebraMap (Polynomial ℂ) LField (sigmaT μ γ cpt f) :=
  IsLocalization.Away.lift_eq _ _ f

/-- `τ(E⁻¹ D_d E) = Z_d`: apply `τ` to `E (E⁻¹ D_d E) = D_d E` (`EK_mul_PhiK`), compare with
`Et_mul_Zt`, and cancel the invertible matrix `E(t Γ_μ)` over `ℂ(t)`
(`Matrix.nonsing_inv_mul_cancel_left`). -/
theorem PhiK_map_tau (d : Dir) :
    (PhiK μ γ d).map (tau μ γ cpt) = (Zt μ d).map (algebraMap (Polynomial ℂ) LField) := by
  set ι := algebraMap (Polynomial ℂ) LField
  have hE : (EK μ γ).map (tau μ γ cpt) = (Et μ).map ι := by
    rw [← EMat_map_sigmaT μ γ cpt]
    ext i b
    exact tau_algebraMap μ γ cpt _
  have hD : (DK μ γ d).map (tau μ γ cpt) = (Dt μ d).map ι := by
    rw [← DMat_map_sigmaT μ γ cpt d]
    ext i b
    exact tau_algebraMap μ γ cpt _
  have h1 := congrArg (Matrix.map · (tau μ γ cpt)) (EK_mul_PhiK μ γ d)
  simp only [Matrix.map_mul, hE, hD] at h1
  have h2 := congrArg (Matrix.map · ι) (Et_mul_Zt μ d)
  simp only [Matrix.map_mul] at h2
  have hdet : IsUnit ((Et μ).map ι).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (Et_det_ne_zero μ))
  rw [← Matrix.nonsing_inv_mul_cancel_left _ ((PhiK μ γ d).map (tau μ γ cpt)) hdet, h1, ← h2,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-- The polynomials in `t` that are the coordinates of the ideal of `t Γ_μ`, and the constants
`c_j`. -/
def zt : ChartVar μ ⊕ γ → Polynomial ℂ :=
  Sum.elim (fun v => Zt μ v.1.1 v.1.2.1 v.1.2.2) fun j => Polynomial.C (cpt j)

/-- `τ ∘ φ = (ℂ[t] → ℂ(t)) ∘ (evaluation at z(t))`, checked on constants and variables
(`MvPolynomial.ringHom_ext`, `PhiK_map_tau`, `tau_algebraMap`). -/
theorem tau_comp_phi :
    (tau μ γ cpt).comp (phi μ γ).toRingHom =
      (algebraMap (Polynomial ℂ) LField).comp (aeval (zt μ γ cpt)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [phi, aeval_C, aeval_C, IsScalarTower.algebraMap_apply ℂ (PRing μ γ) (KRing μ γ),
      tau_algebraMap, AlgHom.commutes]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, phi, aeval_X, zt]
    cases v with
    | inl v =>
      simp only [Sum.elim_inl]
      exact congrFun (congrFun (PhiK_map_tau μ γ cpt v.1.1) v.1.2.1) v.1.2.2
    | inr j =>
      simp only [Sum.elim_inr]
      rw [tau_algebraMap]
      simp [sigmaT]

/-- At `t = 0`, `z(t)` is the point `(0, c)`: a chart coordinate `z^d_{b,c}` (`step d c ∉ μ`)
gives `t^{1 + |c| - |b|} M_{b,c}`, with exponent at least `1` for `|b| ≤ |c|` and with
`M_{b,c} = 0` for `|b| = |c| + 1` (`MGam_eq_zero_of_not_mem`). -/
theorem zt_eval_zero (v : ChartVar μ ⊕ γ) :
    (zt μ γ cpt v).eval 0 = Sum.elim (0 : ChartVar μ → ℂ) cpt v := by
  cases v with
  | inl v =>
    show (Zt μ v.1.1 v.1.2.1 v.1.2.2).eval 0 = 0
    unfold Zt
    split_ifs with h1
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases h2 : cdeg v.1.2.1.1 ≤ cdeg v.1.2.2.1
      · rw [zero_pow (by omega), mul_zero]
      · rw [MGam_eq_zero_of_not_mem μ v.1.1 v.1.2.1 v.1.2.2 v.2 (by omega), zero_mul]
    · exact Polynomial.eval_zero
  | inr j => simp [zt]

/-- **The point `(0, c)` lies in the zero set of `P`.** For `f ∈ P = ker φ`, `τ(φ(f)) = 0` is
the image in `ℂ(t)` of `f(z(t)) ∈ ℂ[t]` (`tau_comp_phi`), so `f(z(t)) = 0`
(`IsFractionRing.injective`), and its value at `t = 0` is `f(0, c)` (`MvPolynomial.comp_aeval`,
`zt_eval_zero`). -/
theorem Pid_le_ptIdeal : Pid μ γ ≤ ptIdeal (Sum.elim 0 cpt) := by
  intro f hf
  have h1 : (tau μ γ cpt).comp (phi μ γ).toRingHom f = 0 := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Pid, RingHom.mem_ker] at hf
    rw [hf, map_zero]
  rw [tau_comp_phi, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  have h2 : aeval (zt μ γ cpt) f = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) LField)).1 h1
  have h3 : eval (Sum.elim 0 cpt) f = (aeval (zt μ γ cpt) f).eval 0 := by
    have := congrArg (fun φ => φ f)
      (MvPolynomial.comp_aeval (R := ℂ) (zt μ γ cpt) (Polynomial.aeval (0 : ℂ)))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
    have hfun : (fun v => (zt μ γ cpt v).eval 0) = Sum.elim (0 : ChartVar μ → ℂ) cpt :=
      funext (zt_eval_zero μ γ cpt)
    rw [this, hfun]
    rfl
  rw [mem_ptIdeal, h3, h2, Polynomial.eval_zero]

end Special

/-! ## Eigenvalues are roots of the characteristic polynomial -/

section Eigen

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- For a left eigenvector `v` of `N` with eigenvalue `l`, `v p(N) = p(l) v` for every polynomial
`p` (`Polynomial.induction_on`, `Matrix.vecMul_vecMul`). -/
theorem vecMul_aeval (N : Matrix n n R) (v : n → R) (l : R) (h : v ᵥ* N = l • v)
    (p : Polynomial R) : v ᵥ* Polynomial.aeval N p = Polynomial.aeval l p • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    funext j
    simp [Polynomial.aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.vecMul_diagonal, mul_comm]
  | add p q hp hq => rw [map_add, map_add, Matrix.vecMul_add, hp, hq, add_smul]
  | monomial k a hk =>
    have e : Polynomial.C a * Polynomial.X ^ (k + 1) =
        Polynomial.C a * Polynomial.X ^ k * Polynomial.X := by ring
    rw [e]
    generalize Polynomial.C a * Polynomial.X ^ k = q at hk ⊢
    rw [map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.vecMul_vecMul, hk,
      Matrix.smul_vecMul, h, smul_smul]

/-- An eigenvalue `l` of `N` with a left eigenvector `v` that has an entry `1` is a root of the
characteristic polynomial of `N` (Cayley–Hamilton, `Matrix.aeval_self_charpoly`, and
`vecMul_aeval`). -/
theorem aeval_charpoly_of_eigen (N : Matrix n n R) (v : n → R) (l : R) (h : v ᵥ* N = l • v)
    (j : n) (hj : v j = 1) : Polynomial.aeval l N.charpoly = 0 := by
  have h1 := vecMul_aeval N v l h N.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.vecMul_zero] at h1
  have h2 := congrFun h1 j
  rw [Pi.zero_apply, Pi.smul_apply, hj, smul_eq_mul, mul_one] at h2
  exact h2.symm

end Eigen

/-! ## The transcendence degree of `ℂ[𝔸_μ × ℂ^γ]/P` -/

section Trdeg

variable (μ : YoungDiagram) (γ : Type)

/-- `A[g⁻¹]` is a domain, since `g ≠ 0` (`gdet_ne_zero`, `IsLocalization.isDomain_localization`). -/
instance KRing.isDomain : IsDomain (KRing μ γ) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (gdet_ne_zero μ γ))

/-- `P = ker φ` is prime: `φ` maps into a domain (`RingHom.ker_isPrime`). -/
instance Pid.isPrime : (Pid μ γ).IsPrime := RingHom.ker_isPrime _

/-- The row `i` of `E` is a left eigenvector of `E⁻¹ D_d E` with eigenvalue the coordinate `d` of
the point `i` (`EK_mul_PhiK`, `Matrix.diagonal_mul`). -/
theorem rowE_eigen (d : Dir) (i : Cell μ) :
    (fun b => EK μ γ i b) ᵥ* PhiK μ γ d =
      algebraMap (PRing μ γ) (KRing μ γ) (X (.inl (d, i))) • fun b => EK μ γ i b := by
  funext b
  have h := congrFun (congrFun (EK_mul_PhiK μ γ d) i) b
  rw [Matrix.mul_apply, DK, DMat, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul] at h
  rw [Pi.smul_apply, smul_eq_mul, ← h]
  rfl

/-- The coordinate `d` of the point `i` is a root of the characteristic polynomial of
`E⁻¹ D_d E`: the row `i` of `E` is a left eigenvector (`rowE_eigen`) with entry `m_{(0,0)} = 1`
at the cell `(0, 0)` (`YoungDiagram.up_left_mem`), and `aeval_charpoly_of_eigen`. -/
theorem chartCharpoly_root (d : Dir) (i : Cell μ) :
    Polynomial.aeval (algebraMap (PRing μ γ) (KRing μ γ) (X (.inl (d, i))))
      (PhiK μ γ d).charpoly = 0 := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ μ.cells := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  refine aeval_charpoly_of_eigen _ _ _ (rowE_eigen μ γ d i) ⟨(0, 0), h00⟩ ?_
  simp [EK, EMat]

/-- **Transcendence degree.** `trdeg_ℂ ℂ[ChartVar μ ⊕ γ]/P ≥ 2|μ| + |γ|`. The quotient embeds into
`A[g⁻¹]` (`Ideal.kerLiftAlg`, `Ideal.kerLiftAlg_injective`). The images of the `x_i`, `y_i` are
integral over it: they are roots of the images of the monic characteristic polynomials of `X_μ`,
`Y_μ` (`chartCharpoly_root`, `Matrix.charpoly_map`, `genMat_map_phi0`). The `w_j` lie in it. So
`A` maps injectively into the integral closure `T` of the quotient in `A[g⁻¹]`
(`IsLocalization.injective`), hence `trdeg_ℂ A ≤ trdeg_ℂ T` (`trdeg_le_of_injective`), and
`trdeg_ℂ T = trdeg_ℂ ℂ[ChartVar μ ⊕ γ]/P` (`trdeg_add_eq`, `trdeg_eq_zero`,
`Algebra.IsIntegral.isAlgebraic`). Finally `trdeg_ℂ A = 2|μ| + |γ|`
(`MvPolynomial.trdeg_of_isDomain`). -/
theorem le_trdeg [Fintype γ] :
    ((2 * μ.size + Fintype.card γ : ℕ) : Cardinal) ≤
      Algebra.trdeg ℂ (MvPolynomial (ChartVar μ ⊕ γ) ℂ ⧸ Pid μ γ) := by
  set Dq := MvPolynomial (ChartVar μ ⊕ γ) ℂ ⧸ Pid μ γ
  set K := KRing μ γ
  let ψ : Dq →ₐ[ℂ] K := Ideal.kerLiftAlg (phi μ γ)
  have hψ : Function.Injective ψ := Ideal.kerLiftAlg_injective _
  let _ : Algebra Dq K := ψ.toRingHom.toAlgebra
  have hamap : ∀ x : Dq, algebraMap Dq K x = ψ x := fun _ => rfl
  have : IsScalarTower ℂ Dq K := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  set T := integralClosure Dq K
  have hgen : ∀ v : PVar μ γ, algebraMap (PRing μ γ) K (X v) ∈ T := by
    intro v
    cases v with
    | inl p =>
      obtain ⟨d, i⟩ := p
      rw [mem_integralClosure_iff]
      let g : MvPolynomial (ChartVar μ) ℂ →+* Dq :=
        (Ideal.Quotient.mk (Pid μ γ)).comp (rename Sum.inl).toRingHom
      have hg : (algebraMap Dq K).comp g = (phi0 μ γ).toRingHom := by
        refine RingHom.ext fun f => ?_
        rw [RingHom.comp_apply, hamap]
        exact Ideal.kerLiftAlg_mk (phi μ γ) _
      refine ⟨(genMat μ d).charpoly.map g, (Matrix.charpoly_monic _).map g, ?_⟩
      have he : ∀ (x : K) (q : Polynomial (MvPolynomial (ChartVar μ) ℂ)),
          Polynomial.eval₂ (phi0 μ γ).toRingHom x q =
            Polynomial.aeval x (q.map (phi0 μ γ).toRingHom) := by
        intro x q
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
      rw [Polynomial.eval₂_map, hg, he, ← Matrix.charpoly_map, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, genMat_map_phi0]
      exact chartCharpoly_root μ γ d i
    | inr j =>
      have : algebraMap (PRing μ γ) K (X (.inr j)) =
          algebraMap Dq K (Ideal.Quotient.mk (Pid μ γ) (X (.inr j))) := by
        rw [hamap]
        change _ = (phi μ γ) (X (.inr j))
        rw [phi, aeval_X, Sum.elim_inr]
      rw [this]
      exact Subalgebra.algebraMap_mem T _
  have hT : ∀ f : PRing μ γ, algebraMap (PRing μ γ) K f ∈ T := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have e : algebraMap (PRing μ γ) K (C a) = algebraMap Dq K (algebraMap ℂ Dq a) := by
        rw [← IsScalarTower.algebraMap_apply ℂ Dq K, IsScalarTower.algebraMap_apply ℂ (PRing μ γ) K]
        rfl
      rw [e]
      exact Subalgebra.algebraMap_mem T _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp => rw [map_mul]; exact mul_mem hp (hgen v)
  let AT : PRing μ γ →ₐ[ℂ] T :=
    { toFun := fun f => ⟨algebraMap (PRing μ γ) K f, hT f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun r => Subtype.ext (by
        change algebraMap (PRing μ γ) K (algebraMap ℂ (PRing μ γ) r) = algebraMap ℂ K r
        rw [← IsScalarTower.algebraMap_apply]) }
  have hAT : Function.Injective AT := by
    intro a b hab
    have h := congrArg Subtype.val hab
    exact IsLocalization.injective (M := Submonoid.powers (gdet μ γ)) K
      (powers_le_nonZeroDivisors_of_noZeroDivisors (gdet_ne_zero μ γ)) h
  have h1 := trdeg_le_of_injective (R := ℂ) (A := PRing μ γ) (A' := T) AT hAT
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at h1
  have : FaithfulSMul Dq T := (faithfulSMul_iff_algebraMap_injective Dq T).2 fun a b hab =>
    hψ (congrArg Subtype.val hab)
  have : Algebra.IsAlgebraic Dq T := Algebra.IsIntegral.isAlgebraic
  have h2 := trdeg_add_eq ℂ Dq (A := T)
  rw [trdeg_eq_zero (R := Dq) (A := T), add_zero] at h2
  refine le_trans (le_trans (le_of_eq ?_) h1) (le_of_eq h2.symm)
  have hDir : Fintype.card Dir = 2 := rfl
  rw [Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_prod, hDir]
  simp [YoungDiagram.size, Fintype.card_coe]

end Trdeg

end

end DimLB

/-- **The lower bound on the dimension in the proof of Lemma 4.1** (`DimLowerBound`,
`window_germ_algebraic.tex`, proof of `lem:reg`): the Krull dimension of
`ℂ[ChartVar μ ⊕ γ]_{(0,c)}/𝔠_μ` is at least `2|μ| + |γ|`.

Let `P = DimLB.Pid μ γ`, the kernel of the map `φ` that sends the chart coordinates to the entries
of `E⁻¹ D_x E`, `E⁻¹ D_y E` (`E` the matrix of the values of the `m_b` at `|μ|` points with
indeterminate coordinates) and the coordinates of `γ` to further indeterminates. It is a prime
(`DimLB.Pid.isPrime`) that contains `𝔠_μ` (`DimLB.chartIdeal_le_Pid`), all its elements vanish at
`(0, c)` (`DimLB.Pid_le_ptIdeal`), and `trdeg_ℂ ℂ[ChartVar μ ⊕ γ]/P ≥ 2|μ| + |γ|`
(`DimLB.le_trdeg`). The general bound `DimLB.le_ringKrullDim_locQuot` (Noether normalization,
going down, and a chain of primes of length `s` in `ℂ[y_1, …, y_s]` ending at a point) gives the
statement. -/
theorem dimLowerBound_proved : UnionCorr.WGA.DimLowerBound := by
  intro μ γ _ c
  exact DimLB.le_ringKrullDim_locQuot _ (DimLB.Pid μ γ) (DimLB.chartIdeal_le_Pid μ γ)
    (Sum.elim 0 c) (DimLB.Pid_le_ptIdeal μ γ c) _ (DimLB.le_trdeg μ γ)

end WGA

end UnionCorr
