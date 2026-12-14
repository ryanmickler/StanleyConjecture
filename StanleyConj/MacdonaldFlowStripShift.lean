import StanleyConj.MacdonaldFlowShiftIndicator

/-!
# The strip-shift identity

Let ν ⊆ λ with |λ| = |ν| + k, and let κ be a word with |κ| ≤ k. The Pieri sum of the mixed
word e_{k−|κ|} g_κ (`MacdonaldFlow.pieriSum`) is (−1)^k c_ν c′_λ times the sum, over the chains
that add to ν a vertical strip of size k − |κ| and then horizontal strips of sizes κ_1, κ_2, …
and end at λ, of the products of their Pieri coefficients. The chains are grouped by the integer
points of the flow polytope. For |κ| < k the Pieri sum equals (−1)^k ⟨e_{k−|κ|} g_κ J_ν, J_λ⟩_{q,t}
(`MacdonaldFlow.pieriSum_eq`). This module proves the strip-shift identity: the Pieri sum equals
B/A times the shift sum of the residual strip product along the rows of κ
(`MacdonaldFlow.stripShiftIdentity`). With `MacdonaldFlow.path_cancellation` it
gives the formula G_T = E_s · N^{shift}_s(T) for the integral Macdonald pairing
(`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`), where E_s is the endpoint factor and
N^{shift}_s(T) the shift numerator (`MacdonaldFlow.endpointFactor`, `MacdonaldFlow.shiftNumerator`).

The proof starts with the vertical Pieri rule: at the shift vectors where a path ends, the
residual strip product is a combination of normalized indicators with the vertical Pieri
coefficients as coefficients, and so is its shift sum (`MacdonaldFlow.Strip.strip_expansion`).
The functions g_m commute, so the difference operators can be applied in the order of the rows of
κ while the multiplications by g_m are applied in the reverse order. The difference operators
then act on the normalized indicators by the horizontal Pieri coefficients
(`MacdonaldFlow.Strip.horizontal_word`). The boundary factors telescope, and
`MacdonaldFlow.Strip.endpoint_ratio` identifies B/A with the remaining boundary ratio
D_c(ν)/D_c(λ) times the sign (−1)^k and the hook products c_ν c′_λ of the integral
normalization. The identity holds for all ν ⊆ λ, with no bound on the overlap of columns of λ/ν.

## Main results

* `MacdonaldFlow.Strip.horizontal_word`: ⟨P_σ g_w, J_λ⟩_{q,t} is c′_λ D_c(ν)/D_c(λ) times the
  shift sum of the normalized indicator of σ along w.
* `MacdonaldFlow.stripShiftIdentity`: the strip-shift identity for every word κ with |κ| ≤ k.
* `MacdonaldFlow.fittingWordComparisons_iff`: the fitting-word comparisons reduce to the cleared
  word identities.
* `MacdonaldFlow.macPair_eq_flowPairing_of_clearedWords`: the cleared word identities imply that
  G_T equals the edge and block formula (`MacdonaldFlow.flowPairing`).

## Notation

G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} is the integral Macdonald pairing of T = (μ, ν; λ), with the
Macdonald scalar product ⟨·,·⟩_{q,t} (`SymFun.macForm`). P_σ and J_λ are the Macdonald
polynomials and their integral forms for a Macdonald family P (`SymFun.IsMacdonaldP`,
`SymFun.macJ`). g_m is the function of Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd
ed. (1995), VI (2.8), and g_w := g_{w_1} g_{w_2} ⋯ for a list w (`MacdonaldFlow.horizontal`). A
word is a partition κ, g_κ is g_w for the list w of its row lengths, and these row lengths are the
degrees of the successive difference operators. c_ν is the product of the lower hooks of ν
(`SymFun.macC`) and c′_λ the product of the upper hooks of λ (`MacdonaldFlow.upper`). φ_{ρ/σ} and
ψ′_{σ/ν} are the horizontal and vertical Pieri coefficients of Macdonald, VI (6.24)(i) and (iv)
(`SymFun.hPieriCoeff`, `SymFun.vPieriCoeff`). The list c consists of the growing columns of λ/ν,
D_c is the boundary factor (`MacdonaldFlow.Strip.boundary`), and the normalized indicator of σ
(`MacdonaldFlow.Strip.indicator`) is the function of shift vectors with value D_c(σ)/D_c(ν) at the
vector that represents σ and zero elsewhere. The shift sum of a function F along a list
w = (w_1, …, w_l) (`MacdonaldFlow.shiftSum`) is the value at a given starting shift vector of the
operator product D_{w_1} ⋯ D_{w_l} of the difference operators at the source nodes applied to F.
B is the reversed hook product and A the interaction of the growing columns
(`MacdonaldFlow.endpointB`, `MacdonaldFlow.endpointA`), and the residual strip product is
`MacdonaldFlow.stripProduct`.

## Sources

The residual comparison is in the note `bdd_triple_kernel.md`, §5, on the unpushed branch
`codex/bdd-circular-lattice` (commit `f8eca6e`). The shift formula and its proof by comparing pairs
of columns are Theorem 1, equation (2), and §2 of the note `bdd_shifts.md` on the same branch
(commit `e8b6749`). The Pieri rules are Macdonald, VI (6.24)(i) and (iv), pp. 340–341. The proof is
outlined in `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift
and the cone".

## Proof status

`MacdonaldFlow.stripShiftIdentity`, `MacdonaldFlow.fittingWordComparisons_iff` and
`MacdonaldFlow.macPair_eq_flowPairing_of_clearedWords` have no admitted dependencies, according to
the verification record in `notes/inprogress/macdonald_flow_polytope/progress.md`, section "The
strip shift and the cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical MacCongruence

/-- Let P be a Macdonald family and ν ⊆ σ. Then ⟨P_σ, J_λ⟩_{q,t} = c′_λ · D_c(ν)/D_c(λ) times
the normalized indicator of σ at the zero shift vector. Both sides are c′_λ if σ = λ and zero
otherwise. This is the case of the empty word in `MacdonaldFlow.Strip.horizontal_word`. -/
theorem empty_indicator {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hν : ν ≤ σ) (lam : YoungDiagram) :
    macForm macQ macT (P σ) (macJ macQ macT P lam) =
      upper lam * (boundary (column ν lam) ν / boundary (column ν lam) lam) *
        indicator ν lam σ 0 := by
  rw [indicator, macJ, macForm_smul_right]
  by_cases he : σ = lam
  · subst σ
    have h0 : State ν lam 0 lam := ⟨hν, le_rfl, fun i => zero_add _⟩
    rw [ite_eq_left h0, macdonald1995_vi_eq_6_19_norm_formula_holds P hP,
      mul_div_cancel₀ _ (macC_ne_zero lam)]
    change upper lam = _
    field_simp [boundary_ne]
  · have hn : ¬ State ν lam 0 σ := fun hs =>
      he (hs.unique ⟨hν.trans hs.upper, le_rfl, fun i => zero_add _⟩)
    rw [ite_eq_right hn, hP.orthogonal _ _ he, mul_zero, mul_zero]

/-- Let P be a Macdonald family, ν ⊆ σ and w a list of positive degrees. Then
⟨P_σ g_w, J_λ⟩_{q,t} is c′_λ · D_c(ν)/D_c(λ) times the shift sum of the normalized indicator of σ
along w, starting at the zero shift vector. The proof is by induction on w from its last entry,
using the horizontal Pieri rule P_σ g_d = ∑_ρ φ_{ρ/σ} P_ρ (Macdonald, VI (6.24)(i), pp. 340–341)
and `MacdonaldFlow.Strip.horizontal_indicator`. -/
theorem horizontal_word {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hν : ν ≤ σ) (lam : YoungDiagram) (w : List ℕ) (hw : ∀ d ∈ w, 0 < d) :
    macForm macQ macT (P σ * horizontal w) (macJ macQ macT P lam) =
      upper lam * (boundary (column ν lam) ν / boundary (column ν lam) lam) *
        shiftSum (Xnode ν lam) (indicator ν lam σ) w 0 := by
  induction w using List.reverseRecOn generalizing σ with
  | nil =>
    rw [show horizontal [] = 1 by simp [horizontal], mul_one, shiftSum, empty_indicator hP hν]
  | append_singleton w d ih =>
    have hd : 0 < d := hw d (by simp)
    have hw' (e : ℕ) (he : e ∈ w) : 0 < e := hw e (by simp [he])
    have he : horizontal (w ++ [d]) = gFun macQ macT d * horizontal w := by
      simp [horizontal, mul_comm]
    rw [he, ← mul_assoc, macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hP σ d hd, sum_mul,
      shiftSum_expand _ _ _ _ _ (hStrips σ d) (hPieriCoeff σ) (indicator ν lam)
        (fun a _ => horizontal_indicator hν d a)]
    simp only [smul_mul_assoc, macForm_sum_smul_left']
    rw [mul_sum]
    refine sum_congr rfl fun ρ hr => ?_
    rw [ih (hν.trans (mem_filter.mp hr).2.1) hw', mul_left_comm]

/-- Let ν ⊆ λ with |λ| = |ν| + k, and let |κ| ≤ k. Then the shift sum of the residual strip
product along the rows of κ is ∑_σ ψ′_{σ/ν} times the shift sum of the normalized indicator of σ
along the same rows, summed over the diagrams σ such that σ/ν is a vertical strip of size
k − |κ|. Every path ends at a shift vector of total |κ|, where
`MacdonaldFlow.Strip.vertical_indicator` applies. -/
theorem strip_expansion {k : ℕ} {κ : YoungDiagram} (h : ν ≤ lam)
    (hs : k + ν.size = lam.size) (hk : κ.size ≤ k) :
    shiftSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0 =
      ∑ σ ∈ vStrips ν (k - κ.size), vPieriCoeff ν σ *
        shiftSum (Xnode ν lam) (indicator ν lam σ) κ.rowLens 0 := by
  conv_lhs => rw [← List.append_nil κ.rowLens]
  refine shiftSum_expand (Xnode ν lam) 0 κ.rowLens [] (stripProduct ν lam)
    (vStrips ν (k - κ.size)) (vPieriCoeff ν) (indicator ν lam) ?_
  intro a ha
  simp only [Pi.zero_apply, sum_const_zero, zero_add, sum_rowLens] at ha
  rw [shiftSum]
  exact vertical_indicator h (by omega)

end MacdonaldFlow.Strip

namespace MacdonaldFlow

open Strip Classical

/-- Let ν ⊆ λ with |λ| = |ν| + k, and let κ be a word with |κ| ≤ k. Then for every number R of
intermediate vertices and s of levels of the flow polytope, the strip-shift identity holds
(`MacdonaldFlow.StripShiftIdentity`): the Pieri sum of the mixed word e_{k−|κ|} g_κ equals B/A
times the shift sum of the residual strip product along the rows of κ, starting at the zero shift
vector. This includes the empty word and skew diagrams
λ/ν with any overlap of columns. The proof expands the residual strip product by
`MacdonaldFlow.Strip.strip_expansion`, evaluates each horizontal part by
`MacdonaldFlow.Strip.horizontal_word` and replaces B/A by `MacdonaldFlow.Strip.endpoint_ratio`. The
statement involves no Macdonald family, and the proof chooses one by
`SymFun.macdonald1995_vi_eq_4_7_existence`. With
`MacdonaldFlow.path_cancellation` this gives
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`. -/
theorem stripShiftIdentity {ν lam κ : YoungDiagram} {k : ℕ} (h : ν ≤ lam)
    (hs : k + ν.size = lam.size) (hk : κ.size ≤ k) (R s : ℕ) :
    StripShiftIdentity ν lam k R s κ := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  rw [StripShiftIdentity, endpoint_ratio h hs, strip_expansion h hs hk]
  unfold pieriSum latticeSum pieriWeight
  rw [← mul_sum, sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hν : ν ≤ σ := (mem_filter.mp hσ).2.1
  rw [← mul_sum, sum_horizontalFibre hP _ _ _ _ _ _ κ.pos_of_mem_rowLens,
    horizontal_word hP hν _ _ κ.pos_of_mem_rowLens]
  ring


/-- The cleared word identities for the words that fit the growing columns. Suppose μ is nonempty,
|μ| + |ν| = |λ|, ν ⊆ λ and there is no excess overlap at level s = μ′₂. Then for every
nonempty word κ with |κ| ≤ |μ| − ℓ(μ), at most s rows, nonzero input coefficient and every row
of length at most the number of growing columns, the cleared word identity holds for κ
(`MacdonaldFlow.ClearedWordIdentity`): the edge and block sum of κ equals the shift sum of the
cleared product along the rows of κ. `MacdonaldFlow.fittingClearedWords` proves this for every P
and every triple. -/
def FittingClearedWords (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : Prop :=
  0 < μ.length → μ.size + ν.size = lam.size → ν ≤ lam → ¬ ExcessOverlap ν lam (μ.colLen 1) →
    ∀ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ ≠ 0 →
      (∀ d ∈ κ.rowLens, d ≤ growingColumns ν lam) → κ ≠ ⊥ →
        ClearedWordIdentity ν lam (μ.size - μ.length) (μ.colLen 1) κ

/-- The word comparisons for the words that fit the growing columns
(`MacdonaldFlow.FittingWordComparisons`) hold if and only if the cleared word identities for these
words (`MacdonaldFlow.FittingClearedWords`) hold. The comparisons consist of the cleared word
identities and the strip-shift identities, and the strip-shift identities hold for every word by
`MacdonaldFlow.stripShiftIdentity`. -/
theorem fittingWordComparisons_iff {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram} :
    FittingWordComparisons P μ ν lam ↔ FittingClearedWords P μ ν lam := by
  constructor
  · intro hc hm hd hn ho κ hκ hz hw
    exact (hc hm hd hn ho κ hκ hz hw).1
  · intro hc hm hd hn ho κ hκ hz hw
    exact ⟨hc hm hd hn ho κ hκ hz hw, stripShiftIdentity hn hd (word_size_lt hm hκ).le _ _⟩

/-- Let P be a Macdonald family. If the cleared word identities hold for the words that fit the
growing columns (`MacdonaldFlow.FittingClearedWords`), then G_T equals the edge and block formula
(`MacdonaldFlow.flowPairing`). `MacdonaldFlow.fittingClearedWords` proves the hypothesis for every
triple, which gives `MacdonaldFlow.macPair_eq_flowPairing`. -/
theorem macPair_eq_flowPairing_of_clearedWords {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram}
    (hc : FittingClearedWords P μ ν lam) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam :=
  macPair_eq_flowPairing_of_fittingWords hP (fittingWordComparisons_iff.mpr hc)

end MacdonaldFlow
