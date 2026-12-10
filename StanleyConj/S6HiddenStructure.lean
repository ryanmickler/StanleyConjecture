import StanleyConj.S6StanleySums
import StanleyConj.S6GeomClass
import StanleyConj.ZetaTarget
import StanleyConj.UnionDetColon
import StanleyConj.UnionYnDetColon3
import StanleyConj.UnionYnFacts
import StanleyConj.GeoIdentification

/-!
# The ties to "Hidden structure of Jack Littlewood–Richardson coefficients"

This file ties the library to the paper R. Mickler, *Hidden structure of Jack
Littlewood–Richardson coefficients*: it states the paper's Stanley sum at the triple of `C = 2`, its
`S_6 × ℤ_2` invariance and its Petersen graph in the library's notation, and proves what follows
from the symmetry of the class of `Y_3`.

**Sources.** The paper is `stanley/arxiv/final.tex` (submitted; main checkout, line numbers of the
version of 13 September 2026): the Stanley sum `7 X - 2 Σ_b X^b + Σ_{ab ∈ Θ} X^{ab}` (Observation
`lemma:petersengraph`, eq. (eq:721sum), l. 1928, with the reference diagram (eq:Xdef), l. 1910, and
the Petersen graph (diag:petersongraph), l. 1933), and its `S_6 × ℤ_2` invariance (abstract,
l. 1407; Section "Extra invariance", l. 4541, Proposition at l. 4543; Section "Boundary Hyperplanes
Again", ll. 4713–4721). The invariance is derived from the invariance of the class of `Y_3` under
the geometric Weyl group, not from the paper's proof.

`s₀ = c2Rep 0` is the Stanley expansion of the representative chamber without an edge
(`S6StanleySums.lean`, orbit 5 of `chamber_fan_c2.json`), with the value `7` at the attracting
diagram of the chamber, `2` at its ten single flips and `1` at its fifteen double flips. `hsSum` is
the paper's sum (eq:721sum) as a function on the transversals of the frame
(`hidden_structure_sum.json`, match 0): the representative followed by the transposition of `3`
and `4` of `Fin 6`, read through a bijection of the paper's ten boxes with the ten boxes of the frame.
The change from the paper's hook variables to the variables `x̂_k` is not formalized.

**Statements** (namespace `UnionCorr.HiddenStructure`).
* (H1a) `C2ClassGExpansion`: `classG = Σ_A s₀(A) ∏_{k ∈ A} lin (plWt k)`. Computed, not proved.
* (H2a) `C2ClassExpansion`: `mdeg wY (Yideal 3) = Σ_A s₀(A) ∏_{k ∈ A} lin (wY k)`. Computed, not
  proved. Equivalent to (H1a) (`c2ClassGExpansion_iff`, proved here).
* Route 1 (through the limit), `c2ClassExpansion_of_limit`, proved here: (H2a) from `C2Generic`,
  `C2Chamber0` and `ClassOfExpansion` (none of them proved), with the weight `c2Weight0`.
* Route 2 (a finite identity), `c2ClassExpansion_of_classPFormula`, proved here: (H2a) from
  `C2ClassPFormula`, an identity of rational functions with the library's explicit `P_C(3)`
  (not computed in this form, not proved).
* (H1b) `C2StanleyPolyWeylInvariance`, proved here from (H1a) (`c2StanleyPolyWeylInvariance`).
* (H2b) `C2JackFormula`, proved here from (H2a) (`c2JackFormula`).
* The paper's sum. `hsPaperSum_eq_hsSum` (proved here): the sum of the paper's description,
  through the bijection of the data, is `hsSum`. `C2PaperSumInOrbit` (proved here,
  `c2PaperSumInOrbit`): `hsSum` is the image of `s₀` under the transposition of `3` and `4`.
  `C2ClassGPaperSum` (proved here from (H1a), `c2ClassGPaperSum`): `classG` is the polynomial of
  `hsSum`.
* (H3) `C2StabilizerPetersen`: computed, not proved.
-/

open MvPolynomial

namespace UnionCorr

namespace HiddenStructure

open Geo S6 FrameSums FrameSums.C2

noncomputable section

/-- **The polynomial of a Stanley sum for a grading `w`**: `Σ_A s(A) ∏_{k ∈ A} lin (w k)`. -/
def stanleyPoly {G : Type*} (w : YCoord 3 → G →₀ ℤ) (s : Finset (YCoord 3) →₀ ℤ) :
    MvPolynomial G ℚ :=
  s.sum fun A n => (n : ℚ) • ∏ k ∈ A, Geo.lin (w k)

/-- **(H1a), the class of `Y_3` in the weights of the torus of `GL_6` is the polynomial of the
Stanley sum of the chamber without an edge**: `classG = mdeg plWt (Yideal 3)` equals
`Σ_A s₀(A) ∏_{k ∈ A} lin (plWt k)` with `s₀ = c2Rep 0`. Status: computed, not proved.
`stanley/hidden_structure_2/code/chamber_fan_c2_expansion_check.py`, a script that exists only
in the worktree `blissful-wu-bcf352` and not on `master`, checks that the class of the limit of the
chamber equals the Stanley sum at three random frame gradings. With `ClassOfExpansion` (not proved
in Lean) this gives (H1a). Equivalent to (H2a) by `c2ClassGExpansion_iff` (proved here). -/
def C2ClassGExpansion : Prop := classG = stanleyPoly plWt (c2Rep 0)

/-- **(H2a), the same in the papers' weights**: `mdeg wY (Yideal 3)`, which is `classP 3` by
`YnClassEq 3`, equals `Σ_A s₀(A) ∏_{k ∈ A} lin (wY k)`. Status: as (H1a). It follows from route 1
(`c2ClassExpansion_of_limit`) and from route 2 (`c2ClassExpansion_of_classPFormula`), both proved
here from hypotheses that are not proved. -/
def C2ClassExpansion : Prop := mdeg wY (Yideal 3) = stanleyPoly wY (c2Rep 0)

/-- **Route 2 for (H2a), a finite identity of rational functions** in `row_i`, `col_j`, `β`:
`Σ_A s₀(A) ∏_{k ∈ A} lin (wY k) = ε₃ P_C(3)` in `SymFrac 3`, where `P_C(3)` is the library's
explicit `PC 3` and `ε₃ = Geo.eps 3`. Both sides are explicit (the left side is a polynomial of
degree 10 in 7 variables), so this is a finite computation. Status: not computed in this form, not
proved. -/
def C2ClassPFormula : Prop :=
  algebraMap _ (SymFrac 3) (stanleyPoly wY (c2Rep 0)) = (Geo.eps 3 : SymFrac 3) * PC 3

/-! ### Lemmas (proved here) -/

/-- `YnClassEq 3`, from `detColon3` (`UnionYnDetColon3.lean`, proved with no `sorry`). -/
theorem ynClassEq3 : YnClassEq 3 := ynClassEq_of_detColon 3 le_rfl detColon3

/-- The weights of a coordinate and of its complement sum to `β`. -/
theorem wY_add_complE (m : YCoord 3) : wY m + wY (complE m) = (bet : Wt 3) := by
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · show hookLp 3 + bet + -hookLp 3 = bet
    abel
  · show tt i j + (bet - tt i j) = bet
    abel
  · show bet - tt i j + tt i j = bet
    abel
  · show -hookLp 3 + (hookLp 3 + bet) = bet
    abel

/-- An algebra map `linMap ζ` sends the polynomial of a Stanley sum for `w` to that for `ζ ∘ w`. -/
theorem linMap_stanleyPoly {G G' : Type*} (ζ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (w : YCoord 3 → G →₀ ℤ)
    (s : Finset (YCoord 3) →₀ ℤ) :
    linMap ζ (stanleyPoly w s) = stanleyPoly (fun m => ζ (w m)) s := by
  simp only [stanleyPoly, map_finsuppSum, map_smul, map_prod, linMap_lin]

/-- The scaling `X b ↦ (1/3) X b` on a linear form. -/
theorem scale_lin {G : Type*} (γ : G →₀ ℤ) :
    aeval (fun b => C (1 / 3 : ℚ) * X b) (Geo.lin γ) = C (1 / 3 : ℚ) * Geo.lin γ := by
  unfold Geo.lin
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
  ring

theorem scale_injective {G : Type*} :
    Function.Injective (aeval (R := ℚ) (fun b : G => C (1 / 3 : ℚ) * X b)) := by
  have h : (aeval (R := ℚ) (fun b : G => C (3 : ℚ) * X b)).comp
      (aeval (R := ℚ) (fun b : G => C (1 / 3 : ℚ) * X b)) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul]
    norm_num
  have e : ∀ z, aeval (R := ℚ) (fun b : G => C (3 : ℚ) * X b)
      (aeval (R := ℚ) (fun b : G => C (1 / 3 : ℚ) * X b) z) = z := by
    intro z
    rw [← AlgHom.comp_apply, h, AlgHom.id_apply]
  intro x y hxy
  rw [← e x, ← e y, hxy]

/-- The substitution `x̂_k ↦ θ(e_k)/3` of `ClassFromGL6` is the scaling after `linMap θ`. -/
theorem thetaSubst_eq :
    aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (theta (Finsupp.single k 1))) =
      (aeval (fun b : GBasis 3 => C (1 / 3 : ℚ) * X b)).comp (linMap theta) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [aeval_X, AlgHom.comp_apply, linMap, aeval_X]
  exact (scale_lin _).symm

theorem thetaSubst_injective :
    Function.Injective
      (aeval (R := ℚ) (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (theta (Finsupp.single k 1)))) := by
  rw [thetaSubst_eq, AlgHom.coe_comp]
  exact scale_injective.comp linMap_theta_injective

theorem thetaSubst_stanleyPoly (s : Finset (YCoord 3) →₀ ℤ) :
    aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * Geo.lin (theta (Finsupp.single k 1)))
      (stanleyPoly plWt s) = stanleyPoly wY s := by
  rw [thetaSubst_eq, AlgHom.comp_apply, linMap_stanleyPoly]
  simp only [stanleyPoly, map_finsuppSum, map_smul, map_prod]
  simp only [scale_lin]
  simp only [(torusIdentification).1, JackWalls.lin_zsmul, ← mul_assoc, ← C_mul]
  norm_num

/-! ### (H1a) and (H2a) -/

/-- **(H1a) ↔ (H2a)** (proved here), from `classFromGL6'`, `torusIdentification` and the
injectivity of `linMap theta` (library). -/
theorem c2ClassGExpansion_iff : C2ClassGExpansion ↔ C2ClassExpansion := by
  rw [C2ClassGExpansion, C2ClassExpansion, classFromGL6', ← thetaSubst_stanleyPoly]
  exact thetaSubst_injective.eq_iff.symm

/-- **Route 2** (proved here): the finite identity `C2ClassPFormula` gives (H2a), by `YnClassEq 3`
and the library's `classP_eq_eps_PC`. -/
theorem c2ClassExpansion_of_classPFormula (h : C2ClassPFormula) : C2ClassExpansion := by
  rw [C2ClassExpansion, ynClassEq3.2]
  apply IsFractionRing.injective (MvPolynomial (GBasis 3) ℚ) (SymFrac 3)
  rw [h]
  exact classP_eq_eps_PC (by norm_num)

/-- The homomorphism from the frame lattice to `Wt 3` with `t_k ↦ wY k`, `c ↦ β`. -/
def frameToWt : (Option (YCoord 3) →₀ ℤ) →+ Wt 3 :=
  (Finsupp.linearCombination ℤ fun o : Option (YCoord 3) => match o with
    | none => (bet : Wt 3)
    | some k => wY k).toAddMonoidHom

theorem frameToWt_none : frameToWt (Finsupp.single none 1) = (bet : Wt 3) := by
  simp [frameToWt, Finsupp.linearCombination_single]

theorem frameToWt_some (k : YCoord 3) : frameToWt (Finsupp.single (some k) 1) = wY k := by
  simp [frameToWt, Finsupp.linearCombination_single]

/-- The weights `wY` are the frame grading of `frame2` followed by `frameToWt`. -/
theorem wY_eq_frameToWt (k : YCoord 3) : wY k = frameToWt (frameWt frame2 k) := by
  unfold frameWt
  split_ifs with hk
  · rw [frameToWt_some]
  · show wY k = frameToWt (Finsupp.single none 1 - Finsupp.single (some (complE k)) 1)
    rw [map_sub, frameToWt_none, frameToWt_some, ← wY_add_complE k]
    abel

/-- **Route 1** (proved here): (H2a) from the `C = 2` statements `C2Generic` (item 1) and
`C2Chamber0` (the chamber without an edge) and the class of a limit (`ClassOfExpansion`), applied
to the weight `c2Weight0` of that chamber (`c2Weight0_frameWeight`, `c2Weight0_crit`,
`chamberType_c2Weight0`). The library inputs are `StairTC.wY_positive` and
`StairTC.Yideal_homogeneous`. -/
theorem c2ClassExpansion_of_limit (hGen : C2Generic) (hCh : C2Chamber0)
    (hClass : ClassOfExpansion frame2 (Yideal 3)) : C2ClassExpansion := by
  have hg : IsGeneric frame2 (Yideal 3) c2Weight0 :=
    (hGen c2Weight0 c2Weight0_frameWeight).2 c2Weight0_crit
  obtain ⟨hlim, hexp⟩ := hCh c2Weight0 c2Weight0_frameWeight c2Weight0_crit chamberType_c2Weight0
  rw [← hlim] at hexp
  exact hClass (GBasis 3) wY frameToWt (StairTC.wY_positive 3 le_rfl) wY_eq_frameToWt
    (StairTC.Yideal_homogeneous 3) c2Weight0 (c2Rep 0) hg hexp

/-! ### (H1b): the `S_6 × ℤ_2` invariance of the paper -/

/-- **(H1b), the `S_6 × ℤ_2` invariance of the paper's Stanley polynomial** (final.tex, abstract,
l. 1407; Section "Extra invariance", Proposition at l. 4543; Section "Boundary Hyperplanes Again",
ll. 4713–4721). The polynomial `Σ_A s₀(A) ∏_{k ∈ A} lin (plWt k)` is fixed by every permutation of
the six variables `x̂_k` and by the complement substitution `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`, which
sends every weight `w_J` to `w_{J^c}`. This is the paper's invariance in the variables `x̂_k` of the
torus of `GL_6`. The translation to the paper's hook variables is not formalized. Status: proved
here from (H1a) (`c2StanleyPolyWeylInvariance`), by the library's `s6Invariance` and
`complementInvariance`, without the paper's proof. -/
def C2StanleyPolyWeylInvariance : Prop :=
  (∀ s : Equiv.Perm (Fin 6), rename s (stanleyPoly plWt (c2Rep 0)) = stanleyPoly plWt (c2Rep 0)) ∧
    aeval (fun k : Fin 6 => C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k) (stanleyPoly plWt (c2Rep 0)) =
      stanleyPoly plWt (c2Rep 0)

/-- (H1a) implies (H1b): if `classG` is the polynomial of `s₀` in the weights `plWt`, then that
polynomial is fixed by every permutation of `x̂_0, …, x̂_5` and by the complement substitution
`x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`. -/
theorem c2StanleyPolyWeylInvariance (h : C2ClassGExpansion) : C2StanleyPolyWeylInvariance := by
  rw [C2StanleyPolyWeylInvariance, ← h]
  exact ⟨s6Invariance, complementInvariance⟩

/-! ### (H2b): `g_T` at every L-shaped triple with `C = 2` -/

/-- **(H2b), the Stanley sum gives `g_T` at every L-shaped triple with `C = 2`.** For every
L-shaped `(μ, (2, 1^k); λ)` whose strip has three columns,
`g_T = F^J_T · O^J · ε₃ · evalJack (Σ_A s₀(A) ∏_{m ∈ A} lin (zetaHom μ λ (wY m)))`.
Here `F^J_T` (`Zeta.extProdJ`) is the product of the Jack hooks of the exterior boxes, `O^J`
(`Zeta.obsJ`) is the Jack value of the observer factor, and `evalJack` is the restriction to the
torus of the plane followed by `ε₁ = α`, `ε₂ = -1`. The characters are the zeta characters
`zetaHom` of the library, the same as in `PCat`, so no reversal (`ClassPReversal`,
`ZetaTranspose`) is needed. These are needed only to pass to the characters `stripHom` of
`ktt_tangent_cones_note.tex`. `ε₃ = Geo.eps 3`. Status: proved here from (H2a) (`c2JackFormula`),
with the library's `jackLink` (which rests on cited statements) and `YnClassEq 3` (proved with
no `sorry`, from `detColon3`). -/
def C2JackFormula : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), SymFun.IsJackP jackAlpha P →
    ∀ (μ lam : YoungDiagram) (k : ℕ) (hn : (KTT.stripCols μ lam).card = 3), Zeta.LShaped μ lam k →
      SymFun.jackPair jackAlpha P μ (hook21 k) lam =
        Zeta.extProdJ μ lam hn k * Zeta.obsJ μ lam hn k * (Geo.eps 3 : RatFunc ℚ) *
          evalJack (stanleyPoly (fun m => Zeta.zetaHom μ lam hn (wY m)) (c2Rep 0))

/-- (H2a) implies (H2b): if `mdeg wY (Yideal 3)` is the polynomial of `s₀` in the weights `wY`,
then for every Jack family `P` and every L-shaped triple `(μ, (2, 1^k); λ)` whose strip has three
columns, `g_T = F^J_T · O^J · ε₃ · evalJack (Σ_A s₀(A) ∏_{m ∈ A} lin (zetaHom μ λ (wY m)))`, with
`F^J_T`, `O^J` and `evalJack` as in `C2JackFormula`. -/
theorem c2JackFormula (h : C2ClassExpansion) : C2JackFormula := by
  intro P hP μ lam k hn hL
  rw [Zeta.jackLink P hP μ lam k 3 hn hL, Zeta.PCat, classP, ← ynClassEq3.2, h, linMap_stanleyPoly]
  ring

/-! ### The paper's sum -/

/-- **The paper's Stanley sum as a function on the transversals of the frame**
(`hidden_structure_sum.json`, match 0, key `sum`): the values `7`, `2`, `1` of
`7 X - 2 Σ_b X^b + Σ_{ab ∈ Θ} X^{ab}` (final.tex, eq. (eq:721sum)) without the signs `(-1)^d`. -/
def hsSum : Finset (YCoord 3) →₀ ℤ := finsuppOfList hsSumList

/-- The transversal of the paper's diagram with the paper boxes in `F` flipped: for the paper box
`b`, the coordinate `u_b` of its box of the frame (bijection 0 of match 0, `hsPaperBoxU`) when
`u_b` vanishes on `X` and `b ∉ F` or `u_b` does not vanish on `X` and `b ∈ F`, and `complE u_b`
otherwise. -/
def hsPaperTransversal (F : List ℕ) : List (YCoord 3) :=
  (List.range 10).map fun b =>
    if (hsPaperUVanish.getD b false) != decide (b ∈ F) then hsPaperBoxU.getD b .ap
    else complE (hsPaperBoxU.getD b .ap)

/-- **The paper's sum from the paper's description** (final.tex, (eq:Xdef), (eq:721sum),
(diag:petersongraph)): the attracting diagram `X` with the value `7`, its ten single flips with `2`,
its fifteen double
flips along the edges of `Θ` with `1`. -/
def hsPaperList : List (List (YCoord 3) × ℤ) :=
  [(hsPaperTransversal [], 7)] ++ (List.range 10).map (fun b => (hsPaperTransversal [b], 2)) ++
    hsThetaList.map fun e => (hsPaperTransversal [e.1, e.2], 1)

/-- The list of pairs with the vanishing coordinates as a finite set. -/
def toFinsetList (l : List (List (YCoord 3) × ℤ)) : List (Finset (YCoord 3) × ℤ) :=
  l.map fun p => (p.1.toFinset, p.2)

theorem finsuppOfList_eq (l : List (List (YCoord 3) × ℤ)) :
    finsuppOfList l = ((toFinsetList l).map fun q => Finsupp.single q.1 q.2).sum := by
  simp [finsuppOfList, toFinsetList, Function.comp_def]

theorem finsuppOfList_perm {l l' : List (List (YCoord 3) × ℤ)}
    (h : (toFinsetList l).Perm (toFinsetList l')) : finsuppOfList l = finsuppOfList l' := by
  rw [finsuppOfList_eq, finsuppOfList_eq]
  exact (h.map _).sum_eq

/-- **The paper's description gives `hsSum`** (proved here, by `decide` on the lists): read through
bijection 0 of match 0 of `hidden_structure_sum.json`, the sum `7 X - 2 Σ_b X^b + Σ_{ab ∈ Θ} X^{ab}`
(without the signs) is `hsSum`. -/
theorem hsPaperSum_eq_hsSum : finsuppOfList hsPaperList = hsSum :=
  finsuppOfList_perm (by decide)

/-- The permutation of the coordinates induced by the transposition of `3` and `4`, as a function
that the kernel can evaluate: the coordinate whose 3-subset is the image of `plSet m`. -/
def swap34Fun (m : YCoord 3) : YCoord 3 :=
  (c2CoordList.find? fun m' => plSet m' = (plSet m).map (Equiv.swap (3 : Fin 6) 4).toEmbedding).getD m

theorem plSet_swap34Fun :
    ∀ m : YCoord 3, plSet (swap34Fun m) = (plSet m).map (Equiv.swap (3 : Fin 6) 4).toEmbedding := by
  decide

theorem permE_swap34 : ⇑(permE (Equiv.swap 3 4)) = swap34Fun :=
  funext fun m => plSet_injective (by rw [plSet_permE, plSet_swap34Fun])

theorem act_finsuppOfList (e : Equiv.Perm (YCoord 3)) (l : List (List (YCoord 3) × ℤ)) :
    act e (finsuppOfList l) = finsuppOfList (l.map fun p => (p.1.map e, p.2)) := by
  induction l with
  | nil => simp [act, finsuppOfList]
  | cons p l ih =>
    unfold act finsuppOfList at ih ⊢
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
    congr 2
    ext k
    simp only [Finset.mem_map, List.mem_toFinset, Equiv.toEmbedding_apply, List.mem_map]

/-- **The paper's sum is in the orbit of `s₀`** (`hidden_structure_sum.json`, match 0, key
`from_representative`: `σ = (0 1 2 4 3 5)`, no complement): `hsSum = act (permE (swap 3 4)) s₀`. -/
def C2PaperSumInOrbit : Prop := hsSum = act (permE (Equiv.swap 3 4)) (c2Rep 0)

/-- **`C2PaperSumInOrbit`** (proved here, by `decide` on the lists, with `permE (swap 3 4)` computed
through `plSet`). -/
theorem c2PaperSumInOrbit : C2PaperSumInOrbit := by
  rw [C2PaperSumInOrbit, c2Rep, act_finsuppOfList, permE_swap34]
  exact finsuppOfList_perm (by decide)

/-- The polynomial of `act (permE σ) s` for the weights `plWt` is the polynomial of `s` with the
variables permuted by `σ`. -/
theorem stanleyPoly_act_permE (σ : Equiv.Perm (Fin 6)) (s : Finset (YCoord 3) →₀ ℤ) :
    stanleyPoly plWt (act (permE σ) s) = rename σ (stanleyPoly plWt s) := by
  unfold stanleyPoly act
  rw [Finsupp.sum_mapDomain_index (fun A => by simp) (fun A n n' => by push_cast; rw [add_smul])]
  simp only [map_finsuppSum, map_smul, map_prod]
  refine Finsupp.sum_congr fun A _ => ?_
  rw [Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Equiv.toEmbedding_apply, plWt_permE, rename_lin]

/-- **The class of `Y_3` is the polynomial of the paper's sum** in the weights of the torus of
`GL_6`: `classG = Σ_A hsSum(A) ∏_{k ∈ A} lin (plWt k)`. Status: proved here from (H1a)
(`c2ClassGPaperSum`). -/
def C2ClassGPaperSum : Prop := classG = stanleyPoly plWt hsSum

/-- **(H1a) gives `C2ClassGPaperSum`** (proved here): `hsSum` is the image of `s₀` under
`permE (swap 3 4)` (`c2PaperSumInOrbit`), whose polynomial is the polynomial of `s₀` with two
variables exchanged (`stanleyPoly_act_permE`), and `classG` is invariant under that exchange
(`s6Invariance`). -/
theorem c2ClassGPaperSum (h : C2ClassGExpansion) : C2ClassGPaperSum := by
  rw [C2ClassGPaperSum, c2PaperSumInOrbit, stanleyPoly_act_permE, ← h, s6Invariance]

/-! ### (H3): the stabilizer and the Petersen graph -/

/-- The ten boxes of the frame at `C = 2`: the pairs `{k, complE k}` of coordinates. -/
def c2Boxes : Finset (Finset (YCoord 3)) := Finset.univ.image fun k => {k, complE k}

/-- Two different boxes `a`, `b` are adjacent when the diagram `X₀` with both boxes flipped,
`X₀ ∆ (a ∪ b)`, has the value `1` in the Stanley sum `s`. -/
def flipAdj (s : Finset (YCoord 3) →₀ ℤ) (X₀ : Finset (YCoord 3)) (a b : Finset (YCoord 3)) :
    Prop :=
  a ≠ b ∧ s (symmDiff X₀ (a ∪ b)) = 1

/-- The attracting diagram of `s₀`, the transversal with the value `7` in `s₀` (key
`type.X_vanishing` of orbit 5). -/
def c2X0 : Finset (YCoord 3) :=
  (((c2RepList.getD 0 []).find? fun p => p.2 = 7).map fun p => p.1.toFinset).getD ∅

/-- **(H3), the stabilizer of the Stanley sum and the Petersen graph.** With `X₀ = c2X0`:
(1) `s₀(X₀) = 7`;
(2) the elements `e` of `geomWeylGroup` with `act e s₀ = s₀` are 120;
(3) such an `e` that maps every box to itself is the identity;
(4) such an `e` preserves the adjacency `flipAdj s₀ X₀` of boxes;
(5) every bijection of the boxes that preserves the adjacency is induced by such an `e`;
(6) the graph is the Petersen graph: some bijection of the boxes onto the 2-subsets of `Fin 5`
sends adjacency to disjointness (the Kneser graph `K(5,2)`, final.tex, (diag:petersongraph)).
So the stabilizer acts faithfully on the ten boxes as the automorphism group `S_5` of the Petersen
graph of final.tex. Status: computed, not proved. The data file records `stab = 120` and
`petersen = true` for orbit 5, a computation found 120 different permutations of the ten boxes
that preserve the fifteen edges, and `tools/gen_c2_stanley_data.py` checked that the graph is
3-regular of girth 5. -/
def C2StabilizerPetersen : Prop :=
  c2Rep 0 c2X0 = 7 ∧
  Set.ncard {e : Equiv.Perm (YCoord 3) | e ∈ geomWeylGroup ∧ act e (c2Rep 0) = c2Rep 0} = 120 ∧
  (∀ e : Equiv.Perm (YCoord 3), e ∈ geomWeylGroup → act e (c2Rep 0) = c2Rep 0 →
    (∀ a ∈ c2Boxes, a.image e = a) → e = 1) ∧
  (∀ e : Equiv.Perm (YCoord 3), e ∈ geomWeylGroup → act e (c2Rep 0) = c2Rep 0 →
    ∀ a ∈ c2Boxes, ∀ b ∈ c2Boxes,
      (flipAdj (c2Rep 0) c2X0 (a.image e) (b.image e) ↔ flipAdj (c2Rep 0) c2X0 a b)) ∧
  (∀ π : Finset (YCoord 3) → Finset (YCoord 3), Set.BijOn π ↑c2Boxes ↑c2Boxes →
    (∀ a ∈ c2Boxes, ∀ b ∈ c2Boxes,
      (flipAdj (c2Rep 0) c2X0 (π a) (π b) ↔ flipAdj (c2Rep 0) c2X0 a b)) →
    ∃ e : Equiv.Perm (YCoord 3), e ∈ geomWeylGroup ∧ act e (c2Rep 0) = c2Rep 0 ∧
      ∀ a ∈ c2Boxes, a.image e = π a) ∧
  (∃ f : Finset (YCoord 3) → Finset (Fin 5), Set.BijOn f ↑c2Boxes {I | I.card = 2} ∧
    ∀ a ∈ c2Boxes, ∀ b ∈ c2Boxes, (flipAdj (c2Rep 0) c2X0 a b ↔ Disjoint (f a) (f b)))

end

end HiddenStructure

end UnionCorr
