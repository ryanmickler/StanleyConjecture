import StanleyConj.GenTangentConeDefs

/-!
# The germ of the union correspondence for `ν = (2, 1^k)`

This file states the structure of the germ of the union correspondence `𝔏` at the triples
`T = (μ, (2, 1^k); λ)`, in the charts of `UnionChart.lean`: the variety `Y_n`, Conjecture 4, the
corner triples, the staircase theorem and (E3).

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`union_correspondence_note.tex` (version of 7 December 2026), §3 and Proposition 3.1, and
`germ_theorem_note.tex` (version of 6 December 2026). `positivity_notes.md`
(version of 10 December 2026), §§21.6 and 54.1, is cited for the weights and the group `𝒢_n`.

* `Y_n ⊂ V'_n ⊕ ℂ` (`Yideal n`) is the closure of the points `(a_p, A, B, b_p)` with `b_p ≠ 0`,
  `A = adj(B)/b_p`, `a_p = -det(B)/b_p²`, with the weights `t_ij` on `A_ij`, `β - t_ij` on `B_ji`,
  `-hookLp` on `b_p` and `hookLp + β` on `a_p` (`wY`). It is the closure of the graph of the
  differential of `det(B)/b_p`, and `𝒫 = D_n` is `Y_n ∩ {a_p = 0}` (union note Prop. 3.1).
  The weights `wY` are those of the diagonal torus of `GL_n × GL_n × ℂ^×`, whose image is a maximal
  torus of the group `𝒢_n = ((GL_n × GL_n × ℂ^×)/ℂ^×) ⋊ ℤ_2` of `positivity_notes.md` §54.1,
  item 1. The group acts on `V'_n ⊕ ℂ` and preserves `Y_n`
  (`UnionCorr.Zeta.Group.Yideal_map_actHomY` and `UnionCorr.Zeta.Group.Yideal_map_trHomY`), and
  the element `(diag x, diag y, s)` multiplies the coordinate `m` by `torusChar x y s (wY m)`
  (`UnionCorr.Zeta.Group.actY_diagonal`, in `ZetaGroup.lean`).
* `YnClassEq` (union note Prop. 3.1, proved there from De Concini–Eisenbud–Procesi):
  `𝒦(Y_n) = 𝒦(𝒫)` and `[Y_n] = [𝒫]`.
* **Conjecture 4** (`GermConj`): for a triple `T = (μ, (2, 1^k); λ)` with `c_T = n - 1`, the germ
  of `𝔏` at `I_T` is `𝕋`-equivariantly isomorphic to `Y_n × L` for a representation `L`, with `𝕋`
  acting on `Y_n` through the gap counts of `T`. Stated here for the tangent cones, which follows
  from the germ statement: there are a homomorphism `φ` from the weights of `Y_n` (the lattice
  `Wt n` of characters of the diagonal torus of `GL_n × GL_n × ℂ^×`) to those of `𝕋`
  with `φ(β) = ε₁ + ε₂`, weights `L` and an isomorphism of the coordinate rings of the tangent
  cones that sends each coordinate to an element of the same weight. The conjecture identifies
  `φ` with the gap counts of `T`; gap counts of a general triple are not defined in Lean, so only
  the existence of `φ` is stated.
* **Corner triples** (`GermCorner`): `λ` is `μ` with `n` addable corners `x^{α_i} y^{β_i}` added
  (`β_0 < … < β_{n-1}`), `φ(t_ij) = (α_j + 1 - α_i) ε₁ + (β_j - β_i) ε₂`, and `L` has dimension
  `n - 1 + 2|μ| - n(n-1)` with the weights `cornerFree`. The germ isomorphism is Theorem 1.2 of
  the germ note: claimed, and the gap in its proof found by a referee (`positivity_notes.md` §21.5)
  is closed by a Lemma 7.3
  that has not been refereed. The weights of `L` are the rule of `positivity_notes.md` §21.6,
  checked against the computed linear factors (`positivity_germ_linear_factor.py`) and not
  refereed.
* **Staircase theorem** (`GermStaircase`; germ note Theorem 1.1, refereed): for
  `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, the intersection of `𝔏` with the chart at `I_{T_n}` is
  isomorphic to `Y_n × ℂ^{n-1}`, `𝕋`-equivariantly, with
  `t_ij ↦ (i - j + 1) ε₁ - (i - j) ε₂`, `β ↦ ε₁ + ε₂` and the weights `ε₂`, `ε₁ - k ε₂`
  (`k = 0, …, n-3`) on `ℂ^{n-1}`. The note's open set `𝒰` is this intersection: the chart of
  `H_{n(n-1)/2}` by the Hilbert–Burch constants and the condition on `I_1/I_Z` define the
  monomial charts at `𝔪^{n-1}` and `𝔪^n`.
* **(E3)** (`stairHom`, `StaircaseMac`), a statement for `ν = (2, 1^k)`; the general statements
  (E1), (E2), (E4) are in `UnionExplicit.lean`.
* `IsEquivariant`, `wt2` and `tangentWts` are in `GenTangentConeDefs.lean`.

Notation (`GeoVarieties.lean`). `Wt n` is the free abelian group on `row_i`, `col_j` (`i, j < n`)
and `β`, `t_ij = row_i + col_j`, and `hookLp = Σ_i t_ii - (n - 1) β` is the lower hook of the
pivot. The coordinates `A_ij`, `B_ji`, `B_p` of `V'_n` are `Coord n` (written `𝕍'` in that file),
and `b_p` is the coordinate `B_p`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

/-! ## Partitions -/

/-- The partition `(2, 1^k)`: the cells `(0, 0)`, `(0, 1)` and `(i, 0)` for `i ≤ k`. -/
def hook21 (k : ℕ) : YoungDiagram where
  cells := (Finset.range (k + 1) ×ˢ Finset.range 2).filter fun c => c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at ha ⊢
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    omega

/-- The staircase `δ_n = (n, n-1, …, 1)`: the cells `(i, j)` with `i + j < n`. -/
def stair (n : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun c => c.1 + c.2 < n
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at ha ⊢
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    omega

/-! ## The variety `Y_n` -/

/-- The coordinates of `V'_n ⊕ ℂ`: `a_p` and the coordinates `A_ij`, `B_ji`, `B_p` of `𝕍'`. -/
inductive YCoord (n : ℕ)
  | ap
  | c (m : Coord n)
  deriving DecidableEq, Fintype

/-- The matrix `B` at a point of `V'_n ⊕ ℂ` (entry `B_ji` in row `j`, column `i`). -/
def matBY {n : ℕ} (z : YCoord n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun j i => z (.c (.B j i))

/-- The points of `Y_n` with `b_p ≠ 0`: `A = adj(B)/b_p` and `a_p = -det(B)/b_p²`. -/
def Yset (n : ℕ) : Set (YCoord n → ℂ) :=
  {z | z (.c .Bp) ≠ 0 ∧ (∀ i j, z (.c (.A i j)) = (matBY z).adjugate i j / z (.c .Bp)) ∧
    z .ap = -(matBY z).det / z (.c .Bp) ^ 2}

/-- The ideal of `Y_n`, the vanishing ideal of `Yset n`. -/
def Yideal (n : ℕ) : Ideal (MvPolynomial (YCoord n) ℂ) := vanishingIdeal ℂ (Yset n)

/-- The weights of `V'_n ⊕ ℂ`: those of `𝕍'` and `hookLp + β` on `a_p`. They are the weights of the
diagonal torus of `GL_n × GL_n × ℂ^×`, whose image is a maximal torus of the group `𝒢_n` of
`positivity_notes.md` §54.1, item 1 (`UnionCorr.Zeta.Group.actY_diagonal`, in `ZetaGroup.lean`). -/
def wY {n : ℕ} : YCoord n → Wt n
  | .ap => hookLp n + bet
  | .c m => wP m

/-- **Union note, Prop. 3.1** (proved there from De Concini–Eisenbud–Procesi):
`𝒦(Y_n) = 𝒦(𝒫)` and `[Y_n] = [𝒫]`, with `Y_n` in `V'_n ⊕ ℂ` and `𝒫` in `𝕍'`. -/
def YnClassEq (n : ℕ) : Prop :=
  kPoly wY (Yideal n) = kPoly wP (Pideal n) ∧ mdeg wY (Yideal n) = mdeg wP (Pideal n)

/-! ## Equivariant isomorphisms (`IsEquivariant`, `GenTangentConeDefs.lean`) -/

/-- The weights of `Y_n × L`: `φ ∘ wY` on `Y_n` and `L` on the linear factor. -/
def wYL {n d : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (L : Fin d → TBasis →₀ ℤ) :
    YCoord n ⊕ Fin d → TBasis →₀ ℤ :=
  Sum.elim (fun m => φ (wY m)) L

/-- The ideal of `Y_n × ℂ^d`. -/
def YLideal (n d : ℕ) : Ideal (MvPolynomial (YCoord n ⊕ Fin d) ℂ) :=
  Ideal.map (rename Sum.inl) (Yideal n)

/-! ## Conjecture 4 -/

/-- **Conjecture 4**, for the tangent cones. For a triple `T = (μ, (2, 1^k); λ)` with
`|λ| = |μ| + k + 2` and `c_T = c^λ_{μ,(2,1^k)} = n - 1 ≥ 1` (`lrCoeff`), the tangent cone of `𝔏`
at `I_T` is `𝕋`-equivariantly isomorphic to the tangent cone of `Y_n × L` at `0`, where `𝕋` acts
on `Y_n` through a homomorphism `φ` with `φ(β) = ε₁ + ε₂` and on `L` with some weights. -/
def GermConj : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ), 2 ≤ n → lam.size = μ.size + (k + 2) →
    lrCoeff μ (hook21 k) lam = ((n - 1 : ℕ) : ℚ) →
      ∃ (φ : Wt n →+ (TBasis →₀ ℤ)) (d : ℕ) (L : Fin d → TBasis →₀ ℤ)
        (e : (MvPolynomial (TVar μ (hook21 k) lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ (hook21 k) lam))
          ≃ₐ[ℂ] (MvPolynomial (YCoord n ⊕ Fin d) ℂ ⧸ tangentConeIdeal (YLideal n d))),
        φ bet = wt2 1 1 ∧ (∀ γ, φ γ .deg = 0) ∧ (∀ i, L i .deg = 0) ∧
          IsEquivariant (wT μ (hook21 k) lam) (wYL φ L) e

/-! ## Corner triples -/

/-- The homomorphism `t_ij ↦ (α_j + 1 - α_i) ε₁ + (β_j - β_i) ε₂`, `β ↦ ε₁ + ε₂`, given on the
basis by `row_i ↦ -(α_i ε₁ + β_i ε₂)`, `col_j ↦ (α_j + 1) ε₁ + β_j ε₂`. -/
def cornerHom {n : ℕ} (α β : Fin n → ℤ) : Wt n →+ (TBasis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun b : GBasis n => match b with
    | .row i => -wt2 (α i) (β i)
    | .col j => wt2 (α j + 1) (β j)
    | .beta => wt2 1 1).toAddMonoidHom

/-- The rows `r` of the addable corners `(r, μ_r)` of `μ`, in increasing order. -/
def cornerRows (μ : YoungDiagram) : List ℕ :=
  (List.range (μ.colLen 0 + 1)).filter fun r => r = 0 ∨ μ.rowLen r < μ.rowLen (r - 1)

/-- The weights of the linear factor `L` for the corner triple of `μ` and the corners in the rows
`S` (`positivity_notes.md` §21.6). Write `c_0 < … < c_{M-1}` for the rows of all `M` addable
corners, and `α(r) = μ_r`, `β(r) = r` for the corner in row `r`. The weights are, first, `ε₂`
and `ε₁ - k ε₂` for `k < n - 2`, second, `(α(r) - α(r')) ε₁ + (r - r') ε₂` for corners `r ∉ S`,
`r' ∈ S`, and third, the tangent weights of `H_{|μ|}` at `I_μ` without the `n(M - 1)` weights
`(α(c_k) - α(r)) ε₁ + (c_{k+1} - r) ε₂` for `r ∈ S` and `k ≤ M - 2`. -/
def cornerFree (μ : YoungDiagram) (S : Finset ℕ) (n : ℕ) : Multiset (TBasis →₀ ℤ) :=
  let cr := cornerRows μ
  let ck : ℕ → ℕ := fun k => cr.getD k 0
  {wt2 0 1} + (Multiset.range (n - 2)).map (fun k : ℕ => wt2 1 (-(k : ℤ))) +
    ((cr.toFinset \ S) ×ˢ S).val.map
      (fun p => wt2 ((μ.rowLen p.1 : ℤ) - μ.rowLen p.2) ((p.1 : ℤ) - p.2)) +
    (tangentWts μ - (S ×ˢ Finset.range (cr.length - 1)).val.map
      (fun p => wt2 ((μ.rowLen (ck p.2) : ℤ) - μ.rowLen p.1) ((ck (p.2 + 1) : ℤ) - p.1)))

/-- **Corner triples** (germ note Theorem 1.2, claimed; weights of `L` from
`positivity_notes.md` §21.6, not refereed). Let `λ` be `μ` with the addable corners in the rows
`S`, `|S| = n ≥ 2`, ordered `r_0 < … < r_{n-1}`, `α_i = μ_{r_i}`, `β_i = r_i`. The tangent cone of
`𝔏` at `I_T`, `T = (μ, (2, 1^{n-2}); λ)`, is `𝕋`-equivariantly isomorphic to that of `Y_n × L` with
`𝕋` acting on `Y_n` through `cornerHom α β` and on `L`, of dimension `n - 1 + 2|μ| - n(n-1)`,
with the weights `cornerFree μ S n`. -/
def GermCorner : Prop :=
  ∀ (μ lam : YoungDiagram) (S : Finset ℕ) (n : ℕ) (hS : S.card = n), 2 ≤ n →
    S ⊆ (cornerRows μ).toFinset →
    lam.cells = μ.cells ∪ S.image (fun r => (r, μ.rowLen r)) →
      ∃ (L : Fin (n - 1 + 2 * μ.size - n * (n - 1)) → TBasis →₀ ℤ)
        (e : (MvPolynomial (TVar μ (hook21 (n - 2)) lam) ℂ ⧸
            tangentConeIdeal (unionIdeal μ (hook21 (n - 2)) lam)) ≃ₐ[ℂ]
          (MvPolynomial (YCoord n ⊕ Fin (n - 1 + 2 * μ.size - n * (n - 1))) ℂ ⧸
            tangentConeIdeal (YLideal n (n - 1 + 2 * μ.size - n * (n - 1))))),
        Multiset.map L Finset.univ.val = cornerFree μ S n ∧
          IsEquivariant (wT μ (hook21 (n - 2)) lam)
            (wYL (cornerHom (fun i => (μ.rowLen (S.orderEmbOfFin hS i) : ℤ))
              (fun i => (S.orderEmbOfFin hS i : ℤ))) L) e

/-! ## The staircase theorem -/

/-- The weights `ε₂` and `ε₁ - k ε₂`, `k = 0, …, n-3`, of the factor `ℂ^{n-1}` of the staircase
theorem. -/
def stairL (n : ℕ) (i : Fin (n - 1)) : TBasis →₀ ℤ :=
  if (i : ℕ) = 0 then wt2 0 1 else wt2 1 (-((i : ℤ) - 1))

/-- **Staircase theorem** (germ note Theorem 1.1, refereed). For `n ≥ 2` and
`T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, the intersection of `𝔏` with the chart at `I_{T_n}` is
`𝕋`-equivariantly isomorphic to `Y_n × ℂ^{n-1}`, with `𝕋` acting on `Y_n` through
`t_ij ↦ (i - j + 1) ε₁ - (i - j) ε₂`, `β ↦ ε₁ + ε₂` (`cornerHom` with `α_i = n - 1 - i`,
`β_i = i`) and on `ℂ^{n-1}` with the weights `stairL n`. -/
def GermStaircase : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ e : (MvPolynomial (TVar (stair (n - 1)) (hook21 (n - 2)) (stair n)) ℂ ⧸
        unionIdeal (stair (n - 1)) (hook21 (n - 2)) (stair n)) ≃ₐ[ℂ]
      (MvPolynomial (YCoord n ⊕ Fin (n - 1)) ℂ ⧸ YLideal n (n - 1)),
      IsEquivariant (wT (stair (n - 1)) (hook21 (n - 2)) (stair n))
        (wYL (cornerHom (fun i : Fin n => (n : ℤ) - 1 - i) (fun i => (i : ℤ))) (stairL n)) e

/-! ## (E3) -/

/-- The weights of the staircase theorem: `t_ij ↦ (i - j + 1) ε₁ - (i - j) ε₂`, `β ↦ ε₁ + ε₂`. -/
def stairHom (n : ℕ) : Wt n →+ (TBasis →₀ ℤ) :=
  cornerHom (fun i : Fin n => (n : ℤ) - 1 - i) (fun i => (i : ℤ))

open SymFun in
/-- **(E3)** (checked exactly for `n = 3, 4`). At `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`,
`G_T = (-1)^N · (monomial of Claim K) · 𝒦(𝒫_n) · (1 - q) ∏_{k=1}^{n-2} (1 - t^{-k})`, with
`𝒦(𝒫_n)` specialized through `stairHom n` and `u = q`, `v = 1/t`. -/
def StaircaseMac : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q → ∀ n : ℕ, 2 ≤ n →
    macPair macQ macT Q (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      (-1) ^ (stair n).size * macMono macQ macT (stair (n - 1)) (hook21 (n - 2)) (stair n) *
        (∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : QQt) * macQ ^ (stairHom n γ .e1) *
          macT⁻¹ ^ (stairHom n γ .e2)) *
        (1 - macQ) * ∏ k ∈ Finset.Icc 1 (n - 2), (1 - macT⁻¹ ^ k)

end

end UnionCorr
