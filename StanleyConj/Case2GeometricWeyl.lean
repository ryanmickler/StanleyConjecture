import StanleyConj.Case2Invariance
import StanleyConj.GenGeometricWeyl

/-!
# The diagonal normalizer quotient of the CASE2 model

The linear stabilizer is taken in the 32 coordinates of `case2Ideal`. Its diagonal
normalizer quotient has type `D_6`. These results do not identify the model with the
quotient by the vertex space of the tangent cone of the union correspondence at CASE2.

Source: Mickler, `positivity_notes.md`, version of 10 December 2026, Sections 28.1,
28.2 and 58.10.
-/

open Geo

namespace UnionCorr.Case2

noncomputable section

/-- The CASE2 coordinate weight determines its even-subset label, so distinct coordinates
have distinct weights. -/
theorem case2Wt_injective : Function.Injective case2Wt := by
  intro x y h
  apply case2Set_injective
  ext k
  have hk := congrArg (fun z : Case2Basis →₀ ℤ => z (some k)) h
  simp only [case2Wt, case2WtOf, Finsupp.sub_apply, case2SumE_apply_some] at hk
  by_cases hx : k ∈ case2Set x <;> by_cases hy : k ∈ case2Set y <;> simp_all

/-- The diagonal symmetries of the explicit CASE2 ideal separate its coordinate lines,
because `case2Wt` is an injective homogeneous grading. -/
theorem diagonalCase2_separates :
    MonSymm.SeparatesCoordinates (MonSymm.diagonalSymm case2Ideal) :=
  MonSymm.separatesCoordinates_of_grading _ case2Wt case2Ideal_isHomogeneous case2Wt_injective

/-- The permutation part of the monomial stabilizer of the explicit CASE2 ideal is
`case2Group`, the group of index permutations and symmetric differences by even subsets. -/
theorem monSymm_case2_eq : MonSymm.monSymm case2Ideal = case2Group := by
  apply SetLike.coe_injective
  rw [MonSymm.coe_monSymm, monSymmSet_case2]

/-- The normalizer quotient of the diagonal symmetries of the explicit CASE2 ideal. -/
def case2GeometricWeyl :
    MonSymm.geometricWeylGroup (MonSymm.diagonalSymm case2Ideal) ≃* case2Group :=
  (MonSymm.diagonalWeylEquiv diagonalCase2_separates).trans
    (MulEquiv.subgroupCongr monSymm_case2_eq)

/-- The diagonal normalizer quotient of the explicit CASE2 model has order `2^5 * 6!`. -/
theorem case2GeometricWeyl_card :
    Nat.card (MonSymm.geometricWeylGroup (MonSymm.diagonalSymm case2Ideal)) = 23040 :=
  (Nat.card_congr case2GeometricWeyl.toEquiv).trans case2Group_card

/-- The quotient element whose action on the coordinates is `S ↦ s(S) ∆ J`. -/
def case2WeylElement (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card) :
    MonSymm.geometricWeylGroup (MonSymm.diagonalSymm case2Ideal) :=
  case2GeometricWeyl.symm ⟨case2Elt s J hJ, case2Elt_mem s J hJ⟩

/-- The coordinate permutation of the Weyl element defined by `s` and the even subset `J`
is compatible with the lattice action `case2Rho s J` on the coordinate weights. -/
theorem case2WeylElement_apply (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6))
    (hJ : Even J.card) (m : Case2Coord) :
    case2Wt ((case2GeometricWeyl (case2WeylElement s J hJ)).val m) =
      case2Rho s J (case2Wt m) := by
  rw [case2WeylElement, MulEquiv.apply_symm_apply]
  simp only [case2Wt, case2Set_case2Elt, case2Rho_case2WtOf]

/-- The CASE2 cone class at any zeta specialization is unchanged by the Weyl substitution. -/
theorem case2_specialize_class (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) (hJ : Even J.card)
    {B : Type*} (ζ : (Case2Basis →₀ ℤ) →+ (B →₀ ℤ)) :
    linMap (ζ.comp (case2Rho s J)) case2Class = linMap ζ case2Class := by
  rw [MonSymm.linMap_comp_apply, case2ClassInvariance s J hJ]

/-- The six nonnegative parameters of the partition family in Section 28.1. -/
structure Case2FamilyParams where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  r : ℕ
  t : ℕ
  deriving DecidableEq

/-- The partitions in Section 28.1. This definition does not assert that their cones have
the specified 32 spinor weights. -/
def Case2FamilyParams.partitions (p : Case2FamilyParams) :
    YoungDiagram × YoungDiagram × YoungDiagram :=
  let diagram (w : List ℕ) := YoungDiagram.ofRowLens (w.mergeSort (· ≥ ·))
    (List.pairwise_mergeSort' (· ≥ ·) w).sortedGE
  (diagram (List.replicate (1 + p.c) 3 ++ List.replicate (1 + p.b + p.t) 2 ++
      List.replicate (1 + p.a + p.r) 1),
    diagram (List.replicate (2 + p.d + p.r + p.t) 2),
    diagram (4 :: (List.replicate (1 + p.c + p.r + p.t) 3 ++
      List.replicate (1 + p.b + p.d) 2 ++ List.replicate (1 + p.a + p.t) 1)))

/-- The proposed specialization in Section 28.2, doubled to express it in integral
characters. The doubled weights of `e_i` have a common parameter sum. -/
def Case2FamilyParams.zetaTwice (p : Case2FamilyParams) :
    (Case2Basis →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  let s : ℤ := (p.a : ℤ) + p.c + p.d + p.t
  let ex : Fin 6 → ℤ := ![1, 1, 1, 3, 3, 5]
  let ey : Fin 6 → ℤ := ![1 + s - 2 * p.a, 1 + s - 2 * p.c, 1 + s - 2 * p.d,
    3 + s + 2 * p.b, 3 + s + 2 * p.r, 5 + s + 2 * p.b + 2 * p.r + 2 * p.t]
  (Finsupp.linearCombination ℤ fun
    | none => wt2 8 (-(2 * (3 + (p.a : ℤ) + p.b + p.c + p.d + p.r + 2 * p.t)))
    | some i => wt2 (ex i) (-ey i)).toAddMonoidHom

/-- The proposed zeta parameters determine the six partition-family parameters. This is
an arithmetic statement, independent of the geometric realization of the weights. -/
theorem case2_zetaTwice_injective : Function.Injective Case2FamilyParams.zetaTwice := by
  intro p q hpq
  have h (i : Fin 6) := congrArg (fun f : (Case2Basis →₀ ℤ) →+ (TBasis →₀ ℤ) =>
    f (Finsupp.single (some i) 1) TBasis.e2) hpq
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp [Case2FamilyParams.zetaTwice, Finsupp.linearCombination_single, wt2_e2] at h0 h1 h2 h3 h4 h5
  obtain ⟨a, b, c, d, r, t⟩ := p
  obtain ⟨a', b', c', d', r', t'⟩ := q
  simp only at h0 h1 h2 h3 h4 h5
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  have hc : c = c' := by omega
  have hd : d = d' := by omega
  have hr : r = r' := by omega
  have ht : t = t' := by omega
  subst a' b' c' d' r' t'
  rfl

end

end UnionCorr.Case2
