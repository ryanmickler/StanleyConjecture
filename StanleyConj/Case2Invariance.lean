import StanleyConj.Case2Weyl
import StanleyConj.GenMonSymmClass
import StanleyConj.GenTangentConeDefs

/-!
# The triple CASE2: the weights, the homogeneity of `case2Ideal`, and the invariance of its class
under the geometric Weyl group

The triple CASE2 is `((3,2,1), (2,2); (4,3,2,1))`. This file gives the 32 coordinates their
weights in a lattice of seven characters, proves that the ideal `case2Ideal` of the 67 quadratic
forms is homogeneous for them, and proves that the geometric Weyl group (`case2Group`, of type
`D_6`) fixes the multidegree of the ideal (`case2ClassInvariance`). The label (I4) names this
invariance. `Case2StanleySums.lean` uses the class and its invariance.

**Sources.**
* `positivity_notes.md` (`stanley/hidden_structure_2/`, main checkout), 58.10 (ii) of 9 December
  2026 (computed, not refereed) and Proposition 58.3 (§58, refereed on 8 December 2026, repairs
  applied). These are called the notes in this file.
* `geometric_weyl_group_lean_brief.md` (9 December 2026), "Instance 2: CASE2", called the brief in
  this file. It is in `stanley/hidden_structure_2/` of the worktree `blissful-wu-bcf352` of the
  repository, not in the main checkout.
* The results are ours and unpublished.

* `Case2Basis`: the seven characters `κ` (`none`) and `e_0, …, e_5` (`some i`, the `e_{i+1}` of
  the notes).
* `case2Wt`: the coordinate whose even subset is `S = case2Set m` has the weight
  `κ - Σ_{i ∈ S} e_i` (58.10 (ii)).
* `case2Wt_isPositiveGrading`: the grading is positive (`κ ↦ 7`, `e_i ↦ 1`).
* `case2Ideal_isHomogeneous`: `case2Ideal` is homogeneous for `case2Wt`.
* `case2Class := mdeg case2Wt case2Ideal`, the class of `case2Ideal` in the seven characters.
* `case2Rho s J`: the action of the element `(s, J)` of `case2Group` on the characters
  (`e_i ↦ e_{s i}`, then `e_i ↦ -e_i` for `i ∈ J` and `κ ↦ κ - Σ_{i ∈ J} e_i`). It maps the
  weight of the subset `S` to the weight of `s(S) ∆ J` (`case2Rho_case2WtOf`).
* (I4) `Case2ClassInvariance`, proved as `case2ClassInvariance`: `case2Rho s J` fixes
  `case2Class` for every `(s, J)` with `J` of even size.

**The homogeneity of `case2Ideal`.** Write `e(A) = Σ_{i ∈ A} e_i` and `E = Σ_i e_i`. The sets
`A_0, …, A_3` of `case2A` are subsets of `{0, 3, 4}` and the sets `B_0, …, B_3` of `case2B` are
subsets of `{1, 2, 5}`, so `A_i ∩ B_j = ∅`. Hence
the coordinate `M i j` has the weight `κ - e(A_i) - e(B_j)` and `N j i` has the weight
`κ - E + e(A_i) + e(B_j)`. So the entry `(i, j)` of `M N` has the weight
`2κ - E + e(A_j) - e(A_i)`, and all diagonal entries, `c = (M N)_00` among them, have the weight
`2κ - E`. The entry `(i, j)` of `N M` has the weight `2κ - E + e(B_i) - e(B_j)`. The `2 × 2` minor
of `N` on the rows `I` and the columns `J` has the weight
`2κ - 2E + Σ_{j ∈ J} e(A_j) + Σ_{i ∈ I} e(B_i)`, and the minor of `M` on the rows `Jᶜ` and the
columns `Iᶜ` has the weight `2κ - Σ_{a ∈ Jᶜ} e(A_a) - Σ_{b ∈ Iᶜ} e(B_b)`. These agree, because
every element of `{0, 3, 4}` lies in exactly two of the four sets `A_a`, and every element of
`{1, 2, 5}` in exactly two of the four sets `B_b`. The Lean proof checks the homogeneity of each of
the 67 forms of the data directly: by `decide` on the term lists (`case2Terms_homCheck`), for every
term `c · X a · X b` of a form and every `i`, the number of the two sets `case2Set a`,
`case2Set b` that contain `i` is the same as for the first term of the form, so the two terms have
the same weight (`case2WtOf_add_eq`).

Status. Every theorem of this file is proved here, with no `sorry` in its dependencies. The
statements are about the ideal `case2Ideal` of the 67 forms. That it is the ideal of the tangent
cone at CASE2 modulo its vertex space (Theorem 22.1 with Propositions 22.2 and 22.3 of
`positivity_notes.md`) is not formalized, see `Case2Weyl.lean`.
-/

open MvPolynomial Geo symmDiff

namespace UnionCorr

namespace Case2

noncomputable section

/-! ## The weights -/

/-- The basis of the seven characters: `none` is `κ`, `some i` is `e_i` (the `e_{i+1}` of
`positivity_notes.md` 58.10). -/
abbrev Case2Basis := Option (Fin 6)

/-- `Σ_{i ∈ T} e_i`. -/
def case2SumE (T : Finset (Fin 6)) : Case2Basis →₀ ℤ := ∑ i ∈ T, Finsupp.single (some i) 1

/-- The weight `κ - Σ_{i ∈ T} e_i` of the coordinate with the subset `T`. -/
def case2WtOf (T : Finset (Fin 6)) : Case2Basis →₀ ℤ := Finsupp.single none 1 - case2SumE T

/-- **The weights at CASE2**: the coordinate with the even subset `S = case2Set m` has the weight
`κ - Σ_{i ∈ S} e_i` (`positivity_notes.md` 58.10 (ii); `geometric_weyl_group_lean_brief.md`,
"Instance 2"). -/
def case2Wt (m : Case2Coord) : Case2Basis →₀ ℤ := case2WtOf (case2Set m)

theorem case2SumE_apply_some (T : Finset (Fin 6)) (k : Fin 6) :
    case2SumE T (some k) = if k ∈ T then 1 else 0 := by
  simp [case2SumE, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem case2SumE_apply_none (T : Finset (Fin 6)) : case2SumE T none = 0 := by
  simp [case2SumE, Finsupp.finsetSum_apply]

/-- The homomorphism `κ ↦ 7`, `e_i ↦ 1` of the characters to `ℤ`. -/
def case2PosHom : (Case2Basis →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun b => AddMonoidHom.mulLeft (Option.elim b 7 fun _ => 1)

theorem case2PosHom_case2WtOf (T : Finset (Fin 6)) :
    case2PosHom (case2WtOf T) = 7 - T.card := by
  rw [case2WtOf, map_sub, case2SumE, map_sum]
  simp only [case2PosHom, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mulLeft,
    Option.elim, mul_one, Finset.sum_const, nsmul_eq_mul]

/-- **The grading of CASE2 is positive** (proved here): `κ ↦ 7`, `e_i ↦ 1` is positive on every
weight, since `7 - |S| > 0` for every subset `S` of `Fin 6`. -/
theorem case2Wt_isPositiveGrading : IsPositiveGrading case2Wt := by
  refine ⟨case2PosHom, fun m => ?_⟩
  rw [case2Wt, case2PosHom_case2WtOf]
  have h := Finset.card_le_univ (case2Set m)
  rw [Fintype.card_fin] at h
  omega

/-! ## The homogeneity of `case2Ideal` -/

section Homogeneity

/-- The number of the two sets `S`, `S'` that contain `i`. -/
def case2Cnt2 (S S' : Finset (Fin 6)) (i : Fin 6) : ℕ :=
  (if i ∈ S then 1 else 0) + (if i ∈ S' then 1 else 0)

/-- Every term of `L` has, at every `i`, the same count `case2Cnt2` as the term `t`. -/
def case2HomCheckFrom (t : QTerm Case2Coord) (L : List (QTerm Case2Coord)) : Bool :=
  L.all fun u => decide (∀ i : Fin 6, case2Cnt2 (case2Set t.2.1) (case2Set t.2.2) i =
    case2Cnt2 (case2Set u.2.1) (case2Set u.2.2) i)

/-- Every term of the list has, at every `i`, the same count `case2Cnt2` as its first term. -/
def case2HomCheck : List (QTerm Case2Coord) → Bool
  | [] => true
  | t :: L => case2HomCheckFrom t L

set_option maxRecDepth 100000 in
/-- In each of the 67 forms, every term has the counts of the first term (checked by
`decide`). -/
theorem case2Terms_homCheck : ∀ k : Fin 67, case2HomCheck (case2Terms k) = true := by
  decide

/-- Two pairs of subsets with the same counts at every `i` have the same total weight. -/
theorem case2WtOf_add_eq {S S' T T' : Finset (Fin 6)}
    (h : ∀ i, case2Cnt2 S S' i = case2Cnt2 T T' i) :
    case2WtOf S + case2WtOf S' = case2WtOf T + case2WtOf T' := by
  ext x
  cases x with
  | none => simp [case2WtOf, case2SumE_apply_none]
  | some k =>
    have hk := h k
    simp only [case2Cnt2] at hk
    simp only [case2WtOf, Finsupp.add_apply, Finsupp.sub_apply, case2SumE_apply_some,
      Finsupp.single_apply, reduceCtorEq, if_false]
    by_cases h1 : k ∈ S <;> by_cases h2 : k ∈ S' <;> by_cases h3 : k ∈ T <;>
      by_cases h4 : k ∈ T' <;> simp_all

/-- A form all of whose terms have the weight `d` is weighted homogeneous of degree `d`. -/
theorem isWeightedHomogeneous_qpoly {σ G : Type*} [AddCommMonoid G] (w : σ → G)
    (L : List (QTerm σ)) (d : G) (h : ∀ t ∈ L, w t.2.1 + w t.2.2 = d) :
    IsWeightedHomogeneous w (qpoly L) d := by
  induction L with
  | nil =>
    rw [qpoly_nil]
    exact isWeightedHomogeneous_zero ℂ w d
  | cons t L ih =>
    rw [qpoly_cons]
    refine IsWeightedHomogeneous.add ?_ (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    have := ((isWeightedHomogeneous_C w (t.1 : ℂ)).mul (isWeightedHomogeneous_X ℂ w t.2.1)).mul
      (isWeightedHomogeneous_X ℂ w t.2.2)
    rwa [zero_add, h t List.mem_cons_self] at this

/-- Each of the 67 forms is weighted homogeneous for `case2Wt`. -/
theorem case2Form_isWeightedHomogeneous (k : Fin 67) :
    ∃ d, IsWeightedHomogeneous case2Wt (case2Form k) d := by
  have hk := case2Terms_homCheck k
  rw [case2Form]
  generalize case2Terms k = L at hk ⊢
  cases L with
  | nil => exact ⟨0, isWeightedHomogeneous_qpoly case2Wt [] 0 (by simp)⟩
  | cons t L =>
    refine ⟨case2Wt t.2.1 + case2Wt t.2.2, isWeightedHomogeneous_qpoly case2Wt _ _ ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · rfl
    · have hall := List.all_eq_true.1 hk u hu
      rw [decide_eq_true_iff] at hall
      exact (case2WtOf_add_eq hall).symm

/-- **`case2Ideal` is homogeneous for the weights `case2Wt`** (proved here). By hand, from the
weights of the entries of `M N`, `N M` and of the `2 × 2` minors (module docstring). In Lean,
each of the 67 generators is weighted homogeneous (`case2Form_isWeightedHomogeneous`, from the
check `case2Terms_homCheck` by `decide`), and an ideal spanned by weighted homogeneous
polynomials is homogeneous (`isHomogeneousIdeal_span`). -/
theorem case2Ideal_isHomogeneous : IsHomogeneousIdeal case2Wt case2Ideal :=
  isHomogeneousIdeal_span case2Wt _ fun _ ⟨k, hk⟩ => hk ▸ case2Form_isWeightedHomogeneous k

end Homogeneity

/-! ## (I4): the class of `case2Ideal` under the geometric Weyl group -/

section Invariance

/-- **The class of `case2Ideal`** in the seven characters: its multidegree for `case2Wt`. The
ideal is homogeneous (`case2Ideal_isHomogeneous`) and the grading is positive
(`case2Wt_isPositiveGrading`). -/
noncomputable def case2Class : MvPolynomial Case2Basis ℚ := mdeg case2Wt case2Ideal

/-- The substitution `e_i ↦ e_{s i}`, `κ ↦ κ` of the characters. -/
noncomputable def case2PermRho (s : Equiv.Perm (Fin 6)) :
    (Case2Basis →₀ ℤ) →+ (Case2Basis →₀ ℤ) :=
  (Finsupp.domCongr (Equiv.optionCongr s)).toAddMonoidHom

/-- The images of the basis under `case2FlipRho J`. -/
def case2FlipImg (J : Finset (Fin 6)) : Case2Basis → Case2Basis →₀ ℤ
  | none => case2WtOf J
  | some i => if i ∈ J then -Finsupp.single (some i) 1 else Finsupp.single (some i) 1

/-- The substitution `e_i ↦ -e_i` for `i ∈ J`, `e_i ↦ e_i` for `i ∉ J`,
`κ ↦ κ - Σ_{i ∈ J} e_i` of the characters. -/
noncomputable def case2FlipRho (J : Finset (Fin 6)) : (Case2Basis →₀ ℤ) →+ (Case2Basis →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (case2FlipImg J)).toAddMonoidHom

/-- **The action of `(s, J) ∈ case2Group` on the characters** (`positivity_notes.md`
58.10 (ii)): first `case2PermRho s`, then `case2FlipRho J`. It maps the weight of `S` to the
weight of `s(S) ∆ J` (`case2Rho_case2WtOf`). -/
noncomputable def case2Rho (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) :
    (Case2Basis →₀ ℤ) →+ (Case2Basis →₀ ℤ) :=
  (case2FlipRho J).comp (case2PermRho s)

theorem case2FlipRho_single (J : Finset (Fin 6)) (b : Case2Basis) :
    case2FlipRho J (Finsupp.single b 1) = case2FlipImg J b := by
  simp [case2FlipRho, Finsupp.linearCombination_single]

theorem case2FlipRho_case2SumE (J T : Finset (Fin 6)) :
    case2FlipRho J (case2SumE T) = ∑ i ∈ T, case2FlipImg J (some i) := by
  rw [case2SumE, map_sum]
  simp only [case2FlipRho_single]

theorem case2FlipImg_some_apply (J : Finset (Fin 6)) (i : Fin 6) (x : Case2Basis) :
    case2FlipImg J (some i) x = if some i = x then (if i ∈ J then -1 else 1) else 0 := by
  by_cases hi : i ∈ J <;> by_cases hx : some i = x <;> simp [case2FlipImg, hi, hx]

theorem case2FlipRho_case2WtOf (J T : Finset (Fin 6)) :
    case2FlipRho J (case2WtOf T) = case2WtOf (T ∆ J) := by
  rw [case2WtOf, map_sub, case2FlipRho_single, case2FlipRho_case2SumE]
  ext x
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [case2FlipImg_some_apply]
  cases x with
  | none =>
    simp [case2FlipImg, case2WtOf, case2SumE_apply_none]
  | some k =>
    simp only [case2FlipImg, case2WtOf, Finsupp.sub_apply, case2SumE_apply_some,
      Finsupp.single_apply, reduceCtorEq, ↓reduceIte, Option.some.injEq, Finset.sum_ite_eq',
      Finset.mem_symmDiff]
    by_cases hkT : k ∈ T <;> by_cases hkJ : k ∈ J <;> simp [hkT, hkJ]

theorem case2PermRho_case2WtOf (s : Equiv.Perm (Fin 6)) (T : Finset (Fin 6)) :
    case2PermRho s (case2WtOf T) = case2WtOf (T.image s) := by
  rw [case2WtOf, case2WtOf, map_sub, case2SumE, case2SumE, map_sum,
    Finset.sum_image (fun x _ y _ h => s.injective h)]
  simp [case2PermRho, Finsupp.equivMapDomain_single]

/-- `case2Rho s J` maps the weight of the coordinate of `S` to the weight of `s(S) ∆ J`. -/
theorem case2Rho_case2WtOf (s : Equiv.Perm (Fin 6)) (J T : Finset (Fin 6)) :
    case2Rho s J (case2WtOf T) = case2WtOf (T.image s ∆ J) := by
  rw [case2Rho, AddMonoidHom.comp_apply, case2PermRho_case2WtOf, case2FlipRho_case2WtOf]

theorem case2FlipRho_case2FlipRho (J : Finset (Fin 6)) (x : Case2Basis →₀ ℤ) :
    case2FlipRho J (case2FlipRho J x) = x := by
  have h : (case2FlipRho J).comp (case2FlipRho J) = AddMonoidHom.id _ := by
    apply Finsupp.addHom_ext
    intro b k
    have hk : (Finsupp.single b k : Case2Basis →₀ ℤ) = k • Finsupp.single b 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hk, map_zsmul, map_zsmul,
      case2FlipRho_single]
    congr 1
    cases b with
    | none =>
      show case2FlipRho J (case2WtOf J) = Finsupp.single none 1
      rw [case2FlipRho_case2WtOf, symmDiff_self, Finset.bot_eq_empty, case2WtOf, case2SumE,
        Finset.sum_empty, sub_zero]
    | some i =>
      by_cases hi : i ∈ J
      · simp only [case2FlipImg, hi, if_true, map_neg, case2FlipRho_single, neg_neg]
      · simp only [case2FlipImg, hi, if_false, case2FlipRho_single]
  exact DFunLike.congr_fun h x

theorem case2Rho_bijective (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)) :
    Function.Bijective (case2Rho s J) :=
  (Function.Involutive.bijective (case2FlipRho_case2FlipRho J)).comp
    (Finsupp.domCongr (Equiv.optionCongr s)).bijective

/-- **(I4), the geometric Weyl group fixes the class at CASE2.** For every permutation `s` of
`Fin 6` and every `J` of even size, the substitution `case2Rho s J` of the seven characters
(`e_i ↦ e_{s i}`, then `e_i ↦ -e_i` for `i ∈ J` and `κ ↦ κ - Σ_{i ∈ J} e_i`) fixes the class
`case2Class` of `case2Ideal`. The pairs `(s, J)` are the elements `case2Elt s J` of `case2Group`.
Source: `positivity_notes.md` Proposition 58.3 at CASE2, stated in the remarks of 58.10, and
58.10 (ii); `geometric_weyl_group_lean_brief.md`, "Instance 2". It is a statement on `case2Ideal`.
That `case2Ideal` is the ideal of the tangent cone at CASE2 modulo its vertex space is not
formalized (`Case2Weyl.lean`). -/
def Case2ClassInvariance : Prop :=
  ∀ (s : Equiv.Perm (Fin 6)) (J : Finset (Fin 6)), Even J.card →
    linMap (case2Rho s J) case2Class = case2Class

/-- Proof of `Case2ClassInvariance` (I4), from `monSymmSet_case2` (`Case2Weyl.lean`) and
`MonSymm.linMap_mdeg_eq_of_monHom`. -/
theorem case2ClassInvariance : Case2ClassInvariance := by
  intro s J hJ
  have hmem : case2Elt s J hJ ∈ MonSymm.monSymmSet case2Ideal := by
    rw [monSymmSet_case2]
    exact case2Elt_mem s J hJ
  obtain ⟨c, hc, hI⟩ := hmem
  refine MonSymm.linMap_mdeg_eq_of_monHom case2Wt (case2Elt s J hJ) c hc case2Ideal hI _
    (case2Rho_bijective s J) (fun m => ?_)
  rw [case2Wt, case2Wt, case2Set_case2Elt, case2Rho_case2WtOf]

end Invariance

end

end Case2

end UnionCorr
