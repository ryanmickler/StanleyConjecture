import StanleyConj.Case2Check
import StanleyConj.Case2Group
import StanleyConj.Case2Graph
import StanleyConj.GenMonSymm

/-!
# The geometric Weyl group at CASE2 is the Weyl group of type `D_6`

The triple CASE2 is `((3,2,1), (2,2); (4,3,2,1))`. This file proves that the permutations of the
32 coordinates that preserve the ideal `case2Ideal` of the 67 quadratic forms, after a rescaling of
the coordinates by nonzero scalars, form the Weyl group of type `D_6` (`monSymmSet_case2`). The
invariance of the class of the ideal (`Case2Invariance.lean`) and the Stanley sums at CASE2
(`Case2StanleySums.lean`) use it.

**Sources.**
* `positivity_notes.md` (`stanley/hidden_structure_2/`, main checkout), 58.10 of 9 December 2026
  (computed, not refereed), Lemma 58.2 (§58 of 8 December 2026), Theorem 22.1 and Propositions 22.2
  and 22.3. These are called the notes in this file.
* `geometric_weyl_group_lean_brief.md` (9 December 2026), "Instance 2: CASE2", called the brief in
  this file. It is in `stanley/hidden_structure_2/` of the worktree `blissful-wu-bcf352` of the
  repository, not in the main checkout.
* The results are ours and unpublished.

**The main theorem** `monSymmSet_case2`: the coordinate permutations `e` for which some nonzero
scalars `c` make `MonSymm.monHom e c` (`X m ↦ c m · X (e m)`) map `case2Ideal` into itself are
exactly the elements of `case2Group`, the permutations `S ↦ s(S) ∆ J` of the even subsets of
`Fin 6`. With `case2Group_card` (`Case2Group.lean`), this group has order `2^5 · 6! = 23040`.

What the theorem is about. It is a theorem on the ideal `case2Ideal` of the 67 quadratic forms of
the data (`Case2Data.lean`). By Theorem 22.1 with Propositions 22.2 and 22.3 of
`positivity_notes.md`, this ideal is the ideal of the tangent cone at CASE2 modulo its vertex
space, in the coordinates `M i j`, `N j k`. That identification is not formalized: Theorem 22.1 is
an isomorphism of analytic germs, and Proposition 22.3 (the 67 forms generate the ideal of the
cone) rests on facts about `so_12` that were not opened. By Lemma 58.2 of the notes, `monSymmSet`
is the geometric Weyl group in the form used by the notes when the coordinates are weight vectors
of pairwise different weights of a maximal torus (58.10 (i)); that is also not formalized.

The proof follows the route of the brief.
* "⊆" (`monSymmSet_case2_subset`): a substitution `monHom e c` that maps the ideal into itself
  maps its zeros to zeros. The point with two nonzero coordinates `m ≠ m'` is a zero exactly when
  the subsets of `m` and `m'` differ in exactly two elements (`case2_pairPoint`), so `e⁻¹` maps
  such pairs to such pairs, and `e⁻¹ ∈ case2Group` by `case2_adjAut`. This uses the zeros of the
  ideal in place of its part of degree 2 (step 1 of the brief).
* "⊇" (`case2Group_subset_monSymmSet`): each of the eight generators of the data maps every form
  to an integer combination of forms (`genSubst_form_mem`), so it lies in `monSymmSet`; the set
  `monSymmSet` is a subgroup (`monHom` composes, and inverses are powers in a finite group); and
  the eight generators generate `case2Group` (`case2Group_le_closure`).
-/

open MvPolynomial symmDiff

namespace UnionCorr

namespace Case2

open MonSymm

section General

variable {σ : Type*}

theorem monHom_X' [Fintype σ] [DecidableEq σ] (e : Equiv.Perm σ) (c : σ → ℂ) (m : σ) :
    monHom e c (X m) = C (c m) * X (e m) := by
  simp [monHom]

theorem map_le_self_iff (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (I : Ideal (MvPolynomial σ ℂ)) : I.map φ ≤ I ↔ ∀ f ∈ I, φ f ∈ I := by
  rw [Ideal.map_le_iff_le_comap]
  rfl

variable [Fintype σ] [DecidableEq σ]

/-- Two substitutions of the kind `monHom` compose to one. -/
theorem monHom_comp' (e₁ e₂ : Equiv.Perm σ) (c₁ c₂ : σ → ℂ) :
    (monHom e₁ c₁).comp (monHom e₂ c₂) = monHom (e₁ * e₂) (fun m => c₂ m * c₁ (e₂ m)) := by
  apply MvPolynomial.algHom_ext
  intro m
  simp only [AlgHom.comp_apply, monHom_X', map_mul, algHom_C, algebraMap_eq,
    Equiv.Perm.mul_apply]
  ring

theorem monSymmSet_mul' {I : Ideal (MvPolynomial σ ℂ)} {e₁ e₂ : Equiv.Perm σ}
    (h₁ : e₁ ∈ monSymmSet I) (h₂ : e₂ ∈ monSymmSet I) : e₁ * e₂ ∈ monSymmSet I := by
  obtain ⟨c₁, hc₁, hI₁⟩ := h₁
  obtain ⟨c₂, hc₂, hI₂⟩ := h₂
  refine ⟨fun m => c₂ m * c₁ (e₂ m), fun m => mul_ne_zero (hc₂ m) (hc₁ _), ?_⟩
  rw [map_le_self_iff] at hI₁ hI₂ ⊢
  intro f hf
  rw [← monHom_comp', AlgHom.comp_apply]
  exact hI₁ _ (hI₂ f hf)

theorem monSymmSet_one' (I : Ideal (MvPolynomial σ ℂ)) : (1 : Equiv.Perm σ) ∈ monSymmSet I := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
  have h : monHom (1 : Equiv.Perm σ) (fun _ => 1) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [monHom_X']
  rw [map_le_self_iff, h]
  exact fun f hf => hf

theorem monSymmSet_pow' {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ} (h : e ∈ monSymmSet I)
    (n : ℕ) : e ^ n ∈ monSymmSet I := by
  induction n with
  | zero => rw [pow_zero]; exact monSymmSet_one' I
  | succ n ih => rw [pow_succ]; exact monSymmSet_mul' ih h

/-- `monSymmSet I` is closed under inverses: in the finite group of permutations, `e⁻¹` is a
power of `e`. -/
theorem monSymmSet_inv' {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ}
    (h : e ∈ monSymmSet I) : e⁻¹ ∈ monSymmSet I := by
  have he : e⁻¹ = e ^ (orderOf e - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
  rw [he]
  exact monSymmSet_pow' h _

/-- **`monSymmSet I` as a subgroup**, for a finite set of variables. Closure under inverses comes
from the finite order of a permutation, not from the Noetherian argument (L1) of
`geometric_weyl_group_lean_brief.md`. -/
def monSymmSetSubgroup (I : Ideal (MvPolynomial σ ℂ)) : Subgroup (Equiv.Perm σ) where
  carrier := monSymmSet I
  mul_mem' := monSymmSet_mul'
  one_mem' := monSymmSet_one' I
  inv_mem' := monSymmSet_inv'

theorem eval_monHom' (e : Equiv.Perm σ) (c z : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval z (monHom e c f) = eval (monPt e c z) f := by
  have h : (eval z).comp (monHom e c).toRingHom = eval (monPt e c z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro m
      simp [monHom_X', monPt]
  exact RingHom.congr_fun h f

omit [Fintype σ] in
theorem monPt_pairPt (e : Equiv.Perm σ) (c : σ → ℂ) (k k' : σ) (a a' : ℂ) :
    monPt e c (pairPt (e k) (e k') a a') = pairPt k k' (c k * a) (c k' * a') := by
  funext x
  simp only [monPt, pairPt, e.injective.eq_iff]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rw [mul_zero]

end General

/-! ## "⊆" -/

/-- **"⊆"**: a coordinate permutation that preserves `case2Ideal` after a rescaling by nonzero
scalars lies in `case2Group`. -/
theorem monSymmSet_case2_subset {e : Equiv.Perm Case2Coord} (he : e ∈ monSymmSet case2Ideal) :
    e ∈ case2Group := by
  obtain ⟨c, hc, hI⟩ := he
  have hz : ∀ z : Case2Coord → ℂ, (∀ f ∈ case2Ideal, eval z f = 0) →
      ∀ f ∈ case2Ideal, eval (monPt e c z) f = 0 := by
    intro z hz f hf
    rw [← eval_monHom']
    exact hz _ (hI (Ideal.mem_map_of_mem _ hf))
  refine inv_mem_iff.1 (case2_adjAut e⁻¹ fun m m' h => ?_)
  have hne : m ≠ m' := by
    rintro rfl
    rw [(case2Dist_eq_zero m m).2 rfl] at h
    exact absurd h (by decide)
  have hne' : e⁻¹ m ≠ e⁻¹ m' := fun h' => hne (e⁻¹.injective h')
  have h1 : ∀ f ∈ case2Ideal, eval (pairPt (e (e⁻¹ m)) (e (e⁻¹ m')) 1 1) f = 0 := by
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact (case2_pairPoint hne one_ne_zero one_ne_zero).2 h
  have h2 := hz _ h1
  rw [monPt_pairPt] at h2
  exact (case2_pairPoint hne' (mul_ne_zero (hc _) one_ne_zero)
    (mul_ne_zero (hc _) one_ne_zero)).1 h2

/-! ## "⊇" -/

/-- The coordinate permutation of generator `g` is `case2GenElt g`. -/
theorem case2GenElt_apply (g : Fin 8) (m : Case2Coord) : case2GenElt g m = case2GenFun g m := by
  apply case2Set_injective
  rw [case2GenElt, case2Set_case2Elt, case2GenFun_spec]

/-- **Each of the eight generators lies in `monSymmSet case2Ideal`**, with the signs of the data. -/
theorem case2GenElt_mem (g : Fin 8) : case2GenElt g ∈ monSymmSet case2Ideal := by
  refine ⟨fun m => ((case2GenSign g m : ℤ) : ℂ), fun m => Int.cast_ne_zero.2
    (case2GenSign_ne_zero g m), ?_⟩
  have h : monHom (case2GenElt g) (fun m => ((case2GenSign g m : ℤ) : ℂ)) = genSubst g := by
    apply MvPolynomial.algHom_ext
    intro m
    rw [monHom_X', genSubst, aeval_X, case2GenElt_apply]
  rw [h]
  exact genSubst_map_le g

/-- **"⊇"**: every element of `case2Group` preserves `case2Ideal` after a rescaling by nonzero
scalars. -/
theorem case2Group_subset_monSymmSet :
    (case2Group : Set (Equiv.Perm Case2Coord)) ⊆ monSymmSet case2Ideal := by
  intro e he
  have hle : Subgroup.closure (Set.range case2GenElt) ≤ monSymmSetSubgroup case2Ideal := by
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact case2GenElt_mem g
  exact hle (case2Group_le_closure he)

/- Proof (source). `geometric_weyl_group_lean_brief.md`, "Instance 2: CASE2" (route for
"monSymm ⊆ group" and data for "group ⊆ monSymm"); `positivity_notes.md` 58.10, method. In TeX,
with $S_{e,c}$ the substitution $X_m \mapsto c_m X_{e(m)}$ and $T_{e,c} z = (c_m z_{e(m)})_m$,
so that $(S_{e,c} f)(z) = f(T_{e,c} z)$, and $I$ the ideal of the 67 forms.

"$\subseteq$". Let $S_{e,c}(I) \subseteq I$ with all $c_m \ne 0$. Then $T_{e,c}$ maps the zero set
$Z$ of $I$ into itself. For $m \ne m'$ and $a, a' \ne 0$, the point $p(m, m'; a, a')$ with the
values $a$, $a'$ at $m$, $m'$ and $0$ elsewhere lies in $Z$ exactly when the monomial $x_m x_{m'}$
occurs in none of the forms (no form has a square, so the value of each form there is
$a a' \cdot \mathrm{coeff}(x_m x_{m'})$), that is when $|S_m \,\Delta\, S_{m'}| = 2$ (checked
over the 32 coordinates, `case2_qc_iff`). If $|S_m \,\Delta\, S_{m'}| = 2$, then $p(m, m'; 1, 1)
\in Z$, its image $T_{e,c}\, p(m, m'; 1, 1) = p(e^{-1} m, e^{-1} m'; c, c')$ lies in $Z$ with
$c, c' \ne 0$, so $|S_{e^{-1} m} \,\Delta\, S_{e^{-1} m'}| = 2$. By `case2_adjAut`, $e^{-1}$ lies in
the group, and so does $e$.

"$\supseteq$". For each generator $g$ of the data and each form $q_k$,
$S_{e_g, c_g}(q_k) = \sum_j n_{kj} q_j$ with the integers $n_{kj}$ of the data, checked term by term
(`genCheck_all`). So $S_{e_g, c_g}(I) \subseteq I$. The set of the $e$ with some $c$ is closed under
products, since $S_{e_1, c_1} \circ S_{e_2, c_2} = S_{e_1 e_2, c}$ with
$c_m = (c_2)_m (c_1)_{e_2 m}$, and it contains $1$; in a finite group it is then a subgroup. The
eight generators generate the group (`case2Group_le_closure`). -/
/-- **The geometric Weyl group at CASE2**: the coordinate permutations that preserve the ideal of
the 67 forms after a rescaling of the coordinates by nonzero scalars are exactly the permutations
`S ↦ s(S) ∆ J` of the even subsets of `Fin 6`. This is the Weyl group of type `D_6`, of order 23040
(`case2Group_card`). `positivity_notes.md` 58.10 (ii) computes it, and
`geometric_weyl_group_lean_brief.md`, "Instance 2", states it. This is a theorem on `case2Ideal`.
That `case2Ideal` is the ideal of the tangent cone at CASE2 modulo its vertex space
(`positivity_notes.md`, Theorem 22.1 with Propositions 22.2 and 22.3) is not formalized. -/
theorem monSymmSet_case2 : monSymmSet case2Ideal = (case2Group : Set (Equiv.Perm Case2Coord)) :=
  Set.Subset.antisymm (fun _ he => monSymmSet_case2_subset he) case2Group_subset_monSymmSet

end Case2

end UnionCorr
