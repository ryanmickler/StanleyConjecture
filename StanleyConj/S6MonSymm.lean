import StanleyConj.S6MonDefs
import StanleyConj.S6GeomGroup

/-!
# The geometric Weyl group at `C = 2` is intrinsic to `Y_3`: proofs

Proofs of the three statements of `S6MonDefs.lean`: the monomial symmetries of `Yideal 3` are the
geometric Weyl group. The statements are `positivity_notes.md` (`stanley/hidden_structure_2/`,
version of 10 December 2026), §58, Theorem 58.4 (b) and route §58.8, ours and unpublished. The
automorphism group of the Johnson graph `J(6,3)` is proved here from finite facts on subsets of
`Fin 6`, and no source is cited for it.

* `pairPoint : PairPoint`: a point with exactly two nonzero coordinates `m ≠ m'` lies on `Y_3`
  exactly when `plSet m` and `plSet m'` have two common elements.
* `johnsonAut : JohnsonAut`: a permutation of the 20 coordinates that maps pairs of 3-subsets with
  two common elements to such pairs lies in `geomWeylGroup`.
* `monSymmY3 : MonSymmY3`: the monomial symmetries of `Yideal 3` are exactly `geomWeylGroup`.

Further definitions: `ov m m'` (the number of common elements of `plSet m` and `plSet m'`),
`pairPt m m' a a'` (the point of `PairPoint`), `OvAut e` (`e` preserves `ov`).
-/

open MvPolynomial

namespace UnionCorr

namespace S6

noncomputable section

/-! ## The number of common elements of two 3-subsets -/

/-- The number of common elements of the 3-subsets of two coordinates. -/
def ov (m m' : YCoord 3) : ℕ := (plSet m ∩ plSet m').card

theorem ov_le (m m' : YCoord 3) : ov m m' ≤ 3 := by
  rw [ov, ← plSet_card m]
  exact Finset.card_le_card Finset.inter_subset_left

set_option maxRecDepth 100000 in
theorem ov_eq_three : ∀ m m' : YCoord 3, ov m m' = 3 ↔ m = m' := by
  decide

set_option maxRecDepth 100000 in
/-- Two 3-subsets with one common element have a common neighbour. -/
theorem ov_one_nbr : ∀ m m' : YCoord 3, ov m m' = 1 → ∃ k, ov m k = 2 ∧ ov k m' = 2 := by
  decide

set_option maxRecDepth 100000 in
/-- Two 3-subsets with a common neighbour have a common element. -/
theorem ov_nbr_ne_zero : ∀ m k m' : YCoord 3, ov m k = 2 → ov k m' = 2 → ov m m' ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
/-- A 3-subset is determined by its numbers of common elements with `{0,1,2}`, `{1,2,3}`,
`{1,2,4}`, `{0,2,3}`. -/
theorem ov_rigid : ∀ m m' : YCoord 3, ov m .ap = ov m' .ap →
    ov m (.c (.A 0 0)) = ov m' (.c (.A 0 0)) → ov m (.c (.A 0 1)) = ov m' (.c (.A 0 1)) →
    ov m (.c (.A 1 0)) = ov m' (.c (.A 1 0)) → m = m' := by
  decide

theorem ov_isA : ∀ m : YCoord 3, ov m .ap = 2 → ∃ i j, m = .c (.A i j) := by
  decide

theorem ov_A_A00 : ∀ i j : Fin 3, ov (.c (.A i j)) (.c (.A 0 0)) = 2 →
    (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) := by
  decide

theorem ov_A_A00_A01 : ∀ i j : Fin 3, ov (.c (.A i j)) (.c (.A 0 0)) = 2 →
    ov (.c (.A i j)) (.c (.A 0 1)) = 1 → j = 0 ∧ i ≠ 0 := by
  decide

theorem ov_A_ap : ∀ i j : Fin 3, ov (.c (.A i j)) .ap = 2 := by
  decide

theorem ov_A01_A00 : ov (.c (.A 0 1)) (.c (.A 0 0)) = 2 := by
  decide

theorem ov_A10_A00 : ov (.c (.A 1 0)) (.c (.A 0 0)) = 2 := by
  decide

theorem ov_A10_A01 : ov (.c (.A 1 0)) (.c (.A 0 1)) = 1 := by
  decide

theorem ov_ap_Bp : ov .ap (.c .Bp) ≠ 2 := by
  decide

theorem ov_A_Bp : ∀ i j : Fin 3, ov (.c (.A i j)) (.c .Bp) ≠ 2 := by
  decide

theorem ov_B_Bp : ∀ j i : Fin 3, ov (.c (.B j i)) (.c .Bp) = 2 := by
  decide

theorem ov_complE : ∀ m m' : YCoord 3, ov (complE m) (complE m') = ov m m' := by
  decide

/-! ## Points with two nonzero coordinates -/

/-- The point with the values `a`, `a'` at the coordinates `m`, `m'` and `0` elsewhere. -/
def pairPt (m m' : YCoord 3) (a a' : ℂ) : YCoord 3 → ℂ :=
  fun k => if k = m then a else if k = m' then a' else 0

/-- A rescaled permutation of the coordinates maps the point of `(e k, e k')` to the point of
`(k, k')`. -/
theorem sT_pairPt (e : Equiv.Perm (YCoord 3)) (c : YCoord 3 → ℂ) (k k' : YCoord 3) (a a' : ℂ) :
    sT e c (pairPt (e k) (e k') a a') = pairPt k k' (c k * a) (c k' * a') := by
  funext x
  simp only [sT, pairPt, e.injective.eq_iff]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rw [mul_zero]

theorem permC_ne_zero (σ : Equiv.Perm (Fin 6)) (m : YCoord 3) : permC σ m ≠ 0 := by
  intro h
  have := permC_sq σ m
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem complC_ne_zero (m : YCoord 3) : complC m ≠ 0 := by
  intro h
  have := complC_sq m
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- The permutation `J ↦ σ J` preserves the number of common elements. -/
theorem ov_permE (σ : Equiv.Perm (Fin 6)) (m m' : YCoord 3) :
    ov (permE σ m) (permE σ m') = ov m m' := by
  rw [ov, ov, plSet_permE, plSet_permE, ← Finset.map_inter, Finset.card_map]

theorem matBY_pairPt_zero (m : YCoord 3) (a a' : ℂ) (hm : ∀ j i, m ≠ .c (.B j i)) :
    matBY (pairPt m (.c .Bp) a a') = 0 := by
  ext j i
  simp only [matBY, pairPt, Matrix.zero_apply]
  rw [if_neg (fun h => hm j i h.symm), if_neg (by simp)]

set_option maxHeartbeats 4000000 in
theorem adj_pairPt_B (j i : Fin 3) (a a' : ℂ) :
    (matBY (pairPt (.c (.B j i)) (.c .Bp) a a')).adjugate = 0 := by
  rw [Matrix.adjugate_fin_three]
  ext i' j'
  fin_cases j <;> fin_cases i <;> fin_cases i' <;> fin_cases j' <;> simp [matBY, pairPt]

set_option maxHeartbeats 4000000 in
theorem det_pairPt_B (j i : Fin 3) (a a' : ℂ) :
    (matBY (pairPt (.c (.B j i)) (.c .Bp) a a')).det = 0 := by
  rw [Matrix.det_fin_three]
  fin_cases j <;> fin_cases i <;> simp [matBY, pairPt]

/-- `PairPoint` when the second coordinate is `b_p`. -/
theorem pair_base (m : YCoord 3) (a a' : ℂ) (hm : m ≠ .c .Bp) (ha : a ≠ 0) (ha' : a' ≠ 0) :
    pairPt m (.c .Bp) a a' ∈ zeroLocus ℂ (Yideal 3) ↔ ov m (.c .Bp) = 2 := by
  have hbp : pairPt m (.c .Bp) a a' (.c .Bp) = a' := by
    simp only [pairPt]
    rw [if_neg hm.symm, if_true]
  have hb : pairPt m (.c .Bp) a a' (.c .Bp) ≠ 0 := by rw [hbp]; exact ha'
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · refine ⟨fun hz => ?_, fun h => absurd h ov_ap_Bp⟩
    obtain ⟨-, -, hap⟩ := zeroLocus_bp_subset hz hb
    rw [matBY_pairPt_zero _ _ _ (by simp), Matrix.det_zero] at hap
    exact absurd (by simpa [pairPt] using hap) ha
  · refine ⟨fun hz => ?_, fun h => absurd h (ov_A_Bp i j)⟩
    obtain ⟨-, hA, -⟩ := zeroLocus_bp_subset hz hb
    have h := hA i j
    rw [matBY_pairPt_zero _ _ _ (by simp), Matrix.adjugate_zero] at h
    exact absurd (by simpa [pairPt] using h) ha
  · refine ⟨fun _ => ov_B_Bp j i, fun _ => Dset_subset_zeroLocus (Yset_subset_Dset ⟨hb, ?_, ?_⟩)⟩
    · intro i' j'
      rw [adj_pairPt_B]
      simp [pairPt]
    · rw [det_pairPt_B]
      simp [pairPt]
  · exact absurd rfl hm

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58.8, statement 2 (there
referred to check A2 of 58.5, a computation). The Lean proof, in TeX.

Let $Z$ be the zero set of $I(Y_3)$ and $p(m, m'; a, a')$ the point with the values $a$ at $m$, $a'$
at $m'$ and $0$ elsewhere. For a permutation $e$ of the coordinates and scalars $c$, the map
$T_{e,c} z := (c_k z_{e(k)})_k$ satisfies
$T_{e,c}\, p(e k, e k'; a, a') = p(k, k'; c_k a, c_{k'} a')$ (`sT_pairPt`).

(1) The case $m' = b_p$, $J(b_p) = \{3,4,5\}$ (`pair_base`). A point of $Z$ with $b_p \ne 0$
satisfies $A = \operatorname{adj}(B)/b_p$ and $a_p = -\det(B)/b_p^2$ (`zeroLocus_bp_subset`), and
every point with $b_p \ne 0$ and these two equations lies in $Z$. If $m = a_p$ or $m = A_{ij}$ then
$B = 0$ at $p$, so $a_p = 0$ and $A = 0$ at every point of $Z$ of this form, and $a \ne 0$;
$|J(a_p) \cap \{3,4,5\}| = 0$ and $|J(A_{ij}) \cap \{3,4,5\}| = 1$. If $m = B_{ji}$ then $B$ has one
nonzero entry, so $\operatorname{adj}(B) = 0$ and $\det B = 0$, and $A = 0$, $a_p = 0$ at $p$, so
$p \in Z$; $|J(B_{ji}) \cap \{3,4,5\}| = 2$.

(2) The general case. Choose $\sigma \in S_6$ with $\sigma J(m') = \{3,4,5\}$, and let
$e_\sigma$ be the permutation $J \mapsto \sigma J$ of the coordinates, with the signs $c_\sigma$
(`permC`), so that $T_{e_\sigma, c_\sigma}$ and $T_{e_{\sigma^{-1}}, c_{\sigma^{-1}}}$ map $Z$ into
itself (`sHom_perm_mem`, `sT_mem_zeroLocus`). Let $k := e_\sigma m$; then $e_\sigma m' = b_p$ and
$|J(k) \cap \{3,4,5\}| = |J(m) \cap J(m')|$. If $p(m, m'; a, a') \in Z$ then, since
$m = e_{\sigma^{-1}} k$ and $m' = e_{\sigma^{-1}} b_p$, the point
$T_{e_{\sigma^{-1}}, c_{\sigma^{-1}}}\, p(m, m'; a, a') = p(k, b_p; c a, c' a')$ lies in $Z$ with
$c, c' \ne 0$, and (1) gives $|J(m) \cap J(m')| = 2$. Conversely, if $|J(m) \cap J(m')| = 2$ then
by (1) $p(k, b_p; a/c_\sigma(m), a'/c_\sigma(m')) \in Z$, and its image under
$T_{e_\sigma, c_\sigma}$ is $p(m, m'; a, a')$. -/
/-- `PairPoint` holds: for coordinates `m ≠ m'` and `a, a' ≠ 0`, the point with the values `a`,
`a'` at `m`, `m'` and `0` elsewhere lies on `Y_3` if and only if `plSet m` and `plSet m'` have two
common elements. -/
theorem pairPoint : PairPoint := by
  intro m m' a a' hne ha ha'
  show pairPt m m' a a' ∈ zeroLocus ℂ (Yideal 3) ↔ ov m m' = 2
  obtain ⟨σ, hσ⟩ := exists_perm_map (plSet m') (plSet (.c .Bp)) (by rw [plSet_card, plSet_card])
  have he : permE σ m' = .c .Bp := by
    apply plSet_injective
    rw [plSet_permE, hσ]
  have hk : permE σ m ≠ .c .Bp := fun h => hne ((permE σ).injective (h.trans he.symm))
  have hov : ov (permE σ m) (.c .Bp) = ov m m' := by
    rw [← he]
    exact ov_permE σ m m'
  have hinv : ∀ x, permE σ⁻¹ (permE σ x) = x := by
    intro x
    rw [← Equiv.Perm.mul_apply, ← permE_mul, inv_mul_cancel, permE_one]
    rfl
  constructor
  · intro hz
    rw [← hov]
    have h1 := sT_mem_zeroLocus (permE σ⁻¹) (permC σ⁻¹) (fun f hf => sHom_perm_mem σ⁻¹ hf)
      (z := pairPt (permE σ⁻¹ (permE σ m)) (permE σ⁻¹ (permE σ m')) a a')
      (by rw [hinv, hinv]; exact hz)
    rw [sT_pairPt, he] at h1
    exact (pair_base _ _ _ hk (mul_ne_zero (permC_ne_zero _ _) ha)
      (mul_ne_zero (permC_ne_zero _ _) ha')).1 h1
  · intro h
    have hb := (pair_base (permE σ m) (a / permC σ m) (a' / permC σ m') hk
      (div_ne_zero ha (permC_ne_zero σ m)) (div_ne_zero ha' (permC_ne_zero σ m'))).2 (hov.trans h)
    rw [← he] at hb
    have h1 := sT_mem_zeroLocus (permE σ) (permC σ) (fun f hf => sHom_perm_mem σ hf) hb
    have e1 : permC σ m * (a / permC σ m) = a := by
      field_simp [permC_ne_zero σ m]
    have e2 : permC σ m' * (a' / permC σ m') = a' := by
      field_simp [permC_ne_zero σ m']
    rw [sT_pairPt, e1, e2] at h1
    exact h1

/-! ## The automorphisms of the Johnson graph -/

/-- A permutation of the coordinates that preserves the number of common elements. -/
def OvAut (e : Equiv.Perm (YCoord 3)) : Prop := ∀ m m', ov (e m) (e m') = ov m m'

/-- If `e` and `f` preserve the number of common elements of the 3-subsets, so does `e * f`. -/
theorem OvAut.mul {e f : Equiv.Perm (YCoord 3)} (he : OvAut e) (hf : OvAut f) : OvAut (e * f) := by
  intro m m'
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he, hf]

theorem ovAut_permE (σ : Equiv.Perm (Fin 6)) : OvAut (permE σ) := ov_permE σ

theorem ovAut_complE : OvAut complE := ov_complE

theorem permE_mem (σ : Equiv.Perm (Fin 6)) : permE σ ∈ geomWeylGroup :=
  Subgroup.subset_closure (Or.inl ⟨σ, rfl⟩)

theorem complE_mem : complE ∈ geomWeylGroup :=
  Subgroup.subset_closure (Or.inr rfl)

/-- If `g` and `g * e` lie in the geometric Weyl group, so does `e`. -/
theorem mem_of_mul_mem {g e : Equiv.Perm (YCoord 3)} (hg : g ∈ geomWeylGroup)
    (h : g * e ∈ geomWeylGroup) : e ∈ geomWeylGroup :=
  (Subgroup.mul_mem_cancel_left geomWeylGroup hg).1 h

theorem blockPerm_A (ρ π : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    permE (blockPerm ρ π) (.c (.A i j)) = .c (.A (ρ i) (π j)) :=
  (latticeSubgroup.1 ρ π i j).1

theorem blockPerm_ap (ρ π : Equiv.Perm (Fin 3)) : permE (blockPerm ρ π) .ap = .ap :=
  (latticeSubgroup.2.1 ρ π).1

theorem transp_A (i j : Fin 3) : (permE swapHalves * complE) (.c (.A i j)) = .c (.A j i) :=
  (latticeSubgroup.2.2.1 i j).1

theorem transp_ap : (permE swapHalves * complE) .ap = .ap :=
  latticeSubgroup.2.2.2.1

/-- With one common element: preserved by a permutation that preserves "two common elements" in
both directions. -/
theorem ov_one_of_adj (f : Equiv.Perm (YCoord 3))
    (hf : ∀ m m', ov m m' = 2 ↔ ov (f m) (f m') = 2) (m m' : YCoord 3) (h : ov m m' = 1) :
    ov (f m) (f m') = 1 := by
  obtain ⟨k, hk1, hk2⟩ := ov_one_nbr m m' h
  have h0 := ov_nbr_ne_zero _ _ _ ((hf m k).1 hk1) ((hf k m').1 hk2)
  have h2 : ov (f m) (f m') ≠ 2 := fun h' => by
    have := (hf m m').2 h'
    omega
  have h3 : ov (f m) (f m') ≠ 3 := fun h' => by
    have := (ov_eq_three m m').2 (f.injective ((ov_eq_three _ _).1 h'))
    omega
  have := ov_le (f m) (f m')
  omega

/-- A permutation that maps pairs with two common elements to such pairs preserves the number of
common elements. -/
theorem ovAut_of_adj (e : Equiv.Perm (YCoord 3))
    (h : ∀ m m', ov m m' = 2 → ov (e m) (e m') = 2) : OvAut e := by
  have hpow : ∀ (n : ℕ) (m m' : YCoord 3), ov m m' = 2 → ov ((e ^ n) m) ((e ^ n) m') = 2 := by
    intro n
    induction n with
    | zero => intro m m' hh; simpa using hh
    | succ n ih =>
      intro m m' hh
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih _ _ (h _ _ hh)
  have hback : ∀ x, (e ^ (orderOf e - 1)) (e x) = x := by
    intro x
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
    rfl
  have hiff : ∀ m m', ov m m' = 2 ↔ ov (e m) (e m') = 2 := by
    intro m m'
    refine ⟨h m m', fun hh => ?_⟩
    have := hpow (orderOf e - 1) _ _ hh
    rwa [hback, hback] at this
  have hiff' : ∀ m m', ov m m' = 2 ↔ ov (e⁻¹ m) (e⁻¹ m') = 2 := by
    intro m m'
    have := hiff (e⁻¹ m) (e⁻¹ m')
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  intro m m'
  have h3 : ov m m' = 3 ↔ ov (e m) (e m') = 3 := by
    rw [ov_eq_three, ov_eq_three, e.injective.eq_iff]
  have h2 := hiff m m'
  have h1 : ov m m' = 1 ↔ ov (e m) (e m') = 1 := by
    refine ⟨ov_one_of_adj e hiff m m', fun hh => ?_⟩
    have := ov_one_of_adj e⁻¹ hiff' _ _ hh
    rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have := ov_le m m'
  have := ov_le (e m) (e m')
  omega

/-- A permutation that preserves the number of common elements and fixes `{0,1,2}`, `{1,2,3}`,
`{1,2,4}`, `{0,2,3}` is the identity. -/
theorem eq_one_of_fix (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap)
    (h1 : e (.c (.A 0 0)) = .c (.A 0 0)) (h2 : e (.c (.A 0 1)) = .c (.A 0 1))
    (h3 : e (.c (.A 1 0)) = .c (.A 1 0)) : e = 1 := by
  ext m
  refine ov_rigid (e m) m ?_ ?_ ?_ ?_
  · have := hA m .ap
    rwa [h0] at this
  · have := hA m (.c (.A 0 0))
    rwa [h1] at this
  · have := hA m (.c (.A 0 1))
    rwa [h2] at this
  · have := hA m (.c (.A 1 0))
    rwa [h3] at this

/-- The value of `e` at an `A_{i'j'}` is an `A_ij`, when `e` fixes `a_p`. -/
theorem exists_A (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap) (i' j' : Fin 3) :
    ∃ i j, e (.c (.A i' j')) = .c (.A i j) := by
  apply ov_isA
  have := hA (.c (.A i' j')) .ap
  rw [h0] at this
  rw [this]
  exact ov_A_ap i' j'

/-- A permutation of the coordinates that preserves the number of common elements and fixes `a_p`,
`A_00` and `A_01` lies in the geometric Weyl group. -/
theorem mem_of_fix3 (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap)
    (h1 : e (.c (.A 0 0)) = .c (.A 0 0)) (h2 : e (.c (.A 0 1)) = .c (.A 0 1)) :
    e ∈ geomWeylGroup := by
  obtain ⟨i, j, hij⟩ := exists_A e hA h0 1 0
  have c1 : ov (.c (.A i j)) (.c (.A 0 0)) = 2 := by
    have := hA (.c (.A 1 0)) (.c (.A 0 0))
    rw [hij, h1] at this
    rw [this]
    exact ov_A10_A00
  have c2 : ov (.c (.A i j)) (.c (.A 0 1)) = 1 := by
    have := hA (.c (.A 1 0)) (.c (.A 0 1))
    rw [hij, h2] at this
    rw [this]
    exact ov_A10_A01
  obtain ⟨hj, hi⟩ := ov_A_A00_A01 i j c1 c2
  subst hj
  have hρ0 : Equiv.swap i 1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (by decide)
  apply mem_of_mul_mem (permE_mem (blockPerm (Equiv.swap i 1) 1))
  rw [eq_one_of_fix _ ((ovAut_permE _).mul hA) ?_ ?_ ?_ ?_]
  · exact one_mem _
  · rw [Equiv.Perm.mul_apply, h0, blockPerm_ap]
  · rw [Equiv.Perm.mul_apply, h1, blockPerm_A, hρ0]
    rfl
  · rw [Equiv.Perm.mul_apply, h2, blockPerm_A, hρ0]
    rfl
  · rw [Equiv.Perm.mul_apply, hij, blockPerm_A, Equiv.swap_apply_left]
    rfl

theorem mem_of_fix2' (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap)
    (h1 : e (.c (.A 0 0)) = .c (.A 0 0)) (j : Fin 3) (hj : j ≠ 0)
    (h2 : e (.c (.A 0 1)) = .c (.A 0 j)) : e ∈ geomWeylGroup := by
  have hπ0 : Equiv.swap j 1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (by decide)
  apply mem_of_mul_mem (permE_mem (blockPerm 1 (Equiv.swap j 1)))
  apply mem_of_fix3 _ ((ovAut_permE _).mul hA)
  · rw [Equiv.Perm.mul_apply, h0, blockPerm_ap]
  · rw [Equiv.Perm.mul_apply, h1, blockPerm_A, hπ0]
    rfl
  · rw [Equiv.Perm.mul_apply, h2, blockPerm_A, Equiv.swap_apply_left]
    rfl

/-- A permutation of the coordinates that preserves the number of common elements and fixes `a_p`
and `A_00` lies in the geometric Weyl group. -/
theorem mem_of_fix2 (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap)
    (h1 : e (.c (.A 0 0)) = .c (.A 0 0)) : e ∈ geomWeylGroup := by
  obtain ⟨i, j, hij⟩ := exists_A e hA h0 0 1
  have c1 : ov (.c (.A i j)) (.c (.A 0 0)) = 2 := by
    have := hA (.c (.A 0 1)) (.c (.A 0 0))
    rw [hij, h1] at this
    rw [this]
    exact ov_A01_A00
  rcases ov_A_A00 i j c1 with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · subst hi
    exact mem_of_fix2' e hA h0 h1 j hj hij
  · subst hj
    have ht : permE swapHalves * complE ∈ geomWeylGroup :=
      geomWeylGroup.mul_mem (permE_mem _) complE_mem
    apply mem_of_mul_mem ht
    apply mem_of_fix2' _ (((ovAut_permE _).mul ovAut_complE).mul hA) ?_ ?_ i hi
    · rw [Equiv.Perm.mul_apply, hij, transp_A]
    · rw [Equiv.Perm.mul_apply, h0, transp_ap]
    · rw [Equiv.Perm.mul_apply, h1, transp_A]

/-- A permutation of the coordinates that preserves the number of common elements and fixes `a_p`
lies in the geometric Weyl group. -/
theorem mem_of_fix1 (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) (h0 : e .ap = .ap) :
    e ∈ geomWeylGroup := by
  obtain ⟨i, j, hij⟩ := exists_A e hA h0 0 0
  apply mem_of_mul_mem (permE_mem (blockPerm (Equiv.swap i 0) (Equiv.swap j 0)))
  apply mem_of_fix2 _ ((ovAut_permE _).mul hA)
  · rw [Equiv.Perm.mul_apply, h0, blockPerm_ap]
  · rw [Equiv.Perm.mul_apply, hij, blockPerm_A, Equiv.swap_apply_left, Equiv.swap_apply_left]

theorem mem_of_ovAut (e : Equiv.Perm (YCoord 3)) (hA : OvAut e) : e ∈ geomWeylGroup := by
  obtain ⟨σ, hσ⟩ := exists_perm_map (plSet (e .ap)) (plSet .ap) (by rw [plSet_card, plSet_card])
  apply mem_of_mul_mem (permE_mem σ)
  apply mem_of_fix1 _ ((ovAut_permE _).mul hA)
  rw [Equiv.Perm.mul_apply]
  apply plSet_injective
  rw [plSet_permE, hσ]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58.8, statement 3 and its
proof from the finite facts (i) to (vi) on stars and tops. The Lean proof follows the variant of
the route in which $e$ is composed with elements of the group until it fixes four vertices; it uses
the finite facts (a) to (e) below, each checked in Lean over the twenty 3-subsets, and no search
over permutations. In TeX.

Write $o(J, J') := |J \cap J'|$, and $J \sim J'$ when $o(J, J') = 2$. Let $G$ be the group of the
permutations $J \mapsto \sigma J$ and $J \mapsto (\sigma J)^c$, $\sigma \in S_6$; its elements
preserve $o$. Finite facts:
(a) $o(J, J') = 3$ exactly when $J = J'$;
(b) if $o(J, J') = 1$ then $J \sim K \sim J'$ for some $K$, and if $J \sim K \sim J'$ then
$o(J, J') \ne 0$;
(c) $J$ is determined by its four numbers $o(J, K)$, $K \in \{012, 123, 124, 023\}$;
(d) the $J \sim 012$ are the nine sets $A_{ij} := (\{0,1,2\} \setminus \{i\}) \cup \{3 + j\}$;
(e) $A_{ij} \sim A_{00}$ exactly when $i = 0 \ne j$ or $j = 0 \ne i$; and $A_{ij} \sim A_{00}$,
$o(A_{ij}, A_{01}) = 1$ imply $j = 0 \ne i$.

Step 1. $e$ maps $\sim$ to $\sim$, and $e^{-1} = e^{N-1}$ for the order $N$ of $e$, so $e^{-1}$ maps
$\sim$ to $\sim$. By (a), $o = 3$ is preserved by $e$ in both directions. By (b), if
$o(J, J') = 1$ then $o(eJ, eJ') \notin \{0, 2, 3\}$, so it is $1$; the same holds for $e^{-1}$. So
$e$ preserves $o = 1, 2, 3$ in both directions, hence $o$.

Step 2. Choose $\sigma$ with $\sigma\, e(012) = 012$ and replace $e$ by $\sigma e$. Now
$e(012) = 012$, and by (d) $e$ maps each $A_{i'j'}$ to an $A_{ij}$.
With $e(A_{00}) = A_{ij}$, compose with the permutation $A_{kl} \mapsto A_{\rho k, \pi l}$,
$\rho = (i\,0)$, $\pi = (j\,0)$, an element of $G$ fixing $012$ (induced by $\rho$ on $\{0,1,2\}$
and $\pi$ on $\{3,4,5\}$). Now $e(A_{00}) = A_{00}$.
By (e), $e(A_{01}) = A_{0j}$ with $j \ne 0$ or $A_{i0}$ with $i \ne 0$. In the second case compose
with $A_{kl} \mapsto A_{lk}$, the element $J \mapsto (\tau J)^c$ of $G$ with $\tau$ the exchange of
the halves $k \leftrightarrow k + 3$; it fixes $012$ and $A_{00}$. Then compose with $\pi = (j\,1)$,
which fixes $0$. Now $e(A_{01}) = A_{01}$.
By (e), $e(A_{10}) = A_{i0}$ with $i \ne 0$; compose with $\rho = (i\,1)$, which fixes $0$. Now $e$
fixes $012$, $A_{00} = 123$, $A_{01} = 124$, $A_{10} = 023$.

Step 3. For every $J$ and each of these four $K$, $o(eJ, K) = o(eJ, eK) = o(J, K)$, so $eJ = J$ by
(c). So the product of the original $e$ with an element of $G$ is the identity, and $e \in G$. -/
/-- `JohnsonAut` holds: a permutation of the 20 coordinates that maps every pair of coordinates
whose 3-subsets have two common elements to such a pair lies in the geometric Weyl group. -/
theorem johnsonAut : JohnsonAut :=
  fun e h => mem_of_ovAut e (ovAut_of_adj e h)

/-! ## The monomial symmetries of `Yideal 3` -/

/-- The composite of two rescaled permutations of the coordinates. -/
theorem sHom_comp (e₁ e₂ : Equiv.Perm (YCoord 3)) (c₁ c₂ : YCoord 3 → ℂ)
    (f : MvPolynomial (YCoord 3) ℂ) :
    sHom e₁ c₁ (sHom e₂ c₂ f) = sHom (e₁ * e₂) (fun m => c₂ m * c₁ (e₂ m)) f := by
  have h : (sHom e₁ c₁).comp (sHom e₂ c₂) = sHom (e₁ * e₂) (fun m => c₂ m * c₁ (e₂ m)) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp only [AlgHom.comp_apply, sHom_X, map_mul, algHom_C, algebraMap_eq, C_mul,
      Equiv.Perm.mul_apply]
    ring
  exact AlgHom.congr_fun h f

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58.8, "4 from 2 and 3". In
TeX, with $S_{e,c}$ the substitution $X_m \mapsto c_m X_{e(m)}$ and $T_{e,c} z = (c_m z_{e(m)})_m$,
so that $(S_{e,c} f)(z) = f(T_{e,c} z)$.

"$\supseteq$". An element of the geometric Weyl group is $e_\sigma$ or $e_\sigma \circ \kappa$,
with $e_\sigma$ the permutation $J \mapsto \sigma J$ and $\kappa$ the complement
(`geomWeylGroup_eq`). $S_{e_\sigma, c_\sigma}$ (`sHom_perm_mem`) and $S_{\kappa, c_\kappa}$
(`complC`) map $I(Y_3)$ into itself, and
$S_{e_1, c_1} \circ S_{e_2, c_2} = S_{e_1 e_2, c}$ with $c_m = (c_2)_m (c_1)_{e_2 m} \ne 0$.

"$\subseteq$". Let $S_{e,c}$ map $I(Y_3)$ into itself, $c_m \ne 0$. Then $T_{e,c}$ maps the zero set
$Z$ into itself. Let $|J(m) \cap J(m')| = 2$; then $m \ne m'$ and the point $p(m, m'; 1, 1)$ lies in
$Z$ by `pairPoint`. Its image under $T_{e,c}$ is
$p(e^{-1} m, e^{-1} m'; c_{e^{-1} m}, c_{e^{-1} m'})$, a point of $Z$ with two nonzero coordinates,
so $|J(e^{-1} m) \cap J(e^{-1} m')| = 2$ by `pairPoint`. By `johnsonAut`, $e^{-1}$ lies in the
geometric Weyl group, and so does $e$. -/
/-- `MonSymmY3` holds: a permutation `e` of the 20 coordinates admits nonzero scalars `c` with
`sHom e c (Yideal 3) ⊆ Yideal 3` if and only if `e` lies in the geometric Weyl group. -/
theorem monSymmY3 : MonSymmY3 := by
  intro e
  constructor
  · rintro ⟨c, hc, hI⟩
    refine inv_mem_iff.1 (johnsonAut e⁻¹ fun m m' h => ?_)
    have hne : m ≠ m' := by
      rintro rfl
      rw [Finset.inter_self, plSet_card] at h
      omega
    have hne' : e⁻¹ m ≠ e⁻¹ m' := fun h' => hne (e⁻¹.injective h')
    have h1 : pairPt m m' 1 1 ∈ zeroLocus ℂ (Yideal 3) :=
      (pairPoint m m' 1 1 hne one_ne_zero one_ne_zero).2 h
    have h2 := sT_mem_zeroLocus e c hI
      (z := pairPt (e (e⁻¹ m)) (e (e⁻¹ m')) 1 1)
      (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h1)
    rw [sT_pairPt] at h2
    exact (pairPoint _ _ _ _ hne' (mul_ne_zero (hc _) one_ne_zero)
      (mul_ne_zero (hc _) one_ne_zero)).1 h2
  · intro h
    rw [geomWeylGroup_eq] at h
    obtain ⟨⟨σ, b⟩, rfl⟩ := h
    cases b
    · have he : gsElt (σ, false) = permE σ := by simp [gsElt]
      rw [he]
      exact ⟨permC σ, permC_ne_zero σ, fun f hf => sHom_perm_mem σ hf⟩
    · have he : gsElt (σ, true) = permE σ * complE := by simp [gsElt]
      rw [he]
      refine ⟨fun m => complC m * permC σ (complE m),
        fun m => mul_ne_zero (complC_ne_zero m) (permC_ne_zero σ _), fun f hf => ?_⟩
      rw [← sHom_comp]
      exact sHom_perm_mem σ (sHom_mem _ _ (fun _ hz => sT_compl_mem_Dset hz) hf)

end

end S6

end UnionCorr
