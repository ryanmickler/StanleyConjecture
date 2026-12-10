import StanleyConj.S6GeomDefs

/-!
# The geometric Weyl group, the Weyl group of `GL_6` and the torus of the germ

Proofs of the statements `TorusNormalizer`, `GeomWeylGroupIso`, `TorusIdentification`,
`LatticeSubgroup` of `S6GeomDefs.lean`: the geometric Weyl group is `S_6 × ℤ_2`, the Weyl group of
`GL_6` is `S_6`, and the torus of the germ is the torus of `GL_6`. The statements are
`positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026), §57,
Prop. 57.1 (c), (e), (f), (g), ours and unpublished.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## The normalizer of the torus -/

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, proof of Prop. 57.1,
ll. 7376--7379:

(c) Let g diag(s) = diag(s′) g for one s with distinct entries. Then g_{kl} s_l = s′_k g_{kl}, so
the row k of g has at most one nonzero entry, and exactly one because g is invertible; its column
σ(k) is an injective function of k.

The Lean proof takes $s_l = l + 1$. It shows that $\sigma$ is surjective, not that it is injective:
a column that is not of the form $\sigma(k)$ is zero, and then $\det g = 0$. -/
/-- `TorusNormalizer` holds: an invertible `6 × 6` matrix `g` such that, for every `s` with nonzero
entries, `g diag(s) = diag(s') g` for some `s'`, is `diag(d) P_σ` for a permutation `σ` and a
vector `d` with nonzero entries. -/
theorem torusNormalizer : TorusNormalizer := by
  intro g hdet hnorm
  let s : Fin 6 → ℂ := fun l => ((l : ℕ) : ℂ) + 1
  have hs0 : ∀ k, s k ≠ 0 := fun k => Nat.cast_add_one_ne_zero _
  have hsinj : Function.Injective s := by
    intro k l h
    have h1 : ((k : ℕ) : ℂ) = ((l : ℕ) : ℂ) := add_right_cancel h
    exact Fin.ext (Nat.cast_injective h1)
  obtain ⟨s', hs'⟩ := hnorm s hs0
  have hent : ∀ k l, g k l * s l = s' k * g k l := by
    intro k l
    have h := congrFun (congrFun hs' k) l
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hrow : ∀ k, ∃ l, g k l ≠ 0 := by
    intro k
    by_contra hc
    push_neg at hc
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero k hc)
  choose σ hσ using hrow
  have hzero : ∀ k l, l ≠ σ k → g k l = 0 := by
    intro k l hl
    by_contra hne
    apply hl
    apply hsinj
    have h1 := hent k l
    have h2 := hent k (σ k)
    have h3 : s l = s' k := mul_left_cancel₀ hne (by rw [h1, mul_comm])
    have h4 : s (σ k) = s' k := mul_left_cancel₀ (hσ k) (by rw [h2, mul_comm])
    rw [h3, h4]
  have hsurj : Function.Surjective σ := by
    intro c
    by_contra hc
    push_neg at hc
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero c fun k => hzero k c (hc k).symm)
  let σe : Equiv.Perm (Fin 6) := Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨σe, fun k => g k (σ k), hσ, ?_⟩
  ext k l
  rw [Matrix.diagonal_mul]
  have hP : σe.permMatrix ℂ k l = if σ k = l then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm, σe]
    rfl
  rw [hP]
  by_cases h : σ k = l
  · rw [if_pos h, mul_one, h]
  · rw [if_neg h, mul_zero]
    exact hzero k l (Ne.symm h)

/-! ## The group `S_6 × ℤ_2` -/

/-- The identity permutation of `Fin 6` induces the identity permutation of the 20 coordinates. -/
theorem permE_one : permE 1 = 1 := by
  ext m
  apply plSet_injective
  rw [plSet_permE]
  ext k
  simp [Equiv.Perm.one_symm]

/-- `permE (σ τ) = permE σ ∘ permE τ`: `σ ↦ permE σ` is a homomorphism from the permutations of
`Fin 6` to the permutations of the 20 coordinates. -/
theorem permE_mul (σ τ : Equiv.Perm (Fin 6)) : permE (σ * τ) = permE σ * permE τ := by
  ext m
  apply plSet_injective
  rw [Equiv.Perm.mul_apply, plSet_permE, plSet_permE, plSet_permE, Finset.map_map]
  rfl

theorem exists_plSet_mem_not_mem : ∀ k l : Fin 6, k ≠ l → ∃ m, k ∈ plSet m ∧ l ∉ plSet m := by
  decide

theorem exists_plSet_mem_mem : ∀ k l : Fin 6, ∃ m, k ∈ plSet m ∧ l ∈ plSet m := by
  decide

theorem eq_one_of_permE (ρ : Equiv.Perm (Fin 6)) (h : permE ρ = 1) : ρ = 1 := by
  ext k
  by_contra hk
  obtain ⟨m, hm, hm'⟩ := exists_plSet_mem_not_mem k (ρ k) (fun h' => hk (by rw [← h']; rfl))
  apply hm'
  have h1 : plSet (permE ρ m) = plSet m := by rw [h]; rfl
  rw [← h1, plSet_permE]
  exact Finset.mem_map_of_mem _ hm

theorem permE_injective : Function.Injective permE := by
  intro σ τ h
  have h1 : permE (τ⁻¹ * σ) = 1 := by
    rw [permE_mul, h, ← permE_mul, inv_mul_cancel, permE_one]
  have h2 := eq_one_of_permE _ h1
  exact (inv_mul_eq_one.1 h2).symm

theorem complE_mul_self : complE * complE = 1 := by
  ext m
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> rfl

/-- The complement permutation `complE` commutes with `permE σ` for every permutation `σ` of
`Fin 6`. -/
theorem complE_mul_permE (σ : Equiv.Perm (Fin 6)) : complE * permE σ = permE σ * complE := by
  ext m
  apply plSet_injective
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, plSet_complE, plSet_permE, plSet_permE,
    plSet_complE]
  ext k
  simp [Finset.mem_map_equiv]

theorem complE_ne_permE (σ : Equiv.Perm (Fin 6)) : complE ≠ permE σ := by
  intro h
  obtain ⟨m, hm, hm'⟩ := exists_plSet_mem_mem 0 (σ 0)
  have h1 : σ 0 ∈ plSet (permE σ m) := by
    rw [plSet_permE]
    exact Finset.mem_map_of_mem _ hm
  rw [← h, plSet_complE, Finset.mem_compl] at h1
  exact h1 hm'

/-- The elements `permE σ` and `permE σ * complE`. -/
def gsElt (x : Equiv.Perm (Fin 6) × Bool) : Equiv.Perm (YCoord 3) :=
  permE x.1 * (if x.2 then complE else 1)

theorem gsElt_mul (x y : Equiv.Perm (Fin 6) × Bool) :
    gsElt x * gsElt y = gsElt (x.1 * y.1, xor x.2 y.2) := by
  obtain ⟨σ, b⟩ := x
  obtain ⟨τ, c⟩ := y
  have hc := complE_mul_permE τ
  have h2 := complE_mul_self
  cases b <;> cases c <;> simp only [gsElt, permE_mul, if_true, if_false, Bool.xor_false,
    Bool.xor_true, Bool.not_true, Bool.not_false, mul_one, Bool.false_eq_true]
  · rfl
  · rw [mul_assoc, hc, ← mul_assoc]
  · have h3 : complE * (permE τ * complE) = permE τ := by
      rw [← mul_assoc, hc, mul_assoc, h2, mul_one]
    rw [mul_assoc, h3]

theorem gsElt_injective : Function.Injective gsElt := by
  rintro ⟨σ, b⟩ ⟨τ, c⟩ h
  have key : ∀ σ τ : Equiv.Perm (Fin 6), permE σ * complE ≠ permE τ := by
    intro σ τ h'
    apply complE_ne_permE (σ⁻¹ * τ)
    rw [permE_mul, ← h', ← mul_assoc, ← permE_mul, inv_mul_cancel, permE_one, one_mul]
  cases b <;> cases c <;> simp only [gsElt, if_true, if_false, mul_one, Bool.false_eq_true] at h
  · rw [permE_injective h]
  · exact absurd h.symm (key τ σ)
  · exact absurd h (key σ τ)
  · rw [permE_injective (mul_right_cancel h)]

/-- The subgroup of the elements `permE σ` and `permE σ * complE`. -/
def gsSub : Subgroup (Equiv.Perm (YCoord 3)) where
  carrier := Set.range gsElt
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, (gsElt_mul x y).symm⟩
  one_mem' := ⟨(1, false), by simp [gsElt, permE_one]⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(x.1⁻¹, x.2), ?_⟩
    refine eq_inv_of_mul_eq_one_left ?_
    rw [gsElt_mul]
    simp [gsElt, permE_one]

/-- The geometric Weyl group consists exactly of the permutations `permE σ` and
`permE σ * complE`, for `σ` a permutation of `Fin 6`. -/
theorem geomWeylGroup_eq : geomWeylGroup = gsSub := by
  apply le_antisymm
  · rw [geomWeylGroup, Subgroup.closure_le]
    rintro x (⟨σ, rfl⟩ | hx)
    · exact ⟨(σ, false), by simp [gsElt]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨(1, true), by simp [gsElt, permE_one]⟩
  · rintro _ ⟨⟨σ, b⟩, rfl⟩
    have h1 : permE σ ∈ geomWeylGroup := Subgroup.subset_closure (Or.inl ⟨σ, rfl⟩)
    have h2 : complE ∈ geomWeylGroup := Subgroup.subset_closure (Or.inr rfl)
    cases b
    · simpa [gsElt] using h1
    · simpa [gsElt] using geomWeylGroup.mul_mem h1 h2

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, proof of Prop. 57.1 (e),
ll. 7403--7407 of the version of 9 December 2026:

The class of S is not the class of any Λ³P_σ, and S is not in Λ³GL_6: an element of Λ³GL_6 that
normalizes T̂ is Λ³(diag(d) P_σ), which sends the coordinate line of J to that of σ^{−1}(J), and S
sends it to that of J^c; but no permutation σ has σ(J) = J^c for every 3-subset J (take k and a
3-subset J containing k and σ(k); then σ(k) ∈ σ(J) = J^c, which contradicts σ(k) ∈ J).

The Lean statement is about the permutations of the 20 coordinates, and the rest of its proof is,
in TeX: $\sigma \mapsto (J \mapsto \sigma J)$ is a homomorphism. It is injective: if $\rho J = J$
for every $J$ and $\rho k \ne k$, take $J \ni k$ with $\rho k \notin J$. The complement is an
involution and commutes with $J \mapsto \sigma J$. So the elements $\sigma$ and $\sigma \circ c$
($c$ the complement) form a group, they are $2 \cdot 720$ different elements, and they are the
group generated by the $\sigma$ and $c$. -/
/-- `GeomWeylGroupIso` holds: `σ ↦ permE σ` is an injective homomorphism, `complE` is an
involution that commutes with every `permE σ` and is no `permE σ`, and the geometric Weyl group has
`1440` elements. -/
theorem geomWeylGroupIso : GeomWeylGroupIso := by
  refine ⟨permE_mul, permE_injective, complE_mul_self, complE_mul_permE, complE_ne_permE, ?_⟩
  rw [geomWeylGroup_eq]
  show Nat.card (Set.range gsElt) = 1440
  rw [Nat.card_range_of_injective gsElt_injective, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
  rfl

/-! ## The torus of the germ -/

theorem theta_single (k : Fin 6) : theta (Finsupp.single k 1) =
    if h : (k : ℕ) < 3 then
      -(3 : ℤ) • Geo.row ⟨k, h⟩ + (2 : ℤ) • ∑ i, Geo.row i + ∑ j, Geo.col j - Geo.bet
    else
      (3 : ℤ) • Geo.col ⟨k - 3, by omega⟩ - ∑ i, Geo.row i - (2 : ℤ) • ∑ j, Geo.col j +
        (2 : ℤ) • Geo.bet := by
  simp [theta]

/-- `θ(e_0) = -3 row_0 + 2 Σ_i row_i + Σ_j col_j - β`. -/
theorem th0 : theta (Finsupp.single 0 1) =
    -(3 : ℤ) • Geo.row 0 + (2 : ℤ) • ∑ i, Geo.row i + ∑ j, Geo.col j - Geo.bet := by
  rw [theta_single, dif_pos (by decide)]
  rfl

/-- `θ(e_1) = -3 row_1 + 2 Σ_i row_i + Σ_j col_j - β`. -/
theorem th1 : theta (Finsupp.single 1 1) =
    -(3 : ℤ) • Geo.row 1 + (2 : ℤ) • ∑ i, Geo.row i + ∑ j, Geo.col j - Geo.bet := by
  rw [theta_single, dif_pos (by decide)]
  rfl

/-- `θ(e_2) = -3 row_2 + 2 Σ_i row_i + Σ_j col_j - β`. -/
theorem th2 : theta (Finsupp.single 2 1) =
    -(3 : ℤ) • Geo.row 2 + (2 : ℤ) • ∑ i, Geo.row i + ∑ j, Geo.col j - Geo.bet := by
  rw [theta_single, dif_pos (by decide)]
  rfl

/-- `θ(e_3) = 3 col_0 - Σ_i row_i - 2 Σ_j col_j + 2 β`. -/
theorem th3 : theta (Finsupp.single 3 1) =
    (3 : ℤ) • Geo.col 0 - ∑ i, Geo.row i - (2 : ℤ) • ∑ j, Geo.col j + (2 : ℤ) • Geo.bet := by
  rw [theta_single, dif_neg (by decide)]
  rfl

/-- `θ(e_4) = 3 col_1 - Σ_i row_i - 2 Σ_j col_j + 2 β`. -/
theorem th4 : theta (Finsupp.single 4 1) =
    (3 : ℤ) • Geo.col 1 - ∑ i, Geo.row i - (2 : ℤ) • ∑ j, Geo.col j + (2 : ℤ) • Geo.bet := by
  rw [theta_single, dif_neg (by decide)]
  rfl

/-- `θ(e_5) = 3 col_2 - Σ_i row_i - 2 Σ_j col_j + 2 β`. -/
theorem th5 : theta (Finsupp.single 5 1) =
    (3 : ℤ) • Geo.col 2 - ∑ i, Geo.row i - (2 : ℤ) • ∑ j, Geo.col j + (2 : ℤ) • Geo.bet := by
  rw [theta_single, dif_neg (by decide)]
  rfl

theorem sum_plSet {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) (m : YCoord 3) :
    ∑ k ∈ plSet m, f k = ∑ a, f (plT m a) := by
  obtain ⟨hs, h01, h12⟩ := plSet_eq m
  have h02 : plT m 0 < plT m 2 := h01.trans h12
  rw [hs, Fin.sum_univ_three, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    add_assoc]
  · simpa using h12.ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01.ne, h02.ne⟩

theorem theta_plWt (m : YCoord 3) : theta (plWt m) = ∑ a, theta (Finsupp.single (plT m a) 1) := by
  rw [plWt, sum_plSet, map_sum]

theorem theta_eq (γ : Fin 6 →₀ ℤ) : theta γ = ∑ k, γ k • theta (Finsupp.single k 1) := by
  conv_lhs => rw [← Finsupp.univ_sum_single γ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Prop. 57.1 (f) and its
proof, ll. 7363--7366 and 7396--7400:

the weight of 𝕋 on the coordinate z_m is w_{J(m)} at
x̂_i = x_i + ν (i = 0, 1, 2), x̂_{3+j} = y_j − X + ν (j = 0, 1, 2), ν = (X − x_0 − x_1 − x_2)/3.
[...] the map of character lattices is injective (check (f) of 57.2: rank 6).

In TeX, with $\theta(e_k) = 3 \hat x_k$: the 20 identities $\theta(w_{J(m)}) = 3\, w_Y(m)$ are
checked one by one. For the injectivity let $\theta(\gamma) = 0$, $a := \gamma_0 + \gamma_1 +
\gamma_2$, $b := \gamma_3 + \gamma_4 + \gamma_5$. The coefficient of $\beta$ is $2b - a$, that of
$\mathrm{row}_i$ is $2a - b - 3\gamma_i$, that of $\mathrm{col}_j$ is $a - 2b + 3\gamma_{3+j}$. The
sum of the three row coefficients is $3a - 3b$. So $a = b = 0$ and $\gamma = 0$. -/
set_option maxHeartbeats 4000000 in
/-- `TorusIdentification` holds: `θ(w_J) = 3 · wY m` for each of the 20 coordinates `m`, with
`J = plSet m`, and `θ` is injective. -/
theorem torusIdentification : TorusIdentification := by
  refine ⟨fun m => ?_, ?_⟩
  · rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · simp [theta_plWt, plT, th0, th1, th2, th3, th4, th5, wY, wP, hookLp, tt, Fin.sum_univ_three]
      abel
    · fin_cases i <;> fin_cases j <;>
      · simp [theta_plWt, plT, th0, th1, th2, th3, th4, th5, wY, wP, hookLp, tt, Fin.sum_univ_three]
        abel
    · fin_cases i <;> fin_cases j <;>
      · simp [theta_plWt, plT, th0, th1, th2, th3, th4, th5, wY, wP, hookLp, tt, Fin.sum_univ_three]
        abel
    · simp [theta_plWt, plT, th0, th1, th2, th3, th4, th5, wY, wP, hookLp, tt, Fin.sum_univ_three]
      abel
  · rw [injective_iff_map_eq_zero]
    intro γ hγ
    rw [theta_eq, Fin.sum_univ_six] at hγ
    simp only [th0, th1, th2, th3, th4, th5, Fin.sum_univ_three] at hγ
    have hb := DFunLike.congr_fun hγ GBasis.beta
    have hr0 := DFunLike.congr_fun hγ (GBasis.row 0)
    have hr1 := DFunLike.congr_fun hγ (GBasis.row 1)
    have hr2 := DFunLike.congr_fun hγ (GBasis.row 2)
    have hc0 := DFunLike.congr_fun hγ (GBasis.col 0)
    have hc1 := DFunLike.congr_fun hγ (GBasis.col 1)
    have hc2 := DFunLike.congr_fun hγ (GBasis.col 2)
    simp [Geo.row, Geo.col, Geo.bet, Finsupp.single_apply] at hb hr0 hr1 hr2 hc0 hc1 hc2
    ext k
    fin_cases k <;> simp <;> omega

/-! ## The lattice group -/

theorem blockPerm_plSet_A : ∀ (ρ π : Equiv.Perm (Fin 3)) (i j : Fin 3),
    (plSet (.c (.A i j))).map (blockPerm ρ π).toEmbedding = plSet (.c (.A (ρ i) (π j))) := by
  decide

theorem blockPerm_plSet_B : ∀ (ρ π : Equiv.Perm (Fin 3)) (i j : Fin 3),
    (plSet (.c (.B j i))).map (blockPerm ρ π).toEmbedding = plSet (.c (.B (π j) (ρ i))) := by
  decide

theorem blockPerm_plSet_ap : ∀ (ρ π : Equiv.Perm (Fin 3)),
    (plSet .ap).map (blockPerm ρ π).toEmbedding = plSet .ap := by
  decide

theorem blockPerm_plSet_bp : ∀ (ρ π : Equiv.Perm (Fin 3)),
    (plSet (.c .Bp)).map (blockPerm ρ π).toEmbedding = plSet (.c .Bp) := by
  decide

theorem swapHalves_plSet : ∀ m : YCoord 3,
    (plSet (complE m)).map swapHalves.toEmbedding = plSet (match m with
      | .ap => .ap
      | .c (.A i j) => .c (.A j i)
      | .c (.B j i) => .c (.B i j)
      | .c .Bp => .c .Bp) := by
  decide

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Prop. 57.1 (g),
ll. 7368--7372, states the subgroup; its proof there (l. 7400) refers to Proposition 14.2.

In TeX: the statement is an identity of 3-subsets for each coordinate, each $\rho, \pi \in S_3$ and
the exchange of the halves, with $J(A_{ij}) = (\{0,1,2\} \setminus \{i\}) \cup \{3 + j\}$,
$J(B_{ji}) = J(A_{ij})^c$. The Lean proof checks the finitely many cases. -/
/-- `LatticeSubgroup` holds: for `ρ, π` permutations of `Fin 3`, `permE (blockPerm ρ π)` sends
`A_ij` to `A_{ρ i, π j}` and `B_ji` to `B_{π j, ρ i}` and fixes `a_p` and `b_p`, and
`permE swapHalves * complE` sends `A_ij` to `A_ji` and `B_ji` to `B_ij` and fixes `a_p` and
`b_p`. -/
theorem latticeSubgroup : LatticeSubgroup := by
  refine ⟨fun ρ π i j => ⟨?_, ?_⟩, fun ρ π => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_⟩, ?_, ?_⟩
  · apply plSet_injective
    rw [plSet_permE, blockPerm_plSet_A]
  · apply plSet_injective
    rw [plSet_permE, blockPerm_plSet_B]
  · apply plSet_injective
    rw [plSet_permE, blockPerm_plSet_ap]
  · apply plSet_injective
    rw [plSet_permE, blockPerm_plSet_bp]
  · apply plSet_injective
    rw [Equiv.Perm.mul_apply, plSet_permE, swapHalves_plSet]
  · apply plSet_injective
    rw [Equiv.Perm.mul_apply, plSet_permE, swapHalves_plSet]
  · apply plSet_injective
    rw [Equiv.Perm.mul_apply, plSet_permE, swapHalves_plSet]
  · apply plSet_injective
    rw [Equiv.Perm.mul_apply, plSet_permE, swapHalves_plSet]

end

end S6

end UnionCorr
