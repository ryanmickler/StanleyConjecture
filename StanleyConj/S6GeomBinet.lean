import StanleyConj.S6GeomDefs

/-!
# `Λ³g` on the germ at `C = 2`: Cauchy–Binet, the torus and the permutation matrices

Proofs of the statements `GTwPt`, `GL6Preserves`, `GL6Action`, `TorusWeights`, `PermMatrices` of
`S6GeomDefs.lean` (`positivity_notes.md` §57, Prop. 57.1 (a)–(c), version of 10 December 2026,
ours and unpublished; Cauchy–Binet is routine and not cited). Here `minorG g J K` is the
`3 × 3` minor of `g` in the rows `J` and the columns `K` (`S6GeomDefs.lean`), and `plT m` lists the
elements of the 3-subset `plSet m` in increasing order (`S6Wedge.lean`).

* `sum_YCoord3`: a sum over the 20 coordinates, written out.
* `cb3`: Cauchy–Binet for a `3 × 6` matrix times a `6 × 3` matrix.
* `minorG_mul`, `minorG_diagonal`, `minorG_perm`: the minors of a product, of a diagonal matrix and
  of a permutation matrix.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## Sums over the 20 coordinates -/

/-- A sum over the 20 coordinates of `V'_3 ⊕ ℂ` is the term at `a_p`, plus the sum over the `A_ij`,
plus the sum over the `B_ji`, plus the term at `b_p`. -/
theorem sum_YCoord3 {M : Type*} [AddCommMonoid M] (f : YCoord 3 → M) :
    ∑ m, f m = f .ap + ((∑ i : Fin 3, ∑ j : Fin 3, f (.c (.A i j))) +
      ((∑ j : Fin 3, ∑ i : Fin 3, f (.c (.B j i))) + f (.c .Bp))) := by
  let e : YCoord 3 ≃ Unit ⊕ ((Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ Unit)) :=
    { toFun := fun m => match m with
        | .ap => .inl ()
        | .c (.A i j) => .inr (.inl (i, j))
        | .c (.B j i) => .inr (.inr (.inl (j, i)))
        | .c .Bp => .inr (.inr (.inr ()))
      invFun := fun x => match x with
        | .inl _ => .ap
        | .inr (.inl (i, j)) => .c (.A i j)
        | .inr (.inr (.inl (j, i))) => .c (.B j i)
        | .inr (.inr (.inr _)) => .c .Bp
      left_inv := by rintro (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) <;> rfl
      right_inv := by rintro (_ | (⟨i, j⟩ | (⟨j, i⟩ | _))) <;> rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-! ## The triples `plT m` -/

theorem plT_injective : ∀ (m : YCoord 3) (a b : Fin 3), plT m a = plT m b → a = b := by
  decide

theorem mem_plSet_iff : ∀ (m : YCoord 3) (k : Fin 6), k ∈ plSet m ↔ ∃ a, plT m a = k := by
  decide

theorem plT_mem (m : YCoord 3) (a : Fin 3) : plT m a ∈ plSet m :=
  (mem_plSet_iff m _).2 ⟨a, rfl⟩

theorem prod_plSet (s : Fin 6 → ℂ) (m : YCoord 3) : ∏ k ∈ plSet m, s k = ∏ a, s (plT m a) := by
  obtain ⟨hs, h01, h12⟩ := plSet_eq m
  have h02 : plT m 0 < plT m 2 := h01.trans h12
  rw [hs, Fin.prod_univ_three, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton,
    mul_assoc]
  · simpa using h12.ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01.ne, h02.ne⟩

/-- The `3 × 3` minor of `g` in the rows `plSet m` and the columns `plSet m'` is the determinant of
the entries `g (plT m a) (plT m' b)`, where `plT m` lists the elements of `plSet m` in increasing
order. -/
theorem minorG_plSet (g : Matrix (Fin 6) (Fin 6) ℂ) (m m' : YCoord 3) :
    minorG g (plSet m) (plSet m') = Matrix.det (fun a b : Fin 3 => g (plT m a) (plT m' b)) := by
  rw [minorG, dif_pos ⟨plSet_card m, plSet_card m'⟩, plT_eq m, plT_eq m']

/-- The minor of `gᵀ` in the rows `plSet m` and the columns `plSet m'` is the minor of `g` in the
rows `plSet m'` and the columns `plSet m`. -/
theorem minorG_transpose (g : Matrix (Fin 6) (Fin 6) ℂ) (m m' : YCoord 3) :
    minorG g.transpose (plSet m) (plSet m') = minorG g (plSet m') (plSet m) := by
  rw [minorG_plSet, minorG_plSet]
  refine Eq.trans ?_ (Matrix.det_transpose _)
  rfl

/-- If a 3-subset `K` of `Fin 6` differs from the 3-subset `plSet m'`, then some entry `plT m' b`
of `plSet m'` is not in `K`. -/
theorem exists_plT_not_mem {m' : YCoord 3} {K : Finset (Fin 6)} (hK : K.card = 3)
    (h : plSet m' ≠ K) : ∃ b, plT m' b ∉ K := by
  by_contra hc
  push_neg at hc
  apply h
  refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by rw [hK, plSet_card])
  obtain ⟨b, rfl⟩ := (mem_plSet_iff m' k).1 hk
  exact hc b

/-! ## Cauchy–Binet -/

set_option maxHeartbeats 8000000 in
/-- **Cauchy–Binet** for a `3 × 6` matrix `A` and the `6 × 3` matrix with the columns `v`. -/
theorem cb3 (A : Fin 3 → Fin 6 → ℂ) (v : Fin 3 → Fin 6 → ℂ) :
    Matrix.det (fun a b : Fin 3 => ∑ k, A a k * v b k) =
      ∑ m : YCoord 3, Matrix.det (fun a b : Fin 3 => A a (plT m b)) *
        Matrix.det (fun a b : Fin 3 => v b (plT m a)) := by
  show Matrix.det (Matrix.of fun a b : Fin 3 => ∑ k, A a k * v b k) =
    ∑ m : YCoord 3, Matrix.det (Matrix.of fun a b : Fin 3 => A a (plT m b)) *
      Matrix.det (Matrix.of fun a b : Fin 3 => v b (plT m a))
  rw [sum_YCoord3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_six, plT]
  simp [cons6_five]
  ring

/-- Cauchy–Binet for `3 × 3` minors: the minor of `g h` in the rows `plSet m` and the columns
`plSet m'` is `Σ_{m''}` (minor of `g` at `(plSet m, plSet m'')`) · (minor of `h` at
`(plSet m'', plSet m')`), the sum over the 20 coordinates `m''`. -/
theorem minorG_mul (g h : Matrix (Fin 6) (Fin 6) ℂ) (m m' : YCoord 3) :
    minorG (g * h) (plSet m) (plSet m') =
      ∑ m'', minorG g (plSet m) (plSet m'') * minorG h (plSet m'') (plSet m') := by
  rw [minorG_plSet]
  have h1 := cb3 (fun a k => g (plT m a) k) (fun b k => h k (plT m' b))
  simp only [← Matrix.mul_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun m'' _ => ?_
  rw [minorG_plSet, minorG_plSet]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Setting, ll. 7326--7328:

For a 6 × 6 matrix g, Λ³g is the 20 × 20 matrix whose entry (J, K) is the minor of g in the rows J
and the columns K; so Λ³g (v_0 ∧ v_1 ∧ v_2) = g v_0 ∧ g v_1 ∧ g v_2 (Cauchy–Binet) and
Λ³(gh) = Λ³g · Λ³h.

The Lean proof, in TeX. For a $3 \times 6$ matrix $A$ and vectors $v_0, v_1, v_2 \in \mathbb{C}^6$,
$\det\bigl(\sum_k A_{ak} (v_b)_k\bigr)_{a,b} = \sum_{J} \det(A_{a, J_b})_{a,b} \det((v_b)_{J_a})_{a,b}$,
the sum over the 20 subsets $J = \{J_0 < J_1 < J_2\}$ (`cb3`). Mathlib has no Cauchy--Binet formula;
`cb3` is proved as an identity of polynomials in the 36 entries, by expansion. With $A$ the rows
$J(m)$ of $g$ this is the coordinate $m$ of the statement, since $\epsilon_{m'}^2 = 1$. -/
/-- `GTwPt` holds: for every `6 × 6` matrix `g` and vectors `v₀, v₁, v₂ ∈ ℂ⁶`,
`Λ³g (v₀ ∧ v₁ ∧ v₂) = g v₀ ∧ g v₁ ∧ g v₂` in the coordinates `z`. -/
theorem gTwPt : GTwPt := by
  intro g v
  funext m
  have h1 := cb3 (fun a k => g (plT m a) k) v
  simp only [gT, wPt]
  rw [wedge3_plSet]
  have h2 : (fun a b : Fin 3 => (g.mulVec (v b)) (plT m a)) =
      fun a b : Fin 3 => ∑ k, g (plT m a) k * v b k := rfl
  rw [h2, h1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [minorG_plSet, wedge3_plSet]
  linear_combination (eps m * Matrix.det (fun a b : Fin 3 => g (plT m a) (plT m' b)) *
    Matrix.det (fun a b : Fin 3 => v b (plT m' a))) * eps_sq m'

/-! ## `GL_6` preserves `Y_3` -/

theorem eval_gHom (g : Matrix (Fin 6) (Fin 6) ℂ) (z : YCoord 3 → ℂ)
    (f : MvPolynomial (YCoord 3) ℂ) : eval z (gHom g f) = eval (gT g z) f := by
  have h : (eval z).comp (gHom g).toRingHom = eval (gT g z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro m
      simp [gHom, gT, Finset.mul_sum, mul_assoc]
  exact RingHom.congr_fun h f

theorem gT_mem_Dset (g : Matrix (Fin 6) (Fin 6) ℂ) {z : YCoord 3 → ℂ} (hz : z ∈ Dset) :
    gT g z ∈ Dset := by
  obtain ⟨v, rfl⟩ := (mem_Dset_iff z).1 hz
  exact (mem_Dset_iff _).2 ⟨_, gTwPt g v⟩

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, proof of Prop. 57.1,
l. 7376:

(a) Λ³g sends v_0 ∧ v_1 ∧ v_2 to g v_0 ∧ g v_1 ∧ g v_2.

The Lean proof, in TeX. $f \in I(Y_3)$ means that $f$ vanishes on the set $Y^\circ$ of `Yset 3`.
For $z \in Y^\circ$, $z$ is decomposable (`Yset_subset_Dset`), so $\Lambda^3 g\, z$ is decomposable
(`gTwPt`) and is a zero of $I(Y_3)$ (`Dset_subset_zeroLocus`). So $f \circ \Lambda^3 g$ vanishes on
$Y^\circ$. -/
/-- `GL6Preserves` holds: for every `6 × 6` matrix `g`, invertible or not, the substitution of
`Λ³g` maps `Yideal 3` into itself. -/
theorem gL6Preserves : GL6Preserves := by
  intro g f hf
  rw [KTT.mem_Yideal_iff]
  intro z hz
  rw [eval_gHom]
  exact mem_zeroLocus_iff.1 (Dset_subset_zeroLocus (gT_mem_Dset g (Yset_subset_Dset hz))) f hf

/-! ## Diagonal matrices -/

/-- The minor of `diag(s)` in the rows `plSet m` and the columns `plSet m'` is
`Π_{k ∈ plSet m} s_k` if `m = m'` and `0` otherwise. -/
theorem minorG_diagonal (s : Fin 6 → ℂ) (m m' : YCoord 3) :
    minorG (Matrix.diagonal s) (plSet m) (plSet m') =
      if m = m' then ∏ k ∈ plSet m, s k else 0 := by
  rw [minorG_plSet]
  by_cases h : m = m'
  · subst h
    rw [if_pos rfl, prod_plSet]
    have h1 : (fun a b : Fin 3 => Matrix.diagonal s (plT m a) (plT m b)) =
        Matrix.diagonal fun a => s (plT m a) := by
      funext a b
      by_cases hab : a = b
      · subst hab
        simp
      · rw [Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ fun h' => hab (plT_injective m a b h')]
    rw [h1, Matrix.det_diagonal]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := exists_plT_not_mem (m' := m) (K := plSet m') (plSet_card m')
      (fun h' => h (plSet_injective h'))
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    exact Matrix.diagonal_apply_ne _ fun h' => ha (h' ▸ plT_mem m' b)

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Prop. 57.1 (b) and its
proof, ll. 7339--7340 and 7376:

(b) The torus. diag(s) acts on the coordinate p_J by the factor ∏_{k ∈ J} s_k. [...]
(b) The minors of a diagonal matrix.

In TeX: the minor of $\operatorname{diag}(s)$ in the rows $J$ and the columns $K$ has a zero row
for $J \ne K$ (the row of an element of $J \setminus K$), and is the determinant of the diagonal
matrix of the $s_k$, $k \in J$, for $J = K$ (`minorG_diagonal`). The signs cancel,
$\epsilon_m^2 = 1$. -/
/-- `TorusWeights` holds: `Λ³` of the diagonal matrix of `s` multiplies the coordinate `m` by
`Π_{k ∈ plSet m} s_k`, so the coordinate `m` has the weight `plWt m`. -/
theorem torusWeights : TorusWeights := by
  intro s z m
  simp only [gT, minorG_diagonal]
  rw [Finset.sum_eq_single m (fun m' _ h => by rw [if_neg (Ne.symm h), zero_mul, zero_mul])
    (fun h => absurd (Finset.mem_univ m) h), if_pos rfl]
  linear_combination ((∏ k ∈ plSet m, s k) * z m) * eps_sq m

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Setting, ll. 7326--7328
(quoted above `gTwPt`): $\Lambda^3(gh) = \Lambda^3 g \cdot \Lambda^3 h$.

In TeX: $\Lambda^3 1 = 1$ is `torusWeights` at $s = (1, \dots, 1)$. The minor of $gh$ in the rows
$J$ and the columns $K$ is $\sum_L \operatorname{minor}_g(J, L) \operatorname{minor}_h(L, K)$
(`minorG_mul`, from `cb3` with $A$ the rows $J$ of $g$ and $v$ the columns $K$ of $h$), and
$\epsilon_{m''}^2 = 1$. -/
/-- `GL6Action` holds: `Λ³1` is the identity and `Λ³(g h) = Λ³g ∘ Λ³h` for all `6 × 6` matrices
`g`, `h`. -/
theorem gL6Action : GL6Action := by
  refine ⟨?_, fun g h => ?_⟩
  · funext z m
    have h := torusWeights (fun _ => 1) z m
    rw [Matrix.diagonal_one] at h
    rw [h]
    simp
  · funext z m
    simp only [gT, Function.comp, minorG_mul]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m'' _ => Finset.sum_congr rfl fun m' _ => ?_
    linear_combination (-(minorG g (plSet m) (plSet m'') * minorG h (plSet m'') (plSet m') *
      eps m' * z m')) * eps_sq m''

/-! ## Permutation matrices -/

theorem permMatrix_apply (σ : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    σ.permMatrix ℂ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The basis vectors of the triple `plT m`. -/
def eT (m : YCoord 3) : Fin 3 → Fin 6 → ℂ := fun b k => if k = plT m b then 1 else 0

/-- The coordinate at `plSet m` of `e_{K_0} ∧ e_{K_1} ∧ e_{K_2}`, for `K = plSet m'`, is `1` if
`m = m'` and `0` otherwise. -/
theorem wedge3_eT (m m' : YCoord 3) : wedge3 (eT m') (plSet m) = if m = m' then 1 else 0 := by
  have h := minorG_diagonal (fun _ => 1) m m'
  rw [minorG_plSet] at h
  rw [wedge3_plSet]
  have h1 : (fun a b : Fin 3 => eT m' b (plT m a)) =
      fun a b : Fin 3 => Matrix.diagonal (fun _ : Fin 6 => (1 : ℂ)) (plT m a) (plT m' b) := by
    funext a b
    simp [eT, Matrix.diagonal_apply]
  rw [h1, h]
  simp

/-- The minor of the permutation matrix of `σ` in the rows `plSet m` and the columns `plSet m'` is
the sign `permSign σ (plSet m)` if `m' = permE σ m` and `0` otherwise. -/
theorem minorG_perm (σ : Equiv.Perm (Fin 6)) (m m' : YCoord 3) :
    minorG (σ.permMatrix ℂ) (plSet m) (plSet m') =
      if m' = permE σ m then permSign σ (plSet m) else 0 := by
  rw [minorG_plSet]
  by_cases h : m' = permE σ m
  · subst h
    rw [if_pos rfl]
    have h1 := wedge3_comp_perm σ (plSet m) (eT (permE σ m))
    rw [← plSet_permE, wedge3_eT, if_pos rfl, mul_one, wedge3_plSet] at h1
    rw [← h1]
    congr 1
    funext a b
    rw [permMatrix_apply]
    rfl
  · rw [if_neg h]
    obtain ⟨b, hb⟩ := exists_plT_not_mem (m' := m') (K := plSet (permE σ m)) (plSet_card _)
      (fun h' => h (plSet_injective h'))
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a => ?_
    rw [permMatrix_apply, if_neg]
    intro h'
    apply hb
    rw [← h', plSet_permE]
    exact Finset.mem_map_of_mem _ (plT_mem m a)

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, Prop. 57.1 (c),
ll. 7343--7347:

P_σ diag(s) P_σ^{−1} = diag(s ∘ σ), and Λ³P_σ sends the coordinate line of J to the coordinate line
of σ^{−1}(J), with a sign.

In TeX, with $(P_\sigma)_{ij} = [\sigma i = j]$, so that $(P_\sigma v)_k = v_{\sigma k}$. The minor
of $P_\sigma$ in the rows $J$ and the columns $K$ vanishes for $K \ne \sigma J$ (the column of an
element of $K \setminus \sigma J$ is zero). For $K = \sigma J$ it is the coordinate $J$ of
$(e_{K_0} \circ \sigma) \wedge (e_{K_1} \circ \sigma) \wedge (e_{K_2} \circ \sigma)$, which is the
sign of `wedge3_comp_perm` times the coordinate $K$ of $e_{K_0} \wedge e_{K_1} \wedge e_{K_2}$,
which is $1$ (`minorG_perm`). So $\Lambda^3 P_\sigma$ is the signed permutation $T_\sigma$ of
`S6Plucker.lean`. The second statement is $(P_\sigma)_{ij} s_j = s_{\sigma i} (P_\sigma)_{ij}$. -/
/-- `PermMatrices` holds: for every permutation `σ` of `Fin 6` with permutation matrix `P_σ`,
`Λ³P_σ` is the signed permutation `sT (permE σ) (permC σ)`, and
`P_σ diag(s) = diag(s ∘ σ) P_σ` for every `s`. -/
theorem permMatrices : PermMatrices := by
  intro σ
  refine ⟨?_, fun s => ?_⟩
  · funext z m
    simp only [gT, minorG_perm, sT, permC]
    rw [Finset.sum_eq_single (permE σ m)
      (fun m' _ h => by rw [if_neg h, zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    ring
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, permMatrix_apply]
    by_cases h : σ i = j
    · rw [if_pos h, Function.comp, h]
      ring
    · rw [if_neg h]
      ring

end

end S6

end UnionCorr
