import StanleyConj.GenMonSymm
import StanleyConj.GenTCMaps
import StanleyConj.WindowTools

/-!
# The geometric Weyl group and the geometric symmetry group of a cone: the common lemmas

This file proves the lemmas on the substitution `monHom e c` of a signed permutation and on the
groups `monSymm I` and `linSymm I` of an ideal `I` that are used for every cone: composition and
inverses of `monHom`, the groups as subgroups, their behavior under the tangent cone ideal, and the
invariance of the Hilbert function, the `K`-polynomial and the multidegree. The definitions
`monHom`, `monPt`, `monSymmSet`, `linSubst`, `linSymmSet` are in `GenMonSymm.lean`.

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`, called the notes in this file),
§58 (8 December 2026, names corrected 9 December 2026, refereed, repairs applied): Definition 58.1,
Lemma 58.2 and Proposition 58.3. The results are ours and unpublished. The ring theory lemma
`map_eq_of_map_le_of_surjective` is a standard argument with the ascending chain condition.

* `monHom_X`, `eval_monHom`, `monHom_comp`, `monHom_one`, `monHom_monInv`, `monInv_monHom`: the
  substitution `X m ↦ c m · X (e m)`, its map of points, its composition law
  `(monHom e c).comp (monHom e' c') = monHom (e * e') (m ↦ c' m · c (e' m))`, and its inverse
  `monInv e c = monHom e⁻¹ (m ↦ (c (e⁻¹ m))⁻¹)` when every `c m` is nonzero.
* `map_eq_of_map_le_of_surjective`: a surjective endomorphism of a Noetherian ring that maps an
  ideal `I` into `I` maps it onto `I`.
* `monSymm I`, `linSymm I`: the subgroups with carriers `monSymmSet I` and `linSymmSet I`.
* `linSubst_eq_monHom`, `monMat`, `mem_monSymm_iff_linSymm`: the substitution of the monomial matrix
  `diagonal c * P_e` is `monHom e c`, so `e ∈ monSymm I` exactly when some monomial matrix with the
  permutation `e` lies in `linSymm I` (the last sentence of Lemma 58.2).
* `tangentConeIdeal_map_le`: an algebra map that sends every coordinate to a linear form and maps
  `J` into `J'` maps the tangent cone ideal of `J` into that of `J'`.
* `monSymm_le_tangentConeIdeal`, `linSymm_le_tangentConeIdeal`:
  `monSymm I ≤ monSymm (tangentConeIdeal I)` and `linSymm I ≤ linSymm (tangentConeIdeal I)`.
* `hilb_monHom`, `kPoly_monHom`, `mdeg_monHom`: for `e ∈ monSymm I`, the Hilbert function, the
  `K`-polynomial and the multidegree of `I` for the grading `w ∘ e` are those for `w`.
* `mdeg_twist`, `mdeg_twist_of_map_le`: the form of `S6.mdeg_twist` (`S6Hilbert.lean`) in a general
  file. Let `κ` be a bijection of the degrees compatible with `e`, and `F` an injective algebra map
  of `ℚ[G]` with `F (lin γ) = lin (κ γ)`. Then `F` fixes the multidegree.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace MonSymm

noncomputable section

/-! ## The substitution of a signed permutation -/

section MonHom

variable {σ : Type*}

/-- `monHom e c` sends the coordinate `X m` to `c m · X (e m)`. -/
@[simp]
theorem monHom_X (e : Equiv.Perm σ) (c : σ → ℂ) (m : σ) :
    monHom e c (X m) = C (c m) * X (e m) := by
  simp [monHom]

/-- **The map of points of `monHom e c`**: `eval z (monHom e c f) = eval (monPt e c z) f`. -/
theorem eval_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (z : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval z (monHom e c f) = eval (monPt e c z) f := by
  have h : (eval z).comp (monHom e c).toRingHom = eval (monPt e c z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro m
      simp [monPt]
  exact RingHom.congr_fun h f

/-- **The composition law**: `(monHom e c).comp (monHom e' c')` sends `X m` to
`c' m · c (e' m) · X (e (e' m))`, and `e (e' m) = (e * e') m` in `Equiv.Perm σ`. -/
theorem monHom_comp (e e' : Equiv.Perm σ) (c c' : σ → ℂ) :
    (monHom e c).comp (monHom e' c') = monHom (e * e') (fun m => c' m * c (e' m)) := by
  apply MvPolynomial.algHom_ext
  intro m
  simp only [AlgHom.comp_apply, monHom_X, map_mul, algHom_C, algebraMap_eq, Equiv.Perm.mul_apply]
  ring

/-- `monHom 1 1` is the identity. -/
theorem monHom_one : monHom (1 : Equiv.Perm σ) (fun _ => 1) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro m
  simp

/-- **The inverse substitution**: `X m ↦ (c (e⁻¹ m))⁻¹ · X (e⁻¹ m)`. -/
def monInv (e : Equiv.Perm σ) (c : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  monHom e⁻¹ fun m => (c (e⁻¹ m))⁻¹

/-- `monHom e c ∘ monInv e c` is the identity when every `c m` is nonzero. -/
theorem monHom_comp_monInv (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) :
    (monHom e c).comp (monInv e c) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro m
  rw [AlgHom.comp_apply, monInv, monHom_X, map_mul, monHom_X, algHom_C, algebraMap_eq,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hc _), C_1, one_mul, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]
  rfl

/-- `monInv e c ∘ monHom e c` is the identity when every `c m` is nonzero. -/
theorem monInv_comp_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) :
    (monInv e c).comp (monHom e c) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro m
  rw [AlgHom.comp_apply, monHom_X, map_mul, monInv, monHom_X, algHom_C, algebraMap_eq,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc _), C_1,
    one_mul]
  rfl

/-- `monHom e c (monInv e c f) = f` for every polynomial `f`, when every `c m` is nonzero. -/
theorem monHom_monInv (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) (f : MvPolynomial σ ℂ) :
    monHom e c (monInv e c f) = f :=
  AlgHom.congr_fun (monHom_comp_monInv e c hc) f

/-- `monInv e c (monHom e c f) = f` for every polynomial `f`, when every `c m` is nonzero. -/
theorem monInv_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) (f : MvPolynomial σ ℂ) :
    monInv e c (monHom e c f) = f :=
  AlgHom.congr_fun (monInv_comp_monHom e c hc) f

theorem monHom_surjective (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) :
    Function.Surjective (monHom e c) :=
  fun f => ⟨monInv e c f, monHom_monInv e c hc f⟩

end MonHom

/-! ## A surjective endomorphism of a Noetherian ring that maps an ideal into itself -/

/- Proof (source). Used without proof in `stanley/hidden_structure_2/positivity_notes.md` §58 (the
substitutions of Lemma 58.2 form a group); the docstring of `GenMonSymm.lean` names it as the input
of `monSymm`. In TeX:

Let $I \subseteq \varphi^{-1}(I)$. Then $\varphi^{-k}(I) \subseteq \varphi^{-k-1}(I)$ for every
$k$, so the ascending chain $(\varphi^{-k}(I))_k$ is stationary from some $n$ on:
$\varphi^{-n}(I) = \varphi^{-n}(\varphi^{-1}(I))$. Since $\varphi^n$ is surjective,
$\varphi^n(\varphi^{-n}(J)) = J$ for every ideal $J$, so $I = \varphi^{-1}(I)$, and then
$\varphi(I) = \varphi(\varphi^{-1}(I)) = I$. No injectivity of $\varphi$ is used. -/
/-- **A surjective endomorphism of a Noetherian ring that maps an ideal into itself maps it onto
itself.** Let `R` be a Noetherian commutative ring, `φ` a surjective ring endomorphism of `R`, and
`I` an ideal with `φ(I) ⊆ I`. Then `φ(I) = I`. -/
theorem map_eq_of_map_le_of_surjective {R : Type*} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) (hφ : Function.Surjective φ) (I : Ideal R) (h : I.map φ ≤ I) :
    I.map φ = I := by
  have hle : I ≤ I.comap φ := Ideal.map_le_iff_le_comap.1 h
  have hpow : ∀ k : ℕ, Function.Surjective (⇑(φ ^ k) : R → R) := by
    intro k
    rw [RingHom.coe_pow]
    exact hφ.iterate k
  -- `comap φ^(k+1) I = comap φ (comap φ^k I)`
  have hsucc : ∀ k, I.comap (φ ^ (k + 1)) = (I.comap (φ ^ k)).comap φ := by
    intro k
    rw [pow_succ, RingHom.mul_def, Ideal.comap_comap]
  -- `comap φ^(k+1) I = comap φ^k (comap φ I)`
  have hsucc' : ∀ k, I.comap (φ ^ (k + 1)) = (I.comap φ).comap (φ ^ k) := by
    intro k
    rw [pow_succ', RingHom.mul_def, Ideal.comap_comap]
  have hmono : Monotone fun k => I.comap (φ ^ k) := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_zero]
      exact hle
    | succ k ih =>
      rw [hsucc (k + 1), hsucc k]
      exact Ideal.comap_mono ih
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨fun k => I.comap (φ ^ k), hmono⟩
  have h1 : I.comap (φ ^ n) = (I.comap φ).comap (φ ^ n) := by
    rw [← hsucc' n]
    exact hn (n + 1) (Nat.le_succ n)
  have h2 : I = I.comap φ := by
    have h3 := congrArg (Ideal.map (φ ^ n)) h1
    rwa [Ideal.map_comap_of_surjective _ (hpow n), Ideal.map_comap_of_surjective _ (hpow n)] at h3
  conv_rhs => rw [← Ideal.map_comap_of_surjective φ hφ I, ← h2]

/-! ## The subgroups -/

section Groups

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
/-- `I.map φ ≤ I` exactly when `φ f ∈ I` for every `f ∈ I`. -/
theorem map_le_iff {φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ} {I : Ideal (MvPolynomial σ ℂ)} :
    I.map φ ≤ I ↔ ∀ f ∈ I, φ f ∈ I :=
  Ideal.map_le_iff_le_comap

omit [DecidableEq σ] in
/-- **The image of `I` under `monHom e c` is `I`** when `monHom e c` maps `I` into `I` and every
`c m` is nonzero. -/
theorem map_monHom_eq (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) : I.map (monHom e c) = I :=
  map_eq_of_map_le_of_surjective (monHom e c : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ)
    (monHom_surjective e c hc) I hI

omit [DecidableEq σ] in
/-- **The inverse substitution maps `I` into `I`** when `monHom e c` does and every `c m` is
nonzero. -/
theorem map_monInv_le (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) : I.map (monInv e c) ≤ I := by
  rw [map_le_iff]
  intro f hf
  rw [← map_monHom_eq e c hc I hI] at hf
  obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (monHom_surjective e c hc)).1 hf
  rwa [monInv_monHom e c hc]

/-- **The monomial symmetries of an ideal, as a subgroup** of the permutations of the coordinates
(the form of Lemma 58.2 of the notes): its carrier is `monSymmSet I`, the permutations `e` for which
some nonzero scalars `c` make `monHom e c` map `I` into itself. -/
def monSymm (I : Ideal (MvPolynomial σ ℂ)) : Subgroup (Equiv.Perm σ) where
  carrier := monSymmSet I
  one_mem' := ⟨fun _ => 1, fun _ => one_ne_zero, by
    rw [monHom_one, map_le_iff]
    intro f hf
    exact hf⟩
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨fun m => c₂ m * c₁ (e₂ m), fun m => mul_ne_zero (hc₂ m) (hc₁ _), ?_⟩
    rw [← monHom_comp, map_le_iff]
    intro f hf
    exact map_le_iff.1 h₁ _ (map_le_iff.1 h₂ f hf)
  inv_mem' := by
    rintro e ⟨c, hc, hI⟩
    exact ⟨fun m => (c (e⁻¹ m))⁻¹, fun m => inv_ne_zero (hc _), map_monInv_le e c hc I hI⟩

omit [DecidableEq σ] in
/-- `e ∈ monSymm I` exactly when `e ∈ monSymmSet I`. -/
@[simp]
theorem mem_monSymm {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ} :
    e ∈ monSymm I ↔ e ∈ monSymmSet I :=
  Iff.rfl

omit [DecidableEq σ] in
theorem coe_monSymm (I : Ideal (MvPolynomial σ ℂ)) : (monSymm I : Set (Equiv.Perm σ)) = monSymmSet I :=
  rfl

/-- `linSubst g` sends the coordinate `X m` to `Σ_{m'} g m m' · X m'`. -/
@[simp]
theorem linSubst_X (g : GL σ ℂ) (m : σ) :
    linSubst g (X m) = ∑ m', C ((g : Matrix σ σ ℂ) m m') * X m' := by
  simp [linSubst]

/-- **The composition law of the linear substitutions**: `linSubst g ∘ linSubst h = linSubst (h g)`,
since `X m ↦ Σ_{m'} h m m' Σ_{m''} g m' m'' X m''`. -/
theorem linSubst_comp (g h : GL σ ℂ) :
    (linSubst g).comp (linSubst h) = linSubst (h * g) := by
  apply MvPolynomial.algHom_ext
  intro m
  simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_mul, algHom_C, algebraMap_eq,
    Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m'' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m' _ => ?_
  ring

/-- The substitution `linSubst 1` of the identity matrix, `X m ↦ X m`, is the identity map of
`ℂ[σ]`. -/
theorem linSubst_one : linSubst (1 : GL σ ℂ) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro m
  simp [Matrix.one_apply]

theorem linSubst_linSubst_inv (g : GL σ ℂ) (f : MvPolynomial σ ℂ) :
    linSubst g (linSubst g⁻¹ f) = f := by
  have h := linSubst_comp g g⁻¹
  rw [inv_mul_cancel, linSubst_one] at h
  exact AlgHom.congr_fun h f

theorem linSubst_inv_linSubst (g : GL σ ℂ) (f : MvPolynomial σ ℂ) :
    linSubst g⁻¹ (linSubst g f) = f := by
  have h := linSubst_comp g⁻¹ g
  rw [mul_inv_cancel, linSubst_one] at h
  exact AlgHom.congr_fun h f

/-- **The image of `I` under `linSubst g` is `I`** when `linSubst g` maps `I` into `I`. -/
theorem map_linSubst_eq (g : GL σ ℂ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : I.map (linSubst g) ≤ I) : I.map (linSubst g) = I :=
  map_eq_of_map_le_of_surjective (linSubst g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ)
    (fun f => ⟨linSubst g⁻¹ f, linSubst_linSubst_inv g f⟩) I hI

/-- **The linear symmetries of an ideal, as a subgroup** of `GL σ ℂ`: its carrier is
`linSymmSet I`, the invertible matrices whose substitution maps `I` into itself. For the ideal of
the cone `K_T` this is the geometric symmetry group `A_T` of Definition 58.1 of the notes. -/
def linSymm (I : Ideal (MvPolynomial σ ℂ)) : Subgroup (GL σ ℂ) where
  carrier := linSymmSet I
  one_mem' := by
    show I.map (linSubst 1) ≤ I
    rw [linSubst_one, map_le_iff]
    intro f hf
    exact hf
  mul_mem' := by
    intro g h hg hh
    show I.map (linSubst (g * h)) ≤ I
    rw [← linSubst_comp, map_le_iff]
    intro f hf
    exact map_le_iff.1 hh _ (map_le_iff.1 hg f hf)
  inv_mem' := by
    intro g hg
    show I.map (linSubst g⁻¹) ≤ I
    rw [map_le_iff]
    intro f hf
    rw [← map_linSubst_eq g I hg] at hf
    obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (fun f => ⟨linSubst g⁻¹ f, linSubst_linSubst_inv g f⟩)).1 hf
    rwa [linSubst_inv_linSubst]

@[simp]
theorem mem_linSymm {I : Ideal (MvPolynomial σ ℂ)} {g : GL σ ℂ} :
    g ∈ linSymm I ↔ g ∈ linSymmSet I :=
  Iff.rfl

theorem coe_linSymm (I : Ideal (MvPolynomial σ ℂ)) : (linSymm I : Set (GL σ ℂ)) = linSymmSet I :=
  rfl

/-! ### Monomial matrices -/

/-- **The substitution of a monomial matrix is a signed permutation**: if the matrix of `g` is
`diagonal c` times the permutation matrix of `e` (whose entry `(k, l)` is `1` if `e k = l` and `0`
otherwise), then `linSubst g = monHom e c`. -/
theorem linSubst_eq_monHom (g : GL σ ℂ) (e : Equiv.Perm σ) (c : σ → ℂ)
    (hg : (g : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ) : linSubst g = monHom e c := by
  have hP : ∀ k l, e.permMatrix ℂ k l = if e k = l then 1 else 0 := by
    intro k l
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  apply MvPolynomial.algHom_ext
  intro m
  rw [linSubst_X, monHom_X, hg, Finset.sum_eq_single (e m)]
  · rw [Matrix.diagonal_mul, hP, if_pos rfl, mul_one]
  · intro m' _ hm'
    rw [Matrix.diagonal_mul, hP, if_neg (Ne.symm hm'), mul_zero, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The invertible matrix `diagonal c` times the permutation matrix of `e`, for nonzero `c`. -/
def monMat (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) : GL σ ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal c * e.permMatrix ℂ) (by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun m _ => hc m) ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h])

theorem coe_monMat (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) :
    (monMat e c hc : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ :=
  rfl

/-- **The monomial symmetries are the permutations of the monomial matrices that preserve the
ideal** (the last sentence of Lemma 58.2 of the notes): `e ∈ monSymm I` exactly when some invertible
matrix `diagonal c * P_e`, with `P_e` the permutation matrix of `e`, lies in `linSymm I`. -/
theorem mem_monSymm_iff_linSymm {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ} :
    e ∈ monSymm I ↔
      ∃ g ∈ linSymm I, ∃ c : σ → ℂ, (g : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ := by
  constructor
  · rintro ⟨c, hc, hI⟩
    refine ⟨monMat e c hc, ?_, c, coe_monMat e c hc⟩
    show I.map (linSubst (monMat e c hc)) ≤ I
    rwa [linSubst_eq_monHom _ e c (coe_monMat e c hc)]
  · rintro ⟨g, hg, c, hgc⟩
    have hc : ∀ m, c m ≠ 0 := by
      intro m hm
      have hdet := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
      rw [hgc, Matrix.det_mul, Matrix.det_diagonal,
        Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul] at hdet
      exact not_isUnit_zero hdet
    refine ⟨c, hc, ?_⟩
    rw [← linSubst_eq_monHom g e c hgc]
    exact hg

end Groups

/-! ## Tangent cones -/

/- Proof (source). Not a step of the notes, which use without statement that a linear automorphism
preserving the ideal of a germ preserves the ideal of its tangent cone (§58, proof of Theorem 58.4).
In TeX: let $\varphi$ send every coordinate to a linear form, so that $\varphi$ maps the forms of
degree $k$ to forms of degree $k$. For $g \in J$ with lowest form $g_0$ of degree $k$,
$\varphi(g) = \varphi(g_0) + \varphi(g - g_0)$ with $\varphi(g - g_0)$ of order $> k$, so
$\varphi(g_0)$ is $0$ or the lowest form of $\varphi(g) \in J'$; in both cases it lies in the tangent
cone ideal of $J'$. The Lean proof is `tangentCone_map_mem` (`GenTCMaps.lean`) with
$\Phi = \Phi_1 = \varphi$ and $u = 1$. -/
/-- **A linear substitution maps tangent cone into tangent cone.** Let `φ` send every coordinate to
a linear form and map `J` into `J'`. Then `φ` maps the tangent cone ideal of `J` into that of
`J'`. -/
theorem tangentConeIdeal_map_le {σ τ : Type*} (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hφ : ∀ m, (φ (X m)).IsHomogeneous 1) (J : Ideal (MvPolynomial σ ℂ))
    (J' : Ideal (MvPolynomial τ ℂ)) (h : J.map φ ≤ J') :
    (tangentConeIdeal J).map φ ≤ tangentConeIdeal J' := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  refine tangentCone_map_mem φ φ J' J hφ (fun v => ?_) 1 (by simp) (fun f hf => ?_) g hg
  · rw [sub_self]
    exact zero_mem _
  · rw [one_mul]
    exact h (Ideal.mem_map_of_mem φ hf)

section TangentGroups

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem monHom_X_isHomogeneous (e : Equiv.Perm σ) (c : σ → ℂ) (m : σ) :
    (monHom e c (X m)).IsHomogeneous 1 := by
  rw [monHom_X]
  have h := (isHomogeneous_C σ (c m)).mul (isHomogeneous_X ℂ (e m))
  rwa [zero_add] at h

theorem linSubst_X_isHomogeneous (g : GL σ ℂ) (m : σ) : (linSubst g (X m)).IsHomogeneous 1 := by
  rw [linSubst_X]
  refine IsHomogeneous.sum _ _ _ fun m' _ => ?_
  have h := (isHomogeneous_C σ ((g : Matrix σ σ ℂ) m m')).mul (isHomogeneous_X ℂ m')
  rwa [zero_add] at h

omit [DecidableEq σ] in
/-- **The monomial symmetries of an ideal are monomial symmetries of its tangent cone**, with the
same scalars. -/
theorem monSymm_le_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) :
    monSymm I ≤ monSymm (tangentConeIdeal I) := by
  rintro e ⟨c, hc, hI⟩
  exact ⟨c, hc, tangentConeIdeal_map_le _ (monHom_X_isHomogeneous e c) I I hI⟩

/-- **The linear symmetries of an ideal are linear symmetries of its tangent cone.** -/
theorem linSymm_le_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) :
    linSymm I ≤ linSymm (tangentConeIdeal I) := fun g hg =>
  tangentConeIdeal_map_le _ (linSubst_X_isHomogeneous g) I I hg

end TangentGroups

/-! ## The Hilbert function and the multidegree under a monomial symmetry -/

section Multidegree

variable {σ G : Type*} [Fintype σ]

omit [Fintype σ] in
/-- **Two mutually inverse algebra maps that preserve `I` and exchange two gradings give equal
Hilbert functions.** This is `S6.hilb_eq_of_maps` (`S6Hilbert.lean`) in a general file, with the same
proof. -/
theorem hilb_eq_of_maps (w₁ w₂ : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (Φ Ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous w₂ (Φ (X v)) (w₁ v))
    (hΨ : ∀ v, IsWeightedHomogeneous w₁ (Ψ (X v)) (w₂ v))
    (hΦI : ∀ f ∈ I, Φ f ∈ I) (hΨI : ∀ f ∈ I, Ψ f ∈ I)
    (hΨΦ : ∀ f, Ψ (Φ f) = f) (hΦΨ : ∀ f, Φ (Ψ f) = f) :
    hilb w₁ I = hilb w₂ I := by
  funext γ
  unfold hilb
  refine (LinearEquiv.ofLinearMap (Window.ToolsAux.gradedMap w₁ w₂ I I Φ hΦ hΦI γ)
    (Window.ToolsAux.gradedMap w₂ w₁ I I Ψ hΨ hΨI γ) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΦΨ g)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΨΦ f)

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58, proof of Proposition 58.3:
"An element a of N(S_T) induces an automorphism of the coordinate ring of K_T that maps the functions
of weight χ to the functions of weight a·χ [...] so the character of the coordinate ring, as a
function on X(S_T), is invariant under the action of a" (the argument of `S6Hilbert.lean`).

In TeX: $\Phi = $ `monHom e c` sends $X_v$ to $c_v X_{e(v)}$, of $w$-degree $w(e(v))$, so it maps
the $(w \circ e)$-degree-$\gamma$ part of $\mathbb{C}[\sigma]$ into the $w$-degree-$\gamma$ part. Its
inverse $\Psi = $ `monInv e c` sends $X_v$ to $c_{e^{-1}v}^{-1} X_{e^{-1}(v)}$, of
$(w \circ e)$-degree $w(v)$. Both map $I$ into $I$ (the second by
`map_eq_of_map_le_of_surjective`), so they induce inverse isomorphisms of the graded pieces of
$\mathbb{C}[\sigma]/I$. -/
/-- **The Hilbert function under a monomial symmetry**: if every `c m` is nonzero and `monHom e c`
maps `I` into `I`, then `hilb (w ∘ e) I = hilb w I` for every grading `w`. -/
theorem hilb_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) (w : σ → G →₀ ℤ) :
    hilb (fun m => w (e m)) I = hilb w I := by
  refine hilb_eq_of_maps _ _ _ (monHom e c) (monInv e c) (fun v => ?_) (fun v => ?_)
    (map_le_iff.1 hI) (map_le_iff.1 (map_monInv_le e c hc I hI)) (monInv_monHom e c hc)
    (monHom_monInv e c hc)
  · rw [monHom_X]
    have h := (isWeightedHomogeneous_C w (c v)).mul (isWeightedHomogeneous_X ℂ w (e v))
    rwa [zero_add] at h
  · rw [monInv, monHom_X]
    have h := (isWeightedHomogeneous_C (fun m => w (e m)) (c (e⁻¹ v))⁻¹).mul
      (isWeightedHomogeneous_X ℂ (fun m => w (e m)) (e⁻¹ v))
    rwa [zero_add, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h

/-- **The `K`-polynomial under a monomial symmetry**: if every `c m` is nonzero and `monHom e c`
maps `I` into `I`, then `kPoly (w ∘ e) I = kPoly w I` for every grading `w`. The sum over the
subsets `T` of the coordinates is reindexed by `T ↦ e(T)`. -/
theorem kPoly_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) (w : σ → G →₀ ℤ) :
    kPoly (fun m => w (e m)) I = kPoly w I := by
  funext γ
  unfold kPoly
  rw [hilb_monHom e c hc I hI w, Finset.powerset_univ]
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding]

/-- **The multidegree under a monomial symmetry**: if every `c m` is nonzero and `monHom e c` maps
`I` into `I`, then `mdeg (w ∘ e) I = mdeg w I` for every grading `w` (Proposition 58.3 of the notes
for the monomial elements). No positivity of `w` and no homogeneity of `I` is needed: the
multidegree depends on `w` only through the `K`-polynomial. -/
theorem mdeg_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) (w : σ → G →₀ ℤ) :
    mdeg (fun m => w (e m)) I = mdeg w I := by
  unfold mdeg kMoment
  rw [kPoly_monHom e c hc I hI w]

/-- **The multidegree is invariant under the monomial symmetry group**: for `e ∈ monSymm I`,
`mdeg (w ∘ e) I = mdeg w I`. -/
theorem mdeg_comp_of_mem_monSymm {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ}
    (he : e ∈ monSymm I) (w : σ → G →₀ ℤ) : mdeg (fun m => w (e m)) I = mdeg w I := by
  obtain ⟨c, hc, hI⟩ := he
  exact mdeg_monHom e c hc I hI w

/-! ### The form of `S6.mdeg_twist` -/

omit [Fintype σ] in
/-- The Hilbert function vanishes at a degree that is the weight of no monomial. -/
theorem hilb_eq_zero (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d ≠ γ) : hilb w I γ = 0 := by
  unfold hilb
  have hz : ∀ a : gradedPiece w γ, a = 0 := by
    intro a
    apply Subtype.ext
    have ha : IsWeightedHomogeneous w a.1 γ := (mem_weightedHomogeneousSubmodule ℂ w γ a.1).1 a.2
    ext d
    by_contra hne
    exact h d (ha hne)
  have : Subsingleton (gradedPiece w γ) := ⟨fun a b => by rw [hz a, hz b]⟩
  have : Subsingleton (gradedPiece w γ ⧸ (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype) :=
    Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
  exact Module.finrank_zero_of_subsingleton

omit [Fintype σ] in
/-- Two gradings with the same monomials in the degrees `γ₁`, `γ₂` have the same graded piece. -/
theorem gradedPiece_eq (w₁ w₂ : σ → G →₀ ℤ) (γ₁ γ₂ : G →₀ ℤ)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w₁ d = γ₁ ↔ Finsupp.weight w₂ d = γ₂) :
    gradedPiece w₁ γ₁ = gradedPiece w₂ γ₂ := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_weightedHomogeneousSubmodule]
  exact ⟨fun hf d hd => (h d).1 (hf hd), fun hf d hd => (h d).2 (hf hd)⟩

omit [Fintype σ] in
/-- If every weight `w m` lies in the subgroup `L`, then the weight of every monomial lies in
`L`. -/
theorem weight_mem (w : σ → G →₀ ℤ) (L : AddSubgroup (G →₀ ℤ)) (hw : ∀ m, w m ∈ L)
    (d : σ →₀ ℕ) : Finsupp.weight w d ∈ L := by
  rw [Finsupp.weight_apply]
  exact L.sum_mem fun m _ => L.nsmul_mem (hw m) _

omit [Fintype σ] in
/-- The weight for `w ∘ e` is the image under `κ` of the weight for `w`. -/
theorem weight_twist (w : σ → G →₀ ℤ) (e : σ ≃ σ) (L : AddSubgroup (G →₀ ℤ))
    (hw : ∀ m, w m ∈ L) (κ : (G →₀ ℤ) → (G →₀ ℤ)) (hκ0 : κ 0 = 0)
    (hκw : ∀ γ ∈ L, ∀ m, κ (γ - w m) = κ γ - w (e m)) (d : σ →₀ ℕ) :
    Finsupp.weight (fun m => w (e m)) d = κ (Finsupp.weight w d) := by
  have hadd : ∀ γ ∈ L, ∀ m, κ (γ + w m) = κ γ + w (e m) := by
    intro γ hγ m
    have h := hκw (γ + w m) (L.add_mem hγ (hw m)) m
    rw [add_sub_cancel_right] at h
    rw [h, sub_add_cancel]
  have key : ∀ d : σ →₀ ℕ, ∀ γ ∈ L,
      κ (γ + Finsupp.weight w d) = κ γ + Finsupp.weight (fun m => w (e m)) d := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      intro γ _
      simp
    | add d₁ d₂ h₁ h₂ =>
      intro γ hγ
      rw [map_add, map_add, ← add_assoc, h₂ _ (L.add_mem hγ (weight_mem w L hw d₁)), h₁ γ hγ,
        add_assoc]
    | single m n =>
      intro γ hγ
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : Finsupp.weight w (Finsupp.single m n) ∈ L := weight_mem w L hw _
        rw [Finsupp.single_add, map_add, map_add, ← add_assoc, ← add_assoc, ← ih]
        have h2 : Finsupp.weight w (Finsupp.single m 1) = w m := by
          simp [Finsupp.weight_apply]
        have h3 : Finsupp.weight (fun m => w (e m)) (Finsupp.single m 1) = w (e m) := by
          simp [Finsupp.weight_apply]
        rw [h2, h3]
        exact hadd _ (L.add_mem hγ h1) m
  have h := key d 0 L.zero_mem
  rw [zero_add, hκ0, zero_add] at h
  exact h.symm

/-- **The multidegree under a permutation of the coordinates that preserves the Hilbert
function**, with an induced bijection `κ` of the degrees and its algebra map `F`. This is
`S6.mdeg_twist` (`S6Hilbert.lean`) in a general file, with the same proof and the bijection of the
degrees renamed `κ`. Let `hilb (w ∘ e) I = hilb w I`, let `L` be a subgroup that contains the
weights, and let `κ` be a bijection of the degrees with `κ γ ∈ L ↔ γ ∈ L`, `κ 0 = 0` and
`κ (γ - w m) = κ γ - w (e m)` for `γ ∈ L`. If an injective algebra map `F` of `ℚ[G]` sends `lin γ` to
`lin (κ γ)` for `γ ∈ L`, then `F` fixes `mdeg w I`. -/
theorem mdeg_twist (w : σ → G →₀ ℤ) (e : σ ≃ σ) (I : Ideal (MvPolynomial σ ℂ))
    (hh : hilb (fun m => w (e m)) I = hilb w I)
    (L : AddSubgroup (G →₀ ℤ)) (hw : ∀ m, w m ∈ L)
    (κ : (G →₀ ℤ) → (G →₀ ℤ)) (hκ : Function.Bijective κ) (hκL : ∀ γ, κ γ ∈ L ↔ γ ∈ L)
    (hκ0 : κ 0 = 0) (hκw : ∀ γ ∈ L, ∀ m, κ (γ - w m) = κ γ - w (e m))
    (F : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G ℚ) (hF : Function.Injective F)
    (hFl : ∀ γ ∈ L, F (lin γ) = lin (κ γ)) :
    F (mdeg w I) = mdeg w I := by
  classical
  -- the Hilbert function is `κ`-invariant on `L` and vanishes outside `L`
  have hL0 : ∀ γ ∉ L, hilb w I γ = 0 := fun γ hγ =>
    hilb_eq_zero w I γ fun d hd => hγ (hd ▸ weight_mem w L hw d)
  have hinv : ∀ γ ∈ L, hilb w I (κ γ) = hilb w I γ := by
    intro γ _
    rw [← congrFun hh (κ γ)]
    unfold hilb
    refine StairTC.finrank_quot_comap_congr (gradedPiece_eq _ _ _ _ fun d => ?_) _
    rw [weight_twist w e L hw κ hκ0 hκw d]
    exact hκ.1.eq_iff
  -- `κ (γ - ∑_T w) = κ γ - ∑_T w ∘ e`
  have hsum : ∀ T : Finset σ, ∀ γ ∈ L,
      κ (γ - ∑ m ∈ T, w m) = κ γ - ∑ m ∈ T, w (e m) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro γ _
      simp
    | insert _ _ ha ih =>
      intro γ hγ
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← sub_sub, ih _ (L.sub_mem hγ (hw _)),
        hκw γ hγ, sub_sub]
  -- the `K`-polynomial is `κ`-invariant on `L` and vanishes outside `L`
  have hk0 : ∀ γ ∉ L, kPoly w I γ = 0 := by
    intro γ hγ
    unfold kPoly
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [hL0, Nat.cast_zero, mul_zero]
    intro h
    apply hγ
    have := L.add_mem h (L.sum_mem fun m (_ : m ∈ T) => hw m)
    rwa [sub_add_cancel] at this
  have hkinv : ∀ γ ∈ L, kPoly w I (κ γ) = kPoly w I γ := by
    intro γ hγ
    unfold kPoly
    rw [Finset.powerset_univ]
    refine (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T => ?_).symm
    have hTL : γ - ∑ m ∈ T, w m ∈ L := L.sub_mem hγ (L.sum_mem fun m _ => hw m)
    rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding,
      ← hsum T γ hγ, hinv _ hTL]
  -- the moments
  have hmom : ∀ k, F (kMoment w I k) = kMoment w I k := by
    intro k
    unfold kMoment
    have h1 := AddMonoidHom.map_finsum_of_injective (F : MvPolynomial G ℚ →+ MvPolynomial G ℚ) hF
      (fun γ => (kPoly w I γ : ℚ) • lin γ ^ k)
    refine h1.trans ?_
    refine finsum_eq_of_bijective κ hκ fun γ => ?_
    by_cases hγ : γ ∈ L
    · show F ((kPoly w I γ : ℚ) • lin γ ^ k) = _
      rw [map_smul, map_pow, hFl γ hγ, hkinv γ hγ]
    · show F ((kPoly w I γ : ℚ) • lin γ ^ k) = _
      rw [hk0 γ hγ, hk0 (κ γ) (fun h => hγ ((hκL γ).1 h))]
      simp
  unfold mdeg
  split_ifs with h
  · rw [map_smul, hmom]
  · exact map_zero F

/-- **`mdeg_twist` for a monomial symmetry**: the hypothesis `hilb (w ∘ e) I = hilb w I` of
`mdeg_twist` holds when every `c m` is nonzero and `monHom e c` maps `I` into `I`
(`hilb_monHom`). -/
theorem mdeg_twist_of_map_le (w : σ → G →₀ ℤ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I)
    (L : AddSubgroup (G →₀ ℤ)) (hw : ∀ m, w m ∈ L)
    (κ : (G →₀ ℤ) → (G →₀ ℤ)) (hκ : Function.Bijective κ) (hκL : ∀ γ, κ γ ∈ L ↔ γ ∈ L)
    (hκ0 : κ 0 = 0) (hκw : ∀ γ ∈ L, ∀ m, κ (γ - w m) = κ γ - w (e m))
    (F : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G ℚ) (hF : Function.Injective F)
    (hFl : ∀ γ ∈ L, F (lin γ) = lin (κ γ)) :
    F (mdeg w I) = mdeg w I :=
  mdeg_twist w e I (hilb_monHom e c hc I hI w) L hw κ hκ hκL hκ0 hκw F hF hFl

end Multidegree

end

end MonSymm

end UnionCorr
