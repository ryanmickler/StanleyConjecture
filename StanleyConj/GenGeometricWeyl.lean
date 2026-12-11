import StanleyConj.GenMonSymmClass
import StanleyConj.GenMonSymmNormalizer
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The geometric Weyl group and specialization of characters

The geometric symmetry group of a cone in coordinates is `MonSymm.linSymm I`, for its ideal `I`.
The geometric Weyl group for a chosen torus `T` in that group is the quotient of the normalizer of
`T` by its centralizer. This file treats the group-theoretic quotient without assuming that a
torus exists or is maximal. The diagonal comparison uses a subgroup whose matrices separate
the coordinate lines.

Source: Mickler, `positivity_notes.md`, version of 10 December 2026, Definition 58.1,
Lemma 58.2 and Proposition 58.3.
-/

open MvPolynomial Geo

namespace UnionCorr
namespace MonSymm

noncomputable section

section NormalizerQuotient

variable {A : Type*} [Group A] (T : Subgroup A)

/-- The normalizer modulo the centralizer of `T` in `A`. -/
abbrev geometricWeylGroup :=
  Subgroup.normalizer (T : Set A) ⧸
    (Subgroup.centralizer (T : Set A)).subgroupOf (Subgroup.normalizer (T : Set A))

/-- Conjugation of `T` by the normalizer, descended to the geometric Weyl group. -/
def weylConj : geometricWeylGroup T →* MulAut T :=
  QuotientGroup.lift _ T.normalizerMonoidHom T.normalizerMonoidHom_ker.ge

/-- On a normalizer representative, the Weyl automorphism of `T` is conjugation by that
representative. -/
@[simp]
theorem weylConj_mk (g : Subgroup.normalizer (T : Set A)) :
    weylConj T (QuotientGroup.mk g) = T.normalizerMonoidHom g := rfl

/-- The normalizer quotient acts faithfully on `T`, since the kernel of conjugation is
the centralizer. -/
theorem weylConj_injective : Function.Injective (weylConj T) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change weylConj T (QuotientGroup.mk g) = 1 at hx
  rw [weylConj_mk] at hx
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← T.normalizerMonoidHom_ker]
  exact hx

/-- A Weyl element acts on a character by precomposition with inverse conjugation. This
action on homomorphisms restricts to any conjugation-stable character lattice. -/
instance {B : Type*} [Monoid B] : MulAction (geometricWeylGroup T) (T →* B) where
  smul w χ := χ.comp (weylConj T w⁻¹).toMonoidHom
  one_smul χ := by
    ext t
    change χ (weylConj T (1 : geometricWeylGroup T)⁻¹ t) = χ t
    simp
  mul_smul u v χ := by
    ext t
    change χ (weylConj T (u * v)⁻¹ t) =
      χ (weylConj T v⁻¹ (weylConj T u⁻¹ t))
    simp [mul_inv_rev]

/-- The value at `t` of the transformed character is the original character evaluated at the
image of `t` under the inverse Weyl automorphism. -/
theorem weyl_smul_character_apply {B : Type*} [Monoid B]
    (w : geometricWeylGroup T) (χ : T →* B) (t : T) :
    (w • χ) t = χ (weylConj T w⁻¹ t) := rfl

end NormalizerQuotient

section DiagonalComparison

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {I : Ideal (MvPolynomial σ ℂ)}

/-- A diagonal subgroup separates the coordinates if any two distinct coordinates have
different diagonal entries on some element of the subgroup. -/
def SeparatesCoordinates (T : Subgroup (linSymm I)) : Prop :=
  ∀ i j : σ, i ≠ j → ∃ t ∈ T,
    ((t : GL σ ℂ) : Matrix σ σ ℂ) i i ≠ ((t : GL σ ℂ) : Matrix σ σ ℂ) j j

/-- A normalizer element of a separating diagonal subgroup of the geometric symmetry group
is a monomial matrix. Its row permutation is the permutation of the variables under substitution,
the inverse of its permutation of the coordinate lines. -/
theorem normalizer_isMonomial (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) (g : Subgroup.normalizer (T : Set (linSymm I))) :
    ∃ (e : Equiv.Perm σ) (c : σ → ℂ), (∀ i, c i ≠ 0) ∧
      (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ := by
  let D : Set (Matrix σ σ ℂ) := (fun t : linSymm I => ((t : GL σ ℂ) : Matrix σ σ ℂ)) '' T
  have hD : ∀ d ∈ D, d.IsDiag := by
    rintro _ ⟨t, ht, rfl⟩
    exact hd t ht
  have hsep : ∀ i j, i ≠ j → ∃ d ∈ D, d i i ≠ d j j := by
    intro i j hij
    obtain ⟨t, ht, h⟩ := hs i j hij
    exact ⟨_, ⟨t, ht, rfl⟩, h⟩
  let a : linSymm I := g
  refine isDiagMulPerm_of_normalizes D hD hsep _ ((Matrix.isUnit_iff_isUnit_det _).1
    (a : GL σ ℂ).isUnit) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨((a * t * a⁻¹ : linSymm I) : GL σ ℂ), hd _ ((g.2 t).mp ht), ?_⟩
  exact congrArg (fun x : linSymm I => ((x : GL σ ℂ) : Matrix σ σ ℂ))
    (by group : a * t = (a * t * a⁻¹) * a)

/-- In the geometric symmetry group, the centralizer of a separating diagonal subgroup
consists of the diagonal matrices. -/
theorem mem_centralizer_iff_isDiag (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) (g : linSymm I) :
    g ∈ Subgroup.centralizer (T : Set (linSymm I)) ↔
      ((g : GL σ ℂ) : Matrix σ σ ℂ).IsDiag := by
  constructor
  · intro hg
    let D : Set (Matrix σ σ ℂ) := (fun t : linSymm I => ((t : GL σ ℂ) : Matrix σ σ ℂ)) '' T
    apply isDiag_of_commutes D
    · rintro _ ⟨t, ht, rfl⟩
      exact hd t ht
    · intro i j hij
      obtain ⟨t, ht, h⟩ := hs i j hij
      exact ⟨_, ⟨t, ht, rfl⟩, h⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact congrArg (fun x : linSymm I => ((x : GL σ ℂ) : Matrix σ σ ℂ)) (hg t ht).symm
  · intro hg t ht
    have h := hd t ht
    apply Subtype.ext
    apply Units.ext
    change ((t : GL σ ℂ) : Matrix σ σ ℂ) * ((g : GL σ ℂ) : Matrix σ σ ℂ) =
      ((g : GL σ ℂ) : Matrix σ σ ℂ) * ((t : GL σ ℂ) : Matrix σ σ ℂ)
    rw [← h.diagonal_diag, ← hg.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- All diagonal elements of the geometric symmetry group, without taking the identity
component. A separating diagonal torus is contained in this subgroup. -/
def diagonalSymm (I : Ideal (MvPolynomial σ ℂ)) : Subgroup (linSymm I) where
  carrier := {g | ((g : GL σ ℂ) : Matrix σ σ ℂ).IsDiag}
  one_mem' := Matrix.isDiag_one
  mul_mem' := by
    intro g h hg hh
    change ((g : GL σ ℂ) : Matrix σ σ ℂ).IsDiag at hg
    change ((h : GL σ ℂ) : Matrix σ σ ℂ).IsDiag at hh
    change (((g : GL σ ℂ) : Matrix σ σ ℂ) * ((h : GL σ ℂ) : Matrix σ σ ℂ)).IsDiag
    rw [← hg.diagonal_diag, ← hh.diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  inv_mem' := by
    intro g hg
    change ((g : GL σ ℂ) : Matrix σ σ ℂ).IsDiag at hg
    change (((g : GL σ ℂ)⁻¹ : GL σ ℂ) : Matrix σ σ ℂ).IsDiag
    rw [Matrix.GeneralLinearGroup.coe_inv, ← hg.diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _

private theorem diagonal_perm_unique {e f : Equiv.Perm σ} {c d : σ → ℂ}
    (hc : ∀ i, c i ≠ 0)
    (h : Matrix.diagonal c * e.permMatrix ℂ = Matrix.diagonal d * f.permMatrix ℂ) : e = f := by
  ext i
  by_contra hef
  have hh := congrFun (congrFun h i) (e i)
  simp [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Ne.symm hef] at hh
  exact hc i hh

private theorem permMatrix_mul_diagonal (e : Equiv.Perm σ) (d : σ → ℂ) :
    e.permMatrix ℂ * Matrix.diagonal d = Matrix.diagonal (d ∘ e) * e.permMatrix ℂ := by
  ext i j
  by_cases h : e i = j
  · subst j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]

private theorem matrix_product_monomial (e f : Equiv.Perm σ) (c d : σ → ℂ) :
    (Matrix.diagonal c * e.permMatrix ℂ) * (Matrix.diagonal d * f.permMatrix ℂ) =
      Matrix.diagonal (fun i => c i * d (e i)) * (f * e).permMatrix ℂ := by
  rw [← mul_assoc (Matrix.diagonal c * e.permMatrix ℂ), mul_assoc (Matrix.diagonal c),
    permMatrix_mul_diagonal, ← mul_assoc (Matrix.diagonal c),
    Matrix.diagonal_mul_diagonal, mul_assoc, Matrix.permMatrix_mul]
  rfl

/-- Conjugation by a monomial matrix permutes the entries of a diagonal matrix. -/
theorem monomial_conj_diagonal (g : GL σ ℂ) {e : Equiv.Perm σ} {c : σ → ℂ}
    (h : (g : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ) (d : σ → ℂ) :
    (g : Matrix σ σ ℂ) * Matrix.diagonal d * ((g⁻¹ : GL σ ℂ) : Matrix σ σ ℂ) =
      Matrix.diagonal (d ∘ e) := by
  have hcomm : (g : Matrix σ σ ℂ) * Matrix.diagonal d =
      Matrix.diagonal (d ∘ e) * (g : Matrix σ σ ℂ) := by
    rw [h, mul_assoc, permMatrix_mul_diagonal, ← mul_assoc, Matrix.diagonal_mul_diagonal,
      ← mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j
    simp [mul_comm]
  rw [hcomm, mul_assoc]
  change Matrix.diagonal (d ∘ e) * ((↑(g * g⁻¹)) : Matrix σ σ ℂ) = _
  rw [mul_inv_cancel]
  simp

/-- The permutation of coordinate lines induced by a normalizer element. Its inverse is the
permutation of variables in the pullback substitution. -/
def normalizerPermutation (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) :
    Subgroup.normalizer (T : Set (linSymm I)) →* Equiv.Perm σ := by
  let p := fun g => (normalizer_isMonomial T hd hs g).choose
  have hp (g) := (normalizer_isMonomial T hd hs g).choose_spec.choose_spec
  refine { toFun := fun g => (p g)⁻¹, map_one' := ?_, map_mul' := ?_ }
  · have h := (hp 1).2.symm
    change _ = (1 : Matrix σ σ ℂ) at h
    have hh : p 1 = 1 := diagonal_perm_unique (hp 1).1 (d := fun _ => 1)
      (by simpa only [Matrix.permMatrix_one, mul_one, Matrix.diagonal_one] using h)
    simp [hh]
  · intro g h
    have hh : p (g * h) = p h * p g := by
      apply diagonal_perm_unique (hp (g * h)).1
      rw [← (hp (g * h)).2]
      change (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) *
        (((h : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) = _
      rw [(hp g).2, (hp h).2, matrix_product_monomial]
    simp [hh, mul_inv_rev]

/-- For a separating diagonal subgroup, a normalizer matrix of the form
`Matrix.diagonal c * e.permMatrix ℂ` acts on coordinate lines by `e⁻¹` in the matrix convention
used here. -/
theorem normalizerPermutation_eq (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) (g : Subgroup.normalizer (T : Set (linSymm I)))
    {e : Equiv.Perm σ} {c : σ → ℂ}
    (h : (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) =
      Matrix.diagonal c * e.permMatrix ℂ) :
    normalizerPermutation T hd hs g = e⁻¹ := by
  change (normalizer_isMonomial T hd hs g).choose⁻¹ = e⁻¹
  congr 1
  exact diagonal_perm_unique (normalizer_isMonomial T hd hs g).choose_spec.choose_spec.1
    ((normalizer_isMonomial T hd hs g).choose_spec.choose_spec.2.symm.trans h)

/-- A normalizer element of a separating diagonal subgroup fixes every coordinate line
exactly when it centralizes that subgroup. -/
theorem normalizerPermutation_ker (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) :
    (normalizerPermutation T hd hs).ker =
      (Subgroup.centralizer (T : Set (linSymm I))).subgroupOf
        (Subgroup.normalizer (T : Set (linSymm I))) := by
  ext g
  rw [MonoidHom.mem_ker]
  change normalizerPermutation T hd hs g = 1 ↔ (g : linSymm I) ∈ Subgroup.centralizer _
  rw [mem_centralizer_iff_isDiag T hd hs]
  obtain ⟨e, c, _, h⟩ := normalizer_isMonomial T hd hs g
  constructor
  · rw [normalizerPermutation_eq T hd hs g h]
    intro he
    have he' : e = 1 := inv_eq_one.mp he
    rw [h, he', Matrix.permMatrix_one, mul_one]
    exact Matrix.isDiag_diagonal _
  · intro hg
    rw [normalizerPermutation_eq T hd hs g (e := 1)
      (c := ((↑(↑g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ).diag)
      (by simpa using hg.diagonal_diag.symm)]
    simp

private theorem monomial_mem_normalizer_diagonalSymm (g : linSymm I) (e : Equiv.Perm σ)
    (c : σ → ℂ) (h : ((g : GL σ ℂ) : Matrix σ σ ℂ) = Matrix.diagonal c * e.permMatrix ℂ) :
    g ∈ Subgroup.normalizer (diagonalSymm I : Set (linSymm I)) := by
  have aux (k : linSymm I) (p : Equiv.Perm σ) (a : σ → ℂ)
      (hk : ((k : GL σ ℂ) : Matrix σ σ ℂ) = Matrix.diagonal a * p.permMatrix ℂ)
      {d : linSymm I} (hd : d ∈ diagonalSymm I) : k * d * k⁻¹ ∈ diagonalSymm I := by
    change ((d : GL σ ℂ) : Matrix σ σ ℂ).IsDiag at hd
    change ((k : GL σ ℂ) : Matrix σ σ ℂ) * ((d : GL σ ℂ) : Matrix σ σ ℂ) *
      ((((k : linSymm I) : GL σ ℂ)⁻¹ : GL σ ℂ) : Matrix σ σ ℂ) |>.IsDiag
    rw [← hd.diagonal_diag, monomial_conj_diagonal _ hk]
    exact Matrix.isDiag_diagonal _
  have hc : ∀ i, c i ≠ 0 := by
    intro i hi
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (g : GL σ ℂ).isUnit
    rw [h, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi,
      zero_mul] at hd
    exact not_isUnit_zero hd
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · exact aux g e c h
  · intro ht
    have hgi : (((g⁻¹ : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) =
        Matrix.diagonal (fun i => (c (e⁻¹ i))⁻¹) * (e⁻¹).permMatrix ℂ := by
      have hg' : (g : GL σ ℂ) = monMat e c hc := Units.ext h
      have hh : (monMat e c hc : GL σ ℂ) *
          monMat e⁻¹ (fun i => (c (e⁻¹ i))⁻¹) (fun i => inv_ne_zero (hc _)) = 1 := by
        apply Units.ext
        change _ * _ = (1 : Matrix σ σ ℂ)
        rw [coe_monMat, coe_monMat, matrix_product_monomial, inv_mul_cancel]
        simp [hc]
      rw [show ((g⁻¹ : linSymm I) : GL σ ℂ) = (g : GL σ ℂ)⁻¹ by rfl, hg',
        ← eq_inv_of_mul_eq_one_right hh, coe_monMat]
    simpa [mul_assoc] using aux g⁻¹ e⁻¹ _ hgi ht

/-- When every monomial permutation has a representative normalizing `T`, the geometric
Weyl group of the separating diagonal subgroup `T` is the monomial permutation group. -/
def weylEquivOfPermutations (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T)
    (hLift : ∀ e ∈ monSymm I, ∃ g : Subgroup.normalizer (T : Set (linSymm I)),
      normalizerPermutation T hd hs g = e) :
    geometricWeylGroup T ≃* monSymm I := by
  let π := normalizerPermutation T hd hs
  have hπ (g) : π g ∈ monSymm I := by
    obtain ⟨e, c, _, he⟩ := normalizer_isMonomial T hd hs g
    rw [normalizerPermutation_eq T hd hs g he]
    exact (monSymm I).inv_mem (mem_monSymm_iff_linSymm.mpr ⟨g, g.val.property, c, he⟩)
  let f : Subgroup.normalizer (T : Set (linSymm I)) →* monSymm I :=
    π.codRestrict (monSymm I) hπ
  have hker : f.ker =
      (Subgroup.centralizer (T : Set (linSymm I))).subgroupOf
        (Subgroup.normalizer (T : Set (linSymm I))) :=
    (Subgroup.ext fun _ => Subtype.ext_iff).trans (normalizerPermutation_ker T hd hs)
  have hsurj : Function.Surjective f := by
    intro e
    obtain ⟨g, hg⟩ := hLift e.val e.property
    exact ⟨g, Subtype.ext hg⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

/-- When every monomial symmetry permutation lifts to the normalizer, the quotient
equivalence sends a representative to its permutation of coordinate lines. -/
@[simp]
theorem weylEquivOfPermutations_mk (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) (hLift)
    (g : Subgroup.normalizer (T : Set (linSymm I))) :
    (weylEquivOfPermutations T hd hs hLift (QuotientGroup.mk g)).val =
      normalizerPermutation T hd hs g := by
  simp [weylEquivOfPermutations, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse]
  rfl

/-- The normalizer quotient of the full diagonal subgroup, when it separates coordinates,
is the group of permutations realizable by monomial substitutions preserving `I`.
This theorem does not identify the diagonal subgroup with a maximal algebraic torus. -/
def diagonalWeylEquiv (hs : SeparatesCoordinates (diagonalSymm I)) :
    geometricWeylGroup (diagonalSymm I) ≃* monSymm I :=
  weylEquivOfPermutations _ (fun _ h => h) hs (by
    intro e he
    obtain ⟨g, hg, c, hm⟩ := mem_monSymm_iff_linSymm.mp ((monSymm I).inv_mem he)
    let a : linSymm I := ⟨g, hg⟩
    let b : Subgroup.normalizer (diagonalSymm I : Set (linSymm I)) :=
      ⟨a, monomial_mem_normalizer_diagonalSymm a e⁻¹ c hm⟩
    exact ⟨b, (normalizerPermutation_eq _ _ hs b hm).trans (inv_inv e)⟩)

/-- For the full separating diagonal subgroup, the quotient equivalence sends a normalizer
representative to its permutation of coordinate lines. -/
@[simp]
theorem diagonalWeylEquiv_mk (hs : SeparatesCoordinates (diagonalSymm I))
    (g : Subgroup.normalizer (diagonalSymm I : Set (linSymm I))) :
    (diagonalWeylEquiv hs (QuotientGroup.mk g)).val =
      normalizerPermutation (diagonalSymm I) (fun _ h => h) hs g :=
  weylEquivOfPermutations_mk _ _ _ _ _

/-- The character given by the entry on a coordinate line. -/
def coordinateCharacter (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag) (m : σ) : T →* ℂ where
  toFun t := ((↑(↑t : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) m m
  map_one' := by change (1 : Matrix σ σ ℂ) m m = 1; simp
  map_mul' t u := by
    change (((↑(↑t : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) *
      ((↑(↑u : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ)) m m = _
    exact isDiag_mul_apply (hd t t.property) _ _ _

/-- The quotient's action by inverse conjugation sends each coordinate character to the
character of the image coordinate line. -/
theorem weyl_smul_coordinateCharacter (T : Subgroup (linSymm I))
    (hd : ∀ t ∈ T, ((t : GL σ ℂ) : Matrix σ σ ℂ).IsDiag)
    (hs : SeparatesCoordinates T) (g : Subgroup.normalizer (T : Set (linSymm I))) (m : σ) :
    (QuotientGroup.mk g : geometricWeylGroup T) • coordinateCharacter T hd m =
      coordinateCharacter T hd (normalizerPermutation T hd hs g m) := by
  obtain ⟨e, c, hc, he⟩ := normalizer_isMonomial T hd hs g
  rw [normalizerPermutation_eq T hd hs g he]
  ext t
  let a : linSymm I := g
  let d : linSymm I := t
  let d' : linSymm I := a⁻¹ * d * a
  have hd' : d' ∈ T := (g⁻¹).2 d |>.mp t.property
  have hEq := congrArg (fun x : linSymm I => ((x : GL σ ℂ) : Matrix σ σ ℂ))
    (show a * d' = d * a by dsimp [d']; group)
  change ((a : GL σ ℂ) : Matrix σ σ ℂ) * ((d' : GL σ ℂ) : Matrix σ σ ℂ) =
    ((d : GL σ ℂ) : Matrix σ σ ℂ) * ((a : GL σ ℂ) : Matrix σ σ ℂ) at hEq
  let k := e⁻¹ m
  have hk : e k = m := e.apply_symm_apply m
  have hEntry : ((a : GL σ ℂ) : Matrix σ σ ℂ) k m = c k := by
    change (((g : linSymm I) : GL σ ℂ) : Matrix σ σ ℂ) k m = _
    rw [he, Matrix.diagonal_mul]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk]
  have h := congrFun (congrFun hEq k) m
  rw [mul_isDiag_apply (hd d' hd'), isDiag_mul_apply (hd d t.property), hEntry,
    mul_comm (((d : GL σ ℂ) : Matrix σ σ ℂ) k k)] at h
  have hh := mul_left_cancel₀ (hc k) h
  rw [weyl_smul_character_apply, ← QuotientGroup.mk_inv, weylConj_mk]
  exact hh

/-- The diagonal quotient acts on the coordinate characters through `diagonalWeylEquiv`. -/
theorem diagonalWeyl_smul_coordinateCharacter (hs : SeparatesCoordinates (diagonalSymm I))
    (w : geometricWeylGroup (diagonalSymm I)) (m : σ) :
    w • coordinateCharacter (diagonalSymm I) (fun _ h => h) m =
      coordinateCharacter (diagonalSymm I) (fun _ h => h) ((diagonalWeylEquiv hs w).val m) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  rw [diagonalWeylEquiv_mk]
  exact weyl_smul_coordinateCharacter _ _ hs g m

end DiagonalComparison

section Grading

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- An integral linear functional on the character lattice acts diagonally by powers of `2`. -/
def gradingScale (weights : σ → G →₀ ℤ) (ℓ : (G →₀ ℤ) →+ ℤ) (m : σ) : ℂ :=
  (2 : ℂ) ^ ℓ (weights m)

omit [Fintype σ] [DecidableEq σ] in
/-- The diagonal scaling of a coordinate by an integral power of `2` is nonzero. -/
theorem gradingScale_ne_zero (weights : σ → G →₀ ℤ) (ℓ : (G →₀ ℤ) →+ ℤ) (m : σ) :
    gradingScale weights ℓ m ≠ 0 := zpow_ne_zero _ (by norm_num)

omit [Fintype σ] [DecidableEq σ] in
private theorem monHom_gradingScale_homogeneous (weights : σ → G →₀ ℤ)
    (ℓ : (G →₀ ℤ) →+ ℤ) {p : MvPolynomial σ ℂ} {γ : G →₀ ℤ}
    (hp : p.IsWeightedHomogeneous weights γ) :
    monHom 1 (gradingScale weights ℓ) p = C ((2 : ℂ) ^ ℓ γ) * p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp [ihp, ihq, mul_add]
  | monomial d r hd =>
    have hsum : ℓ γ = ∑ i ∈ d.support, ℓ (weights i) * (d i : ℤ) := by
      rw [← hd]
      change ℓ (d.sum fun i k => k • weights i) = _
      simp [Finsupp.sum, map_sum, map_nsmul, mul_comm]
    have hprod : ∏ i ∈ d.support, (gradingScale weights ℓ i) ^ d i = (2 : ℂ) ^ ℓ γ := by
      rw [hsum]
      induction d.support using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        congr 1
        rw [gradingScale, zpow_mul, zpow_natCast]
    change aeval (fun i => C (gradingScale weights ℓ i) * X i) (monomial d r) = _
    rw [aeval_monomial, algebraMap_eq, monomial_eq]
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
    simp_rw [← map_pow C]
    rw [← map_prod C, hprod]
    ring

/-- A weight grading of an ideal gives diagonal elements of its geometric symmetry group. -/
def gradingDiagonal (I : Ideal (MvPolynomial σ ℂ)) (weights : σ → G →₀ ℤ)
    (hI : IsHomogeneousIdeal weights I) (ℓ : (G →₀ ℤ) →+ ℤ) : diagonalSymm I := by
  let a := monMat 1 (gradingScale weights ℓ) (gradingScale_ne_zero weights ℓ)
  have ha : (a : Matrix σ σ ℂ) = Matrix.diagonal (gradingScale weights ℓ) := by
    simp [a, coe_monMat]
  have ham : a ∈ linSymm I := by
    change I.map (linSubst a) ≤ I
    rw [linSubst_eq_monHom _ _ _ (coe_monMat ..), map_le_iff]
    intro f hf
    have hs := sum_weightedHomogeneousComponent weights f
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)] at hs
    rw [← hs, map_sum]
    apply I.sum_mem
    intro γ _
    rw [monHom_gradingScale_homogeneous _ _ (weightedHomogeneousComponent_isWeightedHomogeneous
      (w := weights) (n := γ) (φ := f))]
    exact I.mul_mem_left _ (hI f hf γ)
  exact ⟨⟨a, ham⟩, by change (a : Matrix σ σ ℂ).IsDiag; rw [ha]; exact Matrix.isDiag_diagonal _⟩

/-- If an ideal is homogeneous for a grading with distinct coordinate weights, its diagonal
symmetries separate the coordinate lines. An integral functional distinguishing two weights
gives the required scaling. -/
theorem separatesCoordinates_of_grading (I : Ideal (MvPolynomial σ ℂ))
    (weights : σ → G →₀ ℤ) (hI : IsHomogeneousIdeal weights I) (hw : Function.Injective weights) :
    SeparatesCoordinates (diagonalSymm I) := by
  intro i j hij
  have hw' : weights i ≠ weights j := fun h => hij (hw h)
  obtain ⟨b, hb⟩ : ∃ b, weights i b ≠ weights j b := by
    by_contra! h
    exact hw' (Finsupp.ext h)
  let ℓ : (G →₀ ℤ) →+ ℤ := Finsupp.applyAddHom b
  let d := gradingDiagonal I weights hI ℓ
  refine ⟨d.val, d.property, ?_⟩
  change (Matrix.diagonal (gradingScale weights ℓ) * (1 : Equiv.Perm σ).permMatrix ℂ) i i ≠
    (Matrix.diagonal (gradingScale weights ℓ) * (1 : Equiv.Perm σ).permMatrix ℂ) j j
  simp only [Matrix.permMatrix_one, mul_one, Matrix.diagonal_apply_eq, gradingScale]
  intro h
  have hR : (2 : ℝ) ^ weights i b = (2 : ℝ) ^ weights j b := by
    change (2 : ℂ) ^ weights i b = (2 : ℂ) ^ weights j b at h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h
  exact hb (zpow_right_injective₀ (by norm_num : 0 < (2 : ℝ)) (by norm_num) hR)

end Grading

section Specialization

variable {σ G B : Type*} [Fintype σ]

/-- Two specializations that agree on the coordinate weights give the same multidegree.
This permits the use of different extensions from the lattice spanned by the weights. -/
theorem specialize_mdeg_congr (I : Ideal (MvPolynomial σ ℂ)) (weights : σ → G →₀ ℤ)
    (hfin : (Function.support (kPoly weights I)).Finite)
    {ζ ξ : (G →₀ ℤ) →+ (B →₀ ℤ)} (h : ∀ m, ζ (weights m) = ξ (weights m)) :
    linMap ζ (mdeg weights I) = linMap ξ (mdeg weights I) := by
  classical
  let L := (ζ - ξ).ker
  have hw (m) : weights m ∈ L := by
    change ζ (weights m) - ξ (weights m) = 0
    rw [h, sub_self]
  have hk (γ) (hg : γ ∉ L) : kPoly weights I γ = 0 := by
    unfold kPoly
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hilb_eq_zero _ _ _ (fun d hd => ?_), Nat.cast_zero, mul_zero]
    apply hg
    have hh := L.add_mem (hd ▸ weight_mem weights L hw d) (L.sum_mem fun m (_ : m ∈ t) => hw m)
    rwa [sub_add_cancel] at hh
  have hm (k : ℕ) : linMap ζ (kMoment weights I k) = linMap ξ (kMoment weights I k) := by
    have hsub : Function.support (fun γ => (kPoly weights I γ : ℚ) • lin γ ^ k) ⊆
        (hfin.toFinset : Set (G →₀ ℤ)) := by
      intro γ hg
      apply (Set.Finite.mem_toFinset hfin).mpr
      exact fun h0 => hg (by simp [h0])
    unfold kMoment
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro γ hg
    have hγ : γ ∈ L := by
      by_contra hn
      exact ((Set.Finite.mem_toFinset hfin).mp hg) (hk γ hn)
    have h' : ζ γ = ξ γ := sub_eq_zero.mp hγ
    simp only [map_smul, map_pow, linMap_lin, h']
  unfold mdeg
  split_ifs
  · rw [map_smul, map_smul, hm]
  · rw [map_zero, map_zero]

/-- A representation on an additive character lattice induces an action on its
specializations by precomposition with the inverse. -/
abbrev specializationAction {W L M : Type*} [Group W] [AddMonoid L] [AddMonoid M]
    (ρ : W →* Multiplicative (AddAut L)) : MulAction W (L →+ M) where
  smul w ζ := ζ.comp (ρ w⁻¹).toAdd.toAddMonoidHom
  one_smul ζ := by
    ext v
    change ζ ((ρ (1 : W)⁻¹).toAdd v) = ζ v
    simp
  mul_smul u v ζ := by
    ext x
    change ζ ((ρ (u * v)⁻¹).toAdd x) = ζ ((ρ v⁻¹).toAdd ((ρ u⁻¹).toAdd x))
    rw [mul_inv_rev, map_mul]
    rfl

/-- The specialized multidegree does not change when the specialization is composed with
the compatible character automorphism of a monomial symmetry. -/
theorem specialize_mdeg_of_mem_monSymm (I : Ideal (MvPolynomial σ ℂ))
    (weights : σ → G →₀ ℤ) (e : Equiv.Perm σ) (he : e ∈ monSymm I)
    (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hρ : ∀ m, weights (e m) = ρ (weights m))
    (ζ : (G →₀ ℤ) →+ (B →₀ ℤ)) :
    linMap (ζ.comp ρ.toAddMonoidHom) (mdeg weights I) = linMap ζ (mdeg weights I) := by
  obtain ⟨c, hc, hI⟩ := he
  rw [linMap_comp_apply, linMap_mdeg_eq_of_monHom weights e c hc I hI _ ρ.bijective hρ]

/-- Equivariance of the coordinate weights for an action of monomial symmetries implies
invariance under the induced action on specializations. -/
theorem specialize_mdeg_invariant {W : Type*} [Group W] (I : Ideal (MvPolynomial σ ℂ))
    (weights : σ → G →₀ ℤ) (e : W →* monSymm I) (ρ : W →* Multiplicative (AddAut (G →₀ ℤ)))
    (h : ∀ w m, weights ((e w).val m) = (ρ w).toAdd (weights m))
    (w : W) (ζ : (G →₀ ℤ) →+ (B →₀ ℤ)) :
    linMap ((specializationAction ρ).smul w ζ) (mdeg weights I) = linMap ζ (mdeg weights I) :=
  specialize_mdeg_of_mem_monSymm I weights _ (e w⁻¹).property (ρ w⁻¹).toAdd (h w⁻¹) ζ

/-- A monomial symmetry fixes the coefficients of the `K`-polynomial under its compatible
automorphism of the weight lattice. -/
theorem kPoly_apply_of_mem_monSymm (I : Ideal (MvPolynomial σ ℂ))
    (weights : σ → G →₀ ℤ) (e : Equiv.Perm σ) (he : e ∈ monSymm I)
    (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hρ : ∀ m, weights (e m) = ρ (weights m))
    (γ : G →₀ ℤ) : kPoly weights I (ρ γ) = kPoly weights I γ := by
  obtain ⟨c, hc, hI⟩ := he
  have hw := kPoly_monHom e c hc I hI weights
  rw [show (fun m => weights (e m)) = fun m => ρ.toAddMonoidHom (weights m) from funext hρ] at hw
  rw [← congrFun hw (ρ γ)]
  exact Geo.KWReverse.kPoly_comp_inj ρ.toAddMonoidHom ρ.injective weights I γ

/-- Evaluate a `K`-polynomial after a lattice specialization `ζ`, using `ev` to evaluate
the specialized characters. -/
def specializeKPoly {R : Type*} [Ring R] (K : (G →₀ ℤ) → ℤ)
    (ev : (B →₀ ℤ) → R) (ζ : (G →₀ ℤ) →+ (B →₀ ℤ)) : R :=
  ∑ᶠ γ, (K γ : R) * ev (ζ γ)

/-- Precomposing a character specialization with a compatible Weyl substitution fixes
the specialized `K`-polynomial. -/
theorem specialize_kPoly_of_mem_monSymm {R : Type*} [Ring R] (I : Ideal (MvPolynomial σ ℂ))
    (weights : σ → G →₀ ℤ) (e : Equiv.Perm σ) (he : e ∈ monSymm I)
    (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hρ : ∀ m, weights (e m) = ρ (weights m))
    (ev : (B →₀ ℤ) → R) (ζ : (G →₀ ℤ) →+ (B →₀ ℤ)) :
    specializeKPoly (kPoly weights I) ev (ζ.comp ρ.toAddMonoidHom) =
      specializeKPoly (kPoly weights I) ev ζ := by
  unfold specializeKPoly
  refine finsum_eq_of_bijective ρ ρ.bijective fun γ => ?_
  rw [kPoly_apply_of_mem_monSymm I weights e he ρ hρ γ]
  rfl

/-- The induced action on character specializations fixes the value of the `K`-polynomial. -/
theorem specialize_kPoly_invariant {W R : Type*} [Group W] [Ring R]
    (I : Ideal (MvPolynomial σ ℂ)) (weights : σ → G →₀ ℤ)
    (e : W →* monSymm I) (ρ : W →* Multiplicative (AddAut (G →₀ ℤ)))
    (h : ∀ w m, weights ((e w).val m) = (ρ w).toAdd (weights m))
    (ev : (B →₀ ℤ) → R) (w : W) (ζ : (G →₀ ℤ) →+ (B →₀ ℤ)) :
    specializeKPoly (kPoly weights I) ev ((specializationAction ρ).smul w ζ) =
      specializeKPoly (kPoly weights I) ev ζ :=
  specialize_kPoly_of_mem_monSymm I weights _ (e w⁻¹).property (ρ w⁻¹).toAdd (h w⁻¹) ev ζ

end Specialization

end

end MonSymm
end UnionCorr
