import StanleyConj.SmoothHornSections
import StanleyConj.SmoothHornCount
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Restriction of flag determinants to two copies of a common summand

This module defines the determinant sections of `notes/geometric_ktt/horn_separation.md`, §4. It
proves the product formula in (8) for their restriction to a direct sum, and the symmetry which
appears when both summands contain a common summand.

A flag problem is a `Flags.Pattern`. On each of the three sides it lists the pairs of a row vector
and a column covector at which an unknown linear map must vanish. The rows of the matrix
`Flags.coeffs` are these scalar equations, and its columns are the entries of the unknown map. If
a `FlagOrder` numbers the equations by the entries, the matrix is square and `flagDet` is its
determinant.

A `FlagSplit` divides the rows of a problem `T` between two smaller problems `U` and `V`. For
interleaved row frames the coefficient matrix is block diagonal after reordering. Its determinant
is the product of the two smaller determinants at the same column frame, times a sign which
depends only on the chosen orders (`FlagSplit.flagDet_join`). The two row sets can have different
cardinalities, including zero.

The space `flagSpan` is spanned by the determinants as functions of the row bases.

* `FlagSplit.restrict` is the restriction map (8). `FlagSplit.restrictAt` evaluates it at fixed
  row bases of the second summand.
* `flagRestriction_flip` is the symmetry on the common summand. It needs no dimension formula and
  no incidence hypothesis.
* `FlagSplit.exists_restrictAt_surjective` gives row bases of the second summand for which
  `restrictAt` is onto, when the second problem has a transverse pair of bases.

We use the convention of `Flags.boxes`. The inputs test the boxes of the diagram, and the output
tests the boxes outside the output diagram. Reversing the two lists on the output side gives the
tests for the rotated complement.
-/

noncomputable section

open Matrix
open scoped TensorProduct

namespace UnionCorr.KTT

open StanleySmooth.Horn.Flags

variable {ι α β κ : Type} {T : Pattern ι κ} {U : Pattern α κ} {V : Pattern β κ}

/-- A numbering of the equations of a flag problem by the entries `ι × κ` of the unknown map. With
such a numbering the coefficient matrix is square. -/
abbrev FlagOrder (T : Pattern ι κ) := (ι × κ) ≃ equations T

/-- A numbering of the equations of the three box patterns, for a triple which fits in the `r × w`
rectangle and satisfies `|λ| = |μ| + |ν|`. The rectangle may be empty. -/
def boxFlagOrder [Fintype ι] [Fintype κ] {r w : ℕ} {μ ν lam : YoungDiagram}
    (u : ι ≃ Fin r) (v : κ ≃ Fin w)
    (hm : Fits r w μ) (hn : Fits r w ν) (hl : Fits r w lam)
    (hs : lam.size = μ.size + ν.size) : FlagOrder (boxes u v μ ν lam) :=
  Fintype.equivOfCardEq (by
    classical
    have h := Fintype.card_subtype_le (inside u v lam)
    rw [Fintype.card_congr (cellsEquiv u v hl), Fintype.card_coe, Fintype.card_prod] at h
    change lam.size ≤ _ at h
    rw [card_equations u v hm hn hl, Fintype.card_prod, ← hs, Nat.add_sub_of_le h])

/-- A division of the rows of a flag problem `T` between the problems `U` and `V`. The ambient
coordinates are divided once, by `coord`. The row labels are divided separately on each side, by
`rows`. -/
structure FlagSplit (T : Pattern ι κ) (U : Pattern α κ) (V : Pattern β κ) where
  /-- The two coordinate blocks in the source of the unknown map. -/
  coord : (α ⊕ β) ≃ ι
  /-- The interleaving of basis vectors in each of the three lists. -/
  rows : Side → (α ⊕ β) ≃ ι
  /-- The first block uses exactly the tests of `U`. -/
  left : ∀ s i j, T s (rows s (.inl i)) j ↔ U s i j
  /-- The second block uses exactly the tests of `V`. -/
  right : ∀ s i j, T s (rows s (.inr i)) j ↔ V s i j

namespace FlagSplit

/-- A `RowSplit` of `SmoothHornFlags`, where both blocks have the same index type, gives a
`FlagSplit`. The ambient coordinates keep the block order, and only the three lists of vectors are
permuted. -/
def ofRowSplit {T : Pattern (α ⊕ α) κ} {U V : Pattern α κ}
    {e : Side → Equiv.Perm (α ⊕ α)} (h : RowSplit T U V e) : FlagSplit T U V :=
  ⟨Equiv.refl _, e, h.1, h.2⟩

variable (D : FlagSplit T U V)

/-- The direct sum of two frames. The vectors of `F` lie in the first coordinate block and those
of `H` in the second. On each side they are interleaved in the order given by `D.rows`. -/
def join (F : Frames α) (H : Frames β) : Frames ι :=
  fun s => (fromBlocks (F s) 0 0 (H s)).submatrix (D.rows s).symm D.coord.symm

/-- The interleaving agrees with `Flags.join` on the original row splits. -/
theorem ofRowSplit_join {T : Pattern (α ⊕ α) κ} {U V : Pattern α κ}
    {e : Side → Equiv.Perm (α ⊕ α)} (h : RowSplit T U V e) (F H : Frames α) :
    (ofRowSplit h).join F H = StanleySmooth.Horn.Flags.join e F H := rfl

/-- The equations in the two blocks enumerate the parent equations exactly once. -/
def equationEquiv : equations U ⊕ equations V ≃ equations T where
  toFun
    | .inl p => ⟨(p.val.1, D.rows p.val.1 (.inl p.val.2.1), p.val.2.2),
        (D.left _ _ _).mpr p.property⟩
    | .inr p => ⟨(p.val.1, D.rows p.val.1 (.inr p.val.2.1), p.val.2.2),
        (D.right _ _ _).mpr p.property⟩
  invFun
    | ⟨(s, i, j), h⟩ =>
      match he : (D.rows s).symm i with
      | .inl a => .inl ⟨(s, a, j), (D.left s a j).mp (by simpa [← he] using h)⟩
      | .inr b => .inr ⟨(s, b, j), (D.right s b j).mp (by simpa [← he] using h)⟩
  left_inv := by
    rintro (⟨⟨s, i, j⟩, h⟩ | ⟨⟨s, i, j⟩, h⟩) <;>
      dsimp <;> split <;> rename_i he <;> simp at he <;> subst_vars <;> rfl
  right_inv := by
    rintro ⟨⟨s, i, j⟩, h⟩
    dsimp
    split <;> rename_i he <;> split at he <;> rename_i hi <;>
      cases he <;> apply Subtype.ext <;> simp [← hi]

/-- The unknown entries of the two maps enumerate the entries of the parent map. -/
def coordinates : (α × κ) ⊕ (β × κ) ≃ ι × κ :=
  (Equiv.sumProdDistrib α β κ).symm.trans (D.coord.prodCongr (Equiv.refl κ))

/-- The numbering of the equations of `T` obtained from numberings for `U` and `V` on the two
coordinate blocks. For this numbering the product formula has sign `1`. -/
def order (u : FlagOrder U) (v : FlagOrder V) : FlagOrder T :=
  D.coordinates.symm.trans ((u.sumCongr v).trans D.equationEquiv)

end FlagSplit

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The determinant of the square system of flag equations, for fixed equation
order `o`. The frames need not be invertible. -/
def flagDet (o : FlagOrder T) (F : Frames ι) (G : Frames κ) : ℂ :=
  ((coeffs T F G).submatrix o id).det

/-- The determinant is nonzero exactly when the pair of frames is transverse, that is, when zero
is the only linear map satisfying all the flag equations. -/
theorem flagDet_ne_zero_iff (o : FlagOrder T) (F : Frames ι) (G : Frames κ) :
    flagDet o F G ≠ 0 ↔ Transverse T F G := by
  rw [flagDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, transverse_iff]
  constructor
  · intro h x y he
    exact h (funext fun i => congrFun he (o i))
  · intro h x y he
    apply h
    funext i
    obtain ⟨j, rfl⟩ := o.surjective i
    exact congrFun he j

namespace FlagSplit

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (D : FlagSplit T U V)

omit [Fintype κ] [DecidableEq κ] in
/-- An interleaving of bases gives bases, independently of the coordinate
identification and of the three row permutations. -/
theorem join_bases {F : Frames α} {H : Frames β} (hF : Bases F) (hH : Bases H) :
    Bases (D.join F H) := by
  intro s
  rw [join, ← det_submatrix_equiv_self D.coord, submatrix_submatrix]
  have h : D.coord.symm ∘ D.coord = id := funext fun i => D.coord.symm_apply_apply i
  rw [h, show (D.rows s).symm ∘ D.coord =
    ⇑(D.coord.trans (D.rows s).symm) from rfl, det_permute, det_fromBlocks_zero₂₁]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (mul_ne_zero (hF s) (hH s))

/-- For the numbering `D.order u v`, the determinant at interleaved row frames is the product of
the two smaller determinants at the same column frame. -/
theorem flagDet_join_order (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (G : Frames κ) :
    flagDet (D.order u v) (D.join F H) G = flagDet u F G * flagDet v H G := by
  unfold flagDet
  rw [← det_submatrix_equiv_self D.coordinates, submatrix_submatrix,
    ← det_fromBlocks_zero₂₁ _ (0 : Matrix (α × κ) (β × κ) ℂ) _]
  congr 1
  ext i j
  have h (p) : D.order u v (D.coordinates p) = D.equationEquiv ((u.sumCongr v) p) := by
    simp [order]
  simp only [submatrix_apply, Function.comp_apply, h, coeffs, of_apply]
  cases i <;> cases j <;> simp [equationEquiv, coordinates, join]

/-- The sign of the numbering `o` relative to the compatible numbering `D.order u v`. -/
def sign (o : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V) : ℂ :=
  (Equiv.Perm.sign (o.trans (D.order u v).symm) : ℤ)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The sign is nonzero, so it does not affect whether a determinant vanishes. -/
theorem sign_ne_zero (o : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V) :
    D.sign o u v ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero _)

/-- **The product formula in (8).** For arbitrary numberings of the equations, the determinant at
interleaved row frames is the product of the two smaller determinants at the same column frame,
times `D.sign o u v`. The sign does not depend on the frames. -/
theorem flagDet_join (o : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V)
    (F : Frames α) (H : Frames β) (G : Frames κ) :
    flagDet o (D.join F H) G = D.sign o u v * (flagDet u F G * flagDet v H G) := by
  rw [← D.flagDet_join_order, flagDet, sign, flagDet, ← det_permute, submatrix_submatrix]
  simp [Function.comp_def]

end FlagSplit

variable {γ δ ε : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε]
  {Y : Pattern α κ} {X : Pattern β κ} {C : Pattern γ κ}
  {Y₀ : Pattern δ κ} {X₀ : Pattern ε κ}

/-- Suppose both summands `Y` and `X` of `T` contain the problem `C`. Exchanging the frames `F`
and `H` of the two copies of `C` does not change the determinant of `T`. The remainder frames `R`
and `S` and the numbering of the equations of `T` are arbitrary. -/
theorem flagDet_swap (D : FlagSplit T Y X) (DY : FlagSplit Y C Y₀) (DX : FlagSplit X C X₀)
    (t : FlagOrder T) (c : FlagOrder C) (y₀ : FlagOrder Y₀) (x₀ : FlagOrder X₀)
    (F H : Frames γ) (R : Frames δ) (S : Frames ε) (G : Frames κ) :
    flagDet t (D.join (DY.join F R) (DX.join H S)) G =
      flagDet t (D.join (DY.join H R) (DX.join F S)) G := by
  simp only [D.flagDet_join t (DY.order c y₀) (DX.order c x₀),
    DY.flagDet_join_order, DX.flagDet_join_order]
  ac_rfl

section TensorValues

variable {P Q : Type} (L : Submodule ℂ (P → ℂ)) (M : Submodule ℂ (Q → ℂ))

/-- Evaluate a tensor of two function spaces on a pair of arguments. A simple tensor evaluates to
the product of the two values. -/
def tensorValues : L ⊗[ℂ] M →ₗ[ℂ] P → Q → ℂ :=
  LinearMap.pi fun p => M.subtype.comp <| (TensorProduct.lid ℂ M).toLinearMap.comp <|
    ((LinearMap.proj p).comp L.subtype).rTensor M

/-- The value of a simple tensor is the product of the values of its two factors. -/
theorem tensorValues_tmul (f : L) (g : M) (p : P) (q : Q) :
    tensorValues L M (f ⊗ₜ[ℂ] g) p q = f.val p * g.val q := by
  simp [tensorValues]

/-- A tensor of two function spaces is determined by its values at all pairs of arguments. In a
basis of the second space, evaluating the first variable recovers each coefficient function. -/
theorem tensorValues_injective : Function.Injective (tensorValues L M) := by
  classical
  let b := Module.Free.chooseBasis ℂ M
  let e := TensorProduct.equivFinsuppOfBasisRight (M := L) b
  let ev (p : P) := (TensorProduct.lid ℂ M).toLinearMap.comp
    (((LinearMap.proj p).comp L.subtype).rTensor M)
  have hc (z : L ⊗[ℂ] M) (i) (p : P) : (e z i).val p = b.repr (ev p z) i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp [e, ev, mul_comm]
    | add x y hx hy => simp [hx, hy]
  intro x y h
  apply e.injective
  ext i p
  have he (p : P) : ev p x = ev p y := Subtype.ext (congrFun h p)
  rw [hc, hc, he]

end TensorValues

/-- Triples of ordered bases, one for each side. Determinant sections are functions on this
set. -/
abbrev FlagBases (ι : Type) [Fintype ι] [DecidableEq ι] := {F : Frames ι // Bases F}

/-- The space `H_T` of §4. It is the span of the determinants, as functions of the triple `F` of
row bases, for all triples `G` of column bases. -/
def flagSpan (t : FlagOrder T) : Submodule ℂ (FlagBases ι → ℂ) :=
  Submodule.span ℂ (Set.range fun G : FlagBases κ => fun F : FlagBases ι =>
    flagDet t F.val G.val)

/-- The determinant section given by a triple `G` of column bases, as an element of
`flagSpan t`. -/
def flagSection (t : FlagOrder T) (G : FlagBases κ) : flagSpan t :=
  ⟨fun F => flagDet t F.val G.val, Submodule.subset_span ⟨G, rfl⟩⟩

/-- The determinant sections span `flagSpan t`, as elements of that space. -/
theorem span_flagSection (t : FlagOrder T) :
    Submodule.span ℂ (Set.range (flagSection t)) = ⊤ := by
  apply Submodule.map_injective_of_injective (flagSpan t).subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

section Polynomial

open MvPolynomial

/-- The Leibniz expansion separates each summand into a fixed function of
the row bases and a polynomial in the entries of the column frame. -/
private theorem flagDet_expansion (t : FlagOrder T) :
    ∃ (f : Equiv.Perm (ι × κ) → FlagBases ι → ℂ)
      (p : Equiv.Perm (ι × κ) → MvPolynomial (Side × κ × κ) ℂ),
      ∀ g : Side × κ × κ → ℂ, (fun F : FlagBases ι => flagDet t F.val (framesOf g)) =
        ∑ σ, eval g (p σ) • f σ := by
  refine ⟨fun σ F => ∏ i, F.val (t (σ i)).val.1 (t (σ i)).val.2.1 i.1,
    fun σ => MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, MvPolynomial.X ((t (σ i)).val.1, (t (σ i)).val.2.2, i.2), ?_⟩
  intro g
  funext F
  rw [flagDet, Matrix.det_apply', Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, StanleySmooth.Horn.Flags.coeffs, of_apply, framesOf,
    Finset.prod_mul_distrib,
    Pi.smul_apply, smul_eq_mul, map_mul, map_prod, eval_C, eval_X]
  ac_rfl

/-- The space of determinant sections is finite dimensional. It lies in the span of the finitely
many monomials in the row bases in the Leibniz expansion. The proof does not use the LR dimension
formula. -/
instance flagSpan_finiteDimensional (t : FlagOrder T) : FiniteDimensional ℂ (flagSpan t) := by
  obtain ⟨f, p, he⟩ := flagDet_expansion t
  let _ := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range f))
  rw [flagSpan, Submodule.span_le]
  rintro _ ⟨G, rfl⟩
  let g := fun a : Side × κ × κ => G.val a.1 a.2.1 a.2.2
  change (fun F : FlagBases ι => flagDet t F.val (framesOf g)) ∈ _
  rw [he]
  exact Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

/-- Let `p` be a nonzero polynomial in the entries of the column frames. Suppose every frame with
`p ≠ 0` consists of bases and its determinant section lies in the subspace `L`. Then `L` is the
whole space `flagSpan t`. Otherwise a linear functional which vanishes on `L` and is nonzero at
some section would give a nonzero polynomial vanishing wherever `p ≠ 0`. -/
theorem flagSpan_eq_top_of_open (t : FlagOrder T) (L : Submodule ℂ (flagSpan t))
    (p : MvPolynomial (Side × κ × κ) ℂ) (hp : p ≠ 0)
    (h : ∀ g, eval g p ≠ 0 → ∃ hb : Bases (framesOf g),
      flagSection t ⟨framesOf g, hb⟩ ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← span_flagSection t, Submodule.span_le]
  rintro _ ⟨G, rfl⟩
  by_contra hn
  obtain ⟨l, hl, hL⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨m, hm⟩ := LinearMap.exists_extend l
  obtain ⟨f, q, he⟩ := flagDet_expansion t
  let P := ∑ σ, q σ * MvPolynomial.C (m (f σ))
  have hP (g : Side × κ × κ → ℂ) (hb : Bases (framesOf g)) :
      eval g P = l (flagSection t ⟨framesOf g, hb⟩) := by
    rw [← hm, LinearMap.comp_apply]
    change _ = m (fun F : FlagBases ι => flagDet t F.val (framesOf g))
    rw [he]
    simp [P]
  have hz : p * P = 0 := by
    apply MvPolynomial.funext
    intro g
    rw [map_mul, map_zero]
    by_cases hg : eval g p = 0
    · rw [hg, zero_mul]
    obtain ⟨hb, hm'⟩ := h g hg
    rw [hP g hb, LinearMap.mem_ker.mp (hL hm'), mul_zero]
  have hzero := (mul_eq_zero.mp hz).resolve_left hp
  let g := fun a : Side × κ × κ => G.val a.1 a.2.1 a.2.2
  apply hl
  rw [← show eval g P = l (flagSection t G) from hP g G.property, hzero, map_zero]

end Polynomial

namespace FlagSplit

variable (D : FlagSplit T U V) (t : FlagOrder T) (u : FlagOrder U) (v : FlagOrder V)

/-- Interleaving two triples of ordered bases gives a triple of ordered bases. -/
def joinBases (F : FlagBases α) (H : FlagBases β) : FlagBases ι :=
  ⟨D.join F.val H.val, D.join_bases F.property H.property⟩

/-- The restriction of a section to interleaved bases, as a function of the two triples of
bases. -/
def onJoin : flagSpan t →ₗ[ℂ] FlagBases α → FlagBases β → ℂ :=
  LinearMap.pi fun F => LinearMap.pi fun H =>
    (LinearMap.proj (D.joinBases F H)).comp (flagSpan t).subtype

/-- By the product formula, every restricted section is the function of an element of the tensor
product of the two smaller section spaces. -/
theorem onJoin_mem_range (z : flagSpan t) :
    D.onJoin t z ∈ LinearMap.range (tensorValues (flagSpan u) (flagSpan v)) := by
  have h : ⊤ ≤ (LinearMap.range (tensorValues (flagSpan u) (flagSpan v))).comap
      (D.onJoin t) := by
    rw [← span_flagSection t, Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    refine ⟨D.sign t u v • (flagSection u G ⊗ₜ[ℂ] flagSection v G), ?_⟩
    funext F H
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, tensorValues_tmul]
    exact (D.flagDet_join t u v F.val H.val G.val).symm
  exact h Submodule.mem_top

/-- The restriction map of (8) to the tensor product, with the first block as the first tensor
factor. `FlagSplit.restrict_injective` in `GenKTTFlagDiagonal` proves that it is injective under
an incidence hypothesis. -/
def restrict : flagSpan t →ₗ[ℂ] flagSpan u ⊗[ℂ] flagSpan v :=
  (LinearEquiv.ofInjective _ (tensorValues_injective (flagSpan u) (flagSpan v))).symm.toLinearMap.comp
    ((D.onJoin t).codRestrict _ (D.onJoin_mem_range t u v))

/-- Evaluating the restricted tensor agrees with evaluating the original
section on the two interleaved triples of bases. -/
theorem restrict_eval (z : flagSpan t) (F : FlagBases α) (H : FlagBases β) :
    tensorValues (flagSpan u) (flagSpan v) (D.restrict t u v z) F H =
      z.val (D.joinBases F H) := by
  rw [restrict, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.ofInjective_symm_apply]
  rfl

/-- Formula (8) on each generating determinant, with the sign `D.sign t u v`. -/
theorem restrict_flagSection (G : FlagBases κ) :
    D.restrict t u v (flagSection t G) =
      D.sign t u v • (flagSection u G ⊗ₜ[ℂ] flagSection v G) := by
  apply tensorValues_injective
  funext F H
  rw [D.restrict_eval, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    tensorValues_tmul]
  exact D.flagDet_join t u v F.val H.val G.val

/-- The restriction of a section to the first block, with the row bases `H` of the second block
fixed. -/
def restrictAt (H : FlagBases β) : flagSpan t →ₗ[ℂ] flagSpan u :=
  (TensorProduct.rid ℂ (flagSpan u)).toLinearMap.comp <|
    (((LinearMap.proj H).comp (flagSpan v).subtype).lTensor (flagSpan u)).comp <|
      D.restrict t u v

/-- `restrictAt` sends each determinant section to the first-block section for the same column
bases, multiplied by the sign and by the determinant of the second block at `H`. -/
theorem restrictAt_flagSection (H : FlagBases β) (G : FlagBases κ) :
    D.restrictAt t u v H (flagSection t G) =
      (D.sign t u v * flagDet v H.val G.val) • flagSection u G := by
  rw [restrictAt, LinearMap.comp_apply, LinearMap.comp_apply, D.restrict_flagSection]
  simp [mul_smul, flagSection]

/-- The value of `restrictAt` at the bases `F` is the value of the original section at the
interleaved bases of `F` and `H`. -/
theorem restrictAt_eval (H : FlagBases β) (z : flagSpan t) (F : FlagBases α) :
    (D.restrictAt t u v H z).val F = z.val (D.joinBases F H) := by
  rw [← D.restrict_eval t u v, restrictAt, LinearMap.comp_apply, LinearMap.comp_apply]
  generalize D.restrict t u v z = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp [tensorValues_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]

/-- If the fixed bases `H` of the second block are transverse to some triple of column bases, then
`restrictAt` is onto. The second determinant is then nonzero on a nonempty principal open set of
column frames, and the first-block sections for these frames span the first space. -/
theorem restrictAt_surjective (H : FlagBases β) (G : FlagBases κ)
    (h : Transverse V H.val G.val) : Function.Surjective (D.restrictAt t u v H) := by
  obtain ⟨p, hp, ho⟩ := principal_open G.property h
  apply LinearMap.range_eq_top.mp
  apply flagSpan_eq_top_of_open u _ p hp
  intro g hg
  obtain ⟨hb, ht⟩ := ho g hg
  refine ⟨hb, ?_⟩
  have hn := mul_ne_zero (D.sign_ne_zero t u v) ((flagDet_ne_zero_iff v _ _).mpr ht)
  apply (Submodule.smul_mem_iff _ hn).mp
  exact ⟨flagSection t ⟨framesOf g, hb⟩, D.restrictAt_flagSection t u v H _⟩

/-- If the second problem has a transverse pair of bases, then `restrictAt` is onto for some row
bases of the second block. When the first block is the common summand, this is the surjection used
after (8). -/
theorem exists_restrictAt_surjective (h : Realized V) :
    ∃ H : FlagBases β, Function.Surjective (D.restrictAt t u v H) := by
  obtain ⟨H, G, hH, hG, ht⟩ := h
  exact ⟨⟨H, hH⟩, D.restrictAt_surjective t u v _ ⟨G, hG⟩ ht⟩

end FlagSplit

/-- **Symmetry on the common summand.** Restrict a section of `T` to `Y` and `X` by (8), and then
restrict each factor to the common summand `C` at fixed bases `R` and `S` of the two remainders.
The resulting tensor in `H_C ⊗ H_C` is unchanged by exchanging the two factors. This holds for all
`R` and `S`, because each determinant gives a multiple of `s ⊗ s` for one section `s` of `C`. -/
theorem flagRestriction_flip
    (D : FlagSplit T Y X) (DY : FlagSplit Y C Y₀) (DX : FlagSplit X C X₀)
    (t : FlagOrder T) (y : FlagOrder Y) (x : FlagOrder X)
    (c : FlagOrder C) (y₀ : FlagOrder Y₀) (x₀ : FlagOrder X₀)
    (R : FlagBases δ) (S : FlagBases ε) :
    ∀ z : flagSpan t, TensorProduct.comm ℂ (flagSpan c) (flagSpan c)
        (TensorProduct.map (DY.restrictAt y c y₀ R) (DX.restrictAt x c x₀ S)
          (D.restrict t y x z)) =
      TensorProduct.map (DY.restrictAt y c y₀ R) (DX.restrictAt x c x₀ S)
        (D.restrict t y x z) := by
  let q := (TensorProduct.map (DY.restrictAt y c y₀ R) (DX.restrictAt x c x₀ S)).comp
    (D.restrict t y x)
  suffices h : (TensorProduct.comm ℂ (flagSpan c) (flagSpan c)).toLinearMap.comp q = q from
    fun z => DFunLike.congr_fun h z
  apply LinearMap.ext_on_range (span_flagSection t)
  intro G
  simp only [q, LinearMap.comp_apply, D.restrict_flagSection, map_smul,
    TensorProduct.map_tmul, DY.restrictAt_flagSection, DX.restrictAt_flagSection,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearEquiv.coe_coe,
    TensorProduct.comm_tmul]

end UnionCorr.KTT
