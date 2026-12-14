import StanleyConj.ZetaStripParameters
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The two general linear factors and the pivot torus

In §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026), a
pair (g,h) acts by gAh⁻¹ and hBg⁻¹. We compensate the determinant
terms of the graph action by the two pivot scalars. The kernel of the
resulting action consists of pairs of equal scalar matrices.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ

local notation "G" => (linSymm (tangentConeIdeal (Yideal n)))
local notation "D" => (blockGroup n)
local notation "GLN" => GL (Fin n) ℂ
local notation "V" => YCoord n → ℂ
local notation "Torus" => ℂˣ × ℂˣ


/-- The action of the block subgroup, with its two subgroup inclusions understood. -/
def onBlocks (F : D) (z : V) : V := move F.val z

/-- Multiplication in the block group is composition on points. -/
@[simp] theorem onBlocks_mul (F H : D) (z : V) :
    onBlocks (F*H) z = onBlocks F (onBlocks H z) := move_mul _ _ _

/-- The identity block action. -/
@[simp] theorem onBlocks_one (z : V) : onBlocks (1 : D) z = z := move_one _

/-- Matrices in the block subgroup are determined by their four coordinate outputs. -/
theorem block_ext {F H : D}
    (h : ∀ a A B b, onBlocks F (point a A B b) = onBlocks H (point a A B b)) : F = H := by
  apply Subtype.ext
  apply move_ext
  intro z
  rw [← point_blocks z]
  exact h _ _ _ _

/-- The two nonzero pivot scalars act independently, scaling B by their product. -/
def pivot (hn : 4 ≤ n) (t : Torus) : D :=
  ⟨(exists_pivot hn t.1.ne_zero t.2.ne_zero).choose,
    (exists_pivot hn t.1.ne_zero t.2.ne_zero).choose_spec.1⟩

/-- The pivot action on each coordinate block. -/
theorem pivot_point (hn : 4 ≤ n) (t : Torus) (a : ℂ) (A B : Mat) (b : ℂ) :
    onBlocks (pivot hn t) (point a A B b) =
      point (t.1.val*a) A ((t.1.val*t.2.val) • B) (t.2.val*b) := by
  funext m
  exact ((exists_pivot hn t.1.ne_zero t.2.ne_zero).choose_spec.2 _ m).trans (by
    rcases m with _ | (_ | _ | _) <;> simp [pivotFactor, point])

/-- Compensation for the determinant terms converts the graph action into
the usual left and right basis changes fixing both pivots. -/
theorem exists_leftRight (hn : 4 ≤ n) (g h : GLN) :
    ∃ F : D, ∀ a A B b, onBlocks F (point a A B b) =
      point a (g.val * A * (h⁻¹).val) (h.val * B * (g⁻¹).val) b := by
  let d := (h.val * (g⁻¹).val).det
  have hd : d ≠ 0 := by
    unfold d
    rw [det_mul]
    exact mul_ne_zero h.det_ne_zero (g⁻¹).det_ne_zero
  let t : Torus := (Units.mk0 d hd, Units.mk0 d⁻¹ (inv_ne_zero hd))
  obtain ⟨E,he⟩ := exists_matrix _ (graphLinear_injective h.det_ne_zero (g⁻¹).det_ne_zero)
  have he' : BasisChange E := ⟨_,_,h.det_ne_zero,(g⁻¹).det_ne_zero,.inl he⟩
  let J : D := ⟨⟨E, he'.mem_linSymm⟩, BasisChange.block (E := ⟨E, he'.mem_linSymm⟩) he'⟩
  have ha (a : ℂ) (A B : Mat) (b : ℂ) :
      onBlocks J (point a A B b) =
        point (d⁻¹*a) (g.val * A * (h⁻¹).val) (h.val * B * (g⁻¹).val) (d*b) := by
    change E.val *ᵥ _ = _
    rw [he]
    change Zeta.Group.actY h.val (g⁻¹).val 1 _ = _
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp [Zeta.Group.actY, Zeta.Group.actP, point, d,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.det_ne_zero)] <;> rfl
  refine ⟨pivot hn t * J, fun a A B b => ?_⟩
  rw [onBlocks_mul, ha, pivot_point]
  simp [t, hd]

/-- The pair of basis changes, with neither transpose nor pivot scaling. -/
def leftRight (hn : 4 ≤ n) (p : GLN × GLN) : D := (exists_leftRight hn p.1 p.2).choose

/-- The pair acts contragrediently on the two matrix coordinates. -/
theorem leftRight_point (hn : 4 ≤ n) (p : GLN × GLN) (a : ℂ) (A B : Mat) (b : ℂ) :
    onBlocks (leftRight hn p) (point a A B b) =
      point a (p.1.val * A * (p.2⁻¹).val) (p.2.val * B * (p.1⁻¹).val) b :=
  (exists_leftRight hn p.1 p.2).choose_spec a A B b

/-- The representation of the two general linear groups in the block subgroup. -/
def leftRightHom (hn : 4 ≤ n) : (GLN × GLN) →* D where
  toFun := leftRight hn
  map_one' := by
    apply block_ext
    intro a A B b
    rw [leftRight_point, onBlocks_one]
    simp
  map_mul' p q := by
    apply block_ext
    intro a A B b
    rw [onBlocks_mul, leftRight_point, leftRight_point, leftRight_point]
    simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

/-- A pair acts trivially precisely when its matrices are one common
scalar. Invertibility forces the scalar to be nonzero for n ≥ 4. -/
theorem leftRight_ker (hn : 4 ≤ n) (g h : GLN) :
    (g,h) ∈ (leftRightHom hn).ker ↔
      ∃ r : ℂ, g.val = Matrix.scalar _ r ∧ h.val = Matrix.scalar _ r := by
  rw [MonoidHom.mem_ker]
  change leftRight hn (g,h) = 1 ↔ _
  constructor
  · intro he
    have ha (A : Mat) : g.val * A * (h⁻¹).val = A := by
      have hh := leftRight_point hn (g,h) 0 A 0 0
      rw [he, onBlocks_one] at hh
      exact congrArg blockA hh.symm
    have hh (A : Mat) : g.val * A = A * h.val := by
      have e := congrArg (fun M => M * h.val) (ha A)
      simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] using e
    have heq : g.val = h.val := by simpa using hh 1
    have hs : h.val ∈ Set.range (Matrix.scalar (Fin n)) := by
      apply Matrix.mem_range_scalar_of_commute_single
      intro i j _
      rw [heq] at hh
      exact (hh _).symm
    obtain ⟨r,hr⟩ := hs
    exact ⟨r,heq.trans hr.symm,hr.symm⟩
  · rintro ⟨r,hr,hs⟩
    have hg : g = h := Units.ext (hr.trans hs.symm)
    subst h
    have he (A : Mat) : g.val * A * (g⁻¹).val = A := by
      have hc : Commute g.val A := hr.symm ▸ Matrix.scalar_commute r (Commute.all r) A
      rw [hc.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    apply block_ext
    intro a A B b
    rw [leftRight_point, onBlocks_one]
    simp only [he]

/-- The quotient P(n,n) by the common scalar subgroup identified in
`leftRight_ker`. -/
abbrev BasisQuotient (hn : 4 ≤ n) := (GLN × GLN) ⧸ (leftRightHom hn).ker

/-- The quotient is realized faithfully by pairs acting on A and B. -/
def basisEquiv (hn : 4 ≤ n) : BasisQuotient hn ≃* (leftRightHom hn).range :=
  QuotientGroup.quotientKerEquivRange _

/-- The quotient and the two pivot scalars before adjoining transposition. -/
abbrev DirectFactors (hn : 4 ≤ n) := BasisQuotient hn × (Torus)

/-- The quotient class of a pair of basis changes with specified pivot scalars. -/
def factors (hn : 4 ≤ n) (p : GLN × GLN) (t : Torus) : DirectFactors hn :=
  (QuotientGroup.mk p,t)

/-- Representatives exist for every element of the direct product. -/
theorem factors_surj (hn : 4 ≤ n) (x : DirectFactors hn) :
    ∃ p t, x = factors hn p t := by
  obtain ⟨p,hp⟩ := QuotientGroup.mk'_surjective (leftRightHom hn).ker x.1
  exact ⟨p,x.2,Prod.ext hp.symm rfl⟩

/-- The direct factors act by the indicated basis changes and pivots. -/
def directAction (hn : 4 ≤ n) (x : DirectFactors hn) : D :=
  (basisEquiv hn x.1).val * pivot hn x.2

/-- Evaluation on the four blocks in the conventions of the group formula. -/
theorem direct_point (hn : 4 ≤ n) (p : GLN × GLN) (t : Torus)
    (a : ℂ) (A B : Mat) (b : ℂ) :
    onBlocks (directAction hn (factors hn p t)) (point a A B b) =
      point (t.1.val*a) (p.1.val * A * (p.2⁻¹).val)
        ((t.1.val*t.2.val) • (p.2.val * B * (p.1⁻¹).val)) (t.2.val*b) := by
  change onBlocks (leftRight hn p * pivot hn t) _ = _
  rw [onBlocks_mul, pivot_point, leftRight_point, Matrix.mul_smul, Matrix.smul_mul]

/-- The two commuting factors act as a group. -/
def directHom (hn : 4 ≤ n) : DirectFactors hn →* D where
  toFun := directAction hn
  map_one' := by
    change directAction hn (factors hn 1 1) = 1
    apply block_ext
    intro a A B b
    rw [direct_point, onBlocks_one]
    simp
  map_mul' x y := by
    obtain ⟨p,t,rfl⟩ := factors_surj hn x
    obtain ⟨q,u,rfl⟩ := factors_surj hn y
    change directAction hn (factors hn (p*q) (t*u)) = _
    apply block_ext
    intro a A B b
    rw [onBlocks_mul, direct_point, direct_point, direct_point]
    simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul, mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_left_comm u.1.val t.2.val]

/-- Both pivots can be read off from the image. Faithfulness of P(n,n)
then implies faithfulness of the direct product. -/
theorem direct_injective (hn : 4 ≤ n) : Function.Injective (directHom hn) := by
  intro x y h
  obtain ⟨p,t,rfl⟩ := factors_surj hn x
  obtain ⟨q,u,rfl⟩ := factors_surj hn y
  change directAction hn _ = directAction hn _ at h
  have he := congrArg (fun F => onBlocks F (point 1 0 0 1)) h
  rw [direct_point, direct_point] at he
  have ht : t = u := by
    apply Prod.ext <;> apply Units.ext
    · simpa [point] using congrFun he .ap
    · simpa [point] using congrFun he (.c .Bp)
  subst u
  unfold directAction factors at h
  exact Prod.ext ((basisEquiv hn).injective (Subtype.ext (mul_right_cancel h))) rfl

end
end UnionCorr.StripCone
