import StanleyConj.GenKTTEtaleArtin
import StanleyConj.GenKTTDisjointPoint
import StanleyConj.SmoothHornEtale

/-!
# Restricting a union family to two disjoint support blocks

Let `R` be a commutative ℂ-algebra with a residue map to ℂ whose kernel is nilpotent.
`JoinPoint.split_artin` splits a family over `R` on the union correspondence of a parent `T` into
families over `R` on the union correspondences of two children `A` and `B` with disjoint
supports. It is the converse of `JoinPoint.join_artin`, and gives the splitting direction of the
disjoint-support argument after (2) in §2 of `notes/geometric_ktt/horn_separation.md`. The
argument extends `Etale.split_base` and the first part of `Etale.split_velocity` in
`SmoothHornEtale.lean`, which treat the dual numbers for §3, Lemma 5 of
`notes/stanley_8_5/smoothness_and_8_5.md`.

The proof first splits the two inputs and the output over a common reduced base, where the three
disjoint unions hold. At complex points where the output of each child is also disjoint from the
inputs of the other child, the graph condition of the parent implies the graph conditions of both
children. The graph determinant of the parent is a nonzerodivisor on the base and is cancelled
before specialization. The equations of the two child union correspondences therefore hold over
`R`, even if the determinant vanishes at the residue point.
-/

noncomputable section

namespace UnionCorr.KTT

open MvPolynomial StanleySmooth StanleySmooth.Horn
open StanleySmooth.Horn.Etale (first second third triple triple_ext)

variable {T A B : Triple} {x : A.V → ℂ} {y : B.V → ℂ} {z : T.V → ℂ}
variable {R : Type} [CommRing R] [Algebra ℂ R]

namespace EtaleArtin

/-- Let `Z` be a family over `R` on the union correspondence of `T` whose residue is the disjoint
union of `x` and `y`. Then `Z` is the specialization of a family `u` over a reduced ℂ-algebra `D`
of finite type which is the disjoint union of two families `l` and `r` in all three diagrams,
with equality of ideals over `D`. At the `R`-point `g` the residues of `l` and `r` are `x` and
`y`. At every complex point of `D` where the nonzerodivisor `a` is nonzero, `u` is a point of
`unionSet`. The statement does not say that `l` and `r` satisfy the union equations of `A` and
`B`. -/
theorem split_base (J : JoinPoint T A B x y z) (res : R →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    (hs : T.2.2.size = T.1.size + T.2.1.size) {Z : T.V → R}
    (hZ : unionIdeal T.1 T.2.1 T.2.2 ≤ RingHom.ker (aeval Z).toRingHom)
    (hz : res ∘ Z = z) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra ℂ D) (_ : Algebra.FiniteType ℂ D)
      (_ : IsReduced D) (a : D) (g : D →ₐ[ℂ] R) (u : T.V → D) (l : A.V → D) (r : B.V → D),
      IsSMulRegular D a ∧ g ∘ u = Z ∧ res ∘ g ∘ l = x ∧ res ∘ g ∘ r = y ∧
      Honeycomb.JoinedTriple A.honey B.honey T.honey l r u ∧
      ∀ p : D →ₐ[ℂ] ℂ, p a ≠ 0 → p ∘ u ∈ unionSet T.1 T.2.1 T.2.2 := by
  obtain ⟨D, _, _, _, _, a, g, u, ha, hu₁, hu₂, hu₃, hu, hg⟩ := union_base hs hZ
  have hz' : res ∘ g ∘ u = z := by rw [hu, hz]
  obtain ⟨D₁, _, _, _, _, j₁, g₁, l₁, r₁, ha₁, hg₁, hx₁, hy₁, h₁⟩ :=
    split_chart res hnil J.hm ha g (first u) hu₁ (comp1 x) (comp1 y) (by
      have h := J.mu
      rw [← hz'] at h
      exact h)
  obtain ⟨D₂, _, _, _, _, j₂, g₂, l₂, r₂, ha₂, hg₂, hx₂, hy₂, h₂⟩ :=
    split_chart res hnil J.hn ha₁ g₁ (j₁ ∘ second u) (hu₂.map j₁.toRingHom)
      (comp2 x) (comp2 y) (by
        have h := J.nu
        rw [← hz', ← hg₁] at h
        exact h)
  let j₂₁ := j₂.comp j₁
  obtain ⟨D₃, _, _, _, _, j₃, g₃, l₃, r₃, ha₃, hg₃, hx₃, hy₃, h₃⟩ :=
    split_chart res hnil J.hl ha₂ g₂ (j₂₁ ∘ third u) (hu₃.map j₂₁.toRingHom)
      (comp3 x) (comp3 y) (by
        have h := J.lam
        rw [← hz', ← hg₁, ← hg₂] at h
        exact h)
  let j₃₂ := j₃.comp j₂
  let j := j₃.comp j₂₁
  let l := triple (j₃₂ ∘ l₁) (j₃ ∘ l₂) l₃
  let r := triple (j₃₂ ∘ r₁) (j₃ ∘ r₂) r₃
  rw [← hg₁, ← hg₂, ← hg₃] at hu
  rw [← hg₂, ← hg₃] at hx₁ hy₁
  rw [← hg₃] at hx₂ hy₂
  exact ⟨D₃, inferInstance, inferInstance, inferInstance, inferInstance, j a, g₃, j ∘ u, l, r,
    ha₃, hu, triple_ext hx₁ hx₂ hx₃, triple_ext hy₁ hy₂ hy₃,
    ⟨h₁.map j₃₂, h₂.map j₃, h₃⟩, fun p => hg (p.comp j)⟩

/-- If a complex chart point `u` is the disjoint union of `l` and `r`, the triple `(l, r, u)` is
a point of `unionSet`. -/
private theorem graph_of_joined {μ ν lam : YoungDiagram}
    {l : ChartVar μ → ℂ} {r : ChartVar ν → ℂ} {u : ChartVar lam → ℂ}
    (h : Honeycomb.Joined l r u) : triple l r u ∈ unionSet μ ν lam :=
  ⟨h.left, h.right, h.output, h.disjoint.sup_eq, h.ideal⟩

end EtaleArtin

/-- **Splitting a family over a nilpotent extension.** Let `z` be the disjoint union of `x` and
`y`, and let `Z` be a family over `R` with residue `z` that satisfies the union equations of `T`.
Suppose that the output of `x` is disjoint from both inputs of `y`, and the output of `y` from
both inputs of `x`. If the residue map has nilpotent kernel, there are families `X` and `Y` over
`R` with residues `x` and `y` whose disjoint union is `Z` in each of the three diagrams. They
satisfy the union equations of `A` and `B`. The union equations and the three equalities of
ideals hold over `R`, not only at the residue point. -/
theorem JoinPoint.split_artin (J : JoinPoint T A B x y z) (res : R →ₐ[ℂ] ℂ)
    (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    (hs : T.2.2.size = T.1.size + T.2.1.size)
    (h₄ : IsCoprime (pointIdeal A.2.2 (comp3 x)) (pointIdeal B.1 (comp1 y)))
    (h₅ : IsCoprime (pointIdeal A.2.2 (comp3 x)) (pointIdeal B.2.1 (comp2 y)))
    (h₆ : IsCoprime (pointIdeal B.2.2 (comp3 y)) (pointIdeal A.1 (comp1 x)))
    (h₇ : IsCoprime (pointIdeal B.2.2 (comp3 y)) (pointIdeal A.2.1 (comp2 x)))
    {Z : T.V → R} (hZ : unionIdeal T.1 T.2.1 T.2.2 ≤ RingHom.ker (aeval Z).toRingHom)
    (hz : res ∘ Z = z) :
    ∃ (X : A.V → R) (Y : B.V → R), res ∘ X = x ∧ res ∘ Y = y ∧
      Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z ∧
      unionIdeal A.1 A.2.1 A.2.2 ≤ RingHom.ker (aeval X).toRingHom ∧
      unionIdeal B.1 B.2.1 B.2.2 ≤ RingHom.ker (aeval Y).toRingHom := by
  obtain ⟨D, _, _, _, _, a, g, u, l, r, ha, hu, hx, hy, hj, hg⟩ :=
    EtaleArtin.split_base J res hnil hs hZ hz
  let o := res.comp g
  rw [← hx, ← hy] at h₄ h₅ h₆ h₇
  obtain ⟨t₁, ht₁, hc₁⟩ := Etale.cross_open o hj.h₃.left hj.h₁.right h₄
  obtain ⟨t₂, ht₂, hc₂⟩ := Etale.cross_open o hj.h₃.left hj.h₂.right h₅
  obtain ⟨t₃, ht₃, hc₃⟩ := Etale.cross_open o hj.h₃.right hj.h₁.left h₆
  obtain ⟨t₄, ht₄, hc₄⟩ := Etale.cross_open o hj.h₃.right hj.h₂.left h₇
  let t := (t₁ * t₂) * (t₃ * t₄)
  have ht : res (g t) ≠ 0 := by
    change o t ≠ 0
    simp only [t, map_mul, mul_ne_zero_iff]
    exact ⟨⟨ht₁, ht₂⟩, ht₃, ht₄⟩
  have hxy (p : D →ₐ[ℂ] ℂ) (hd : p a ≠ 0) (ht' : p t ≠ 0) :
      p ∘ l ∈ unionSet A.1 A.2.1 A.2.2 ∧ p ∘ r ∈ unionSet B.1 B.2.1 B.2.2 := by
    simp only [t, map_mul, mul_ne_zero_iff] at ht'
    have hp := hj.map p
    exact Etale.graph_parts (x := p ∘ l) (y := p ∘ r) (hg p hd)
      (EtaleArtin.graph_of_joined hp.h₁) (EtaleArtin.graph_of_joined hp.h₂)
      (EtaleArtin.graph_of_joined hp.h₃) (hc₁ p ht'.1.1) (hc₂ p ht'.1.2)
      (hc₃ p ht'.2.1) (hc₄ p ht'.2.2)
  have hj' := hj.map g
  rw [hu] at hj'
  exact ⟨g ∘ l, g ∘ r, hx, hy, hj',
    EtaleArtin.specialize res hnil ha g ht l (fun p hd ht' => (hxy p hd ht').1),
    EtaleArtin.specialize res hnil ha g ht r (fun p hd ht' => (hxy p hd ht').2)⟩

/-- The statement of `JoinPoint.split_artin` at the point of (2) with `s = 1`, where `A` is
supported at ordinate one and `B` at ordinate zero. The four disjointness hypotheses between
outputs and opposite inputs hold there, since the ordinates differ. Either child may be empty. -/
theorem JoinPoint.split_artin_at_centres (J : JoinPoint T A B A.displaced 0 z)
    (res : R →ₐ[ℂ] ℂ) (hnil : IsNilpotent (RingHom.ker res.toRingHom))
    (ha : A.2.2.size = A.1.size + A.2.1.size) (hb : B.2.2.size = B.1.size + B.2.1.size)
    {Z : T.V → R} (hZ : unionIdeal T.1 T.2.1 T.2.2 ≤ RingHom.ker (aeval Z).toRingHom)
    (hz : res ∘ Z = z) :
    ∃ (X : A.V → R) (Y : B.V → R), res ∘ X = A.displaced ∧ res ∘ Y = 0 ∧
      Honeycomb.JoinedTriple A.honey B.honey T.honey X Y Z ∧
      unionIdeal A.1 A.2.1 A.2.2 ≤ RingHom.ker (aeval X).toRingHom ∧
      unionIdeal B.1 B.2.1 B.2.2 ≤ RingHom.ker (aeval Y).toRingHom := by
  have hs : T.2.2.size = T.1.size + T.2.1.size := by
    rw [J.hl, J.hm, J.hn, ha, hb]
    omega
  exact J.split_artin res hnil hs
    (centres_coprime A.2.2 B.1) (centres_coprime A.2.2 B.2.1)
    (centres_coprime A.1 B.2.2).symm (centres_coprime A.2.1 B.2.2).symm hZ hz

end UnionCorr.KTT
