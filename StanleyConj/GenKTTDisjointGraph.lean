import StanleyConj.GenKTTInfLinear
import StanleyConj.GenKTTInfFamilies
import StanleyConj.GenKTTArtinParts
import StanleyConj.GenKTTJoinArtin
import StanleyConj.GenKTTArtinUnique
import StanleyConj.GenKTTProductInitial

/-!
# The two inverse constructions at disjoint supports

Let `z` be the disjoint union of a child `A` moved to ordinate one and a child `B` at the origin,
the point of (2) in §2 of `notes/geometric_ktt/horn_separation.md` with `s = 1`. Use coordinates
centered at each of these three points. Over every ℂ-algebra whose residue map to ℂ has nilpotent
kernel, joining sends a pair of families on the two children to a family on the parent
(`JoinPoint.joinMap`), and splitting sends a family on the parent to a pair on the two children
(`JoinPoint.splitMap`). Both are given by the relation `disjointGraph`, read in opposite
directions, so they are inverse to each other. `GenKTTDisjointCone.lean` deduces the product
decomposition of the scheme tangent cone at `z`.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T A B : Triple} {z : T.V → ℂ} {R S σ : Type}
  [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The ideal of the union correspondence of `T` in coordinates centered at `p`. It consists of
the polynomials `f(· + p)` for `f` in `unionIdeal`. -/
abbrev Triple.centerIdeal (T : Triple) (p : T.V → ℂ) :=
  (unionIdeal T.1 T.2.1 T.2.2).map (Window.transl p)

/-- The tuple `u + p` over a ℂ-algebra. It converts coordinates centered at `p` to the original
coordinates. -/
def restore (p : σ → ℂ) (u : σ → R) (i : σ) : R := u i + algebraMap ℂ R (p i)

/-- The tuple `u - p` over a ℂ-algebra. It converts the original coordinates to coordinates
centered at `p`. -/
def recenter (p : σ → ℂ) (u : σ → R) (i : σ) : R := u i - algebraMap ℂ R (p i)

/-- Adding back the same center recovers the original family. -/
@[simp] theorem restore_recenter (p : σ → ℂ) (u : σ → R) :
    restore p (recenter p u) = u := funext fun _ => sub_add_cancel _ _

/-- Adding the center commutes with maps of complex algebras. -/
theorem restore_map (p : σ → ℂ) (u : σ → R) (g : R →ₐ[ℂ] S) :
    restore p (g ∘ u) = g ∘ restore p u := by
  funext i
  simp [restore]

/-- Adding the center `p` is injective on tuples. Equality of centered families can therefore be
checked in the original coordinates. -/
theorem restore_injective (p : σ → ℂ) :
    Function.Injective (restore (R := R) p) := by
  intro u v h
  exact funext fun i => add_right_cancel (congrFun h i)

/-- A tuple `u` is a family with residue zero on the centered ideal if and only if `u + p` has
residue `p` and satisfies the equations of the union correspondence of `T`, as identities in `R`. -/
theorem Triple.infPoint_iff {p : T.V → ℂ} {u : T.V → R} {r : R →ₐ[ℂ] ℂ} :
    InfPoint (T.centerIdeal p) r u ↔ r ∘ restore p u = p ∧
      ∀ f ∈ unionIdeal T.1 T.2.1 T.2.2, aeval (restore p u) f = 0 :=
  InfPoint.transl_iff _ _ _ _

/-- The relation between a pair of child families and a parent family, in centered coordinates.
The tuple `u` consists of coordinates for `A` centered at its displaced point and for `B`
centered at the origin, and `v` consists of coordinates for `T` centered at `z`. The relation
says that the parent family is the disjoint union of the two child families in each of the three
diagrams, with equality of ideals over `R`. -/
def disjointGraph (T A B : Triple) (z : T.V → ℂ)
    (u : A.V ⊕ B.V → R) (v : T.V → R) : Prop :=
  Honeycomb.JoinedTriple A.honey B.honey T.honey (restore A.displaced (u ∘ Sum.inl))
    (restore 0 (u ∘ Sum.inr)) (restore z v)

/-- The relation `disjointGraph` is preserved by every map `R → S` of ℂ-algebras. -/
theorem disjointGraph.map {u : A.V ⊕ B.V → R} {v : T.V → R}
    (h : disjointGraph T A B z u v) (g : R →ₐ[ℂ] S) :
    disjointGraph T A B z (g ∘ u) (g ∘ v) := by
  unfold disjointGraph at *
  rw [Function.comp_assoc, Function.comp_assoc, restore_map, restore_map, restore_map]
  exact h.map g

namespace JoinPoint

variable (J : JoinPoint T A B A.displaced 0 z)
    (ha : A.2.2.size = A.1.size + A.2.1.size) (hb : B.2.2.size = B.1.size + B.2.1.size)
include J ha hb

/-- Joining, as a map of infinitesimal families. Over an algebra with nilpotent residue kernel, a
pair of families on the two children has a unique disjoint union in the chart of `T` with residue
`z`. It satisfies the equations of the union correspondence of `T` over the whole algebra. -/
def joinMap :
    InfMap (prodIdeal (A.centerIdeal A.displaced) (B.centerIdeal 0)) (T.centerIdeal z) where
  graph := disjointGraph T A B z
  change h g := disjointGraph.map h g
  existsUnique r hr u hu := by
    obtain ⟨hl,hr'⟩ := (InfPoint.prodIdeal_iff _ _ _ _).mp hu
    obtain ⟨hx,hX⟩ := Triple.infPoint_iff.mp hl
    obtain ⟨hy,hY⟩ := Triple.infPoint_iff.mp hr'
    obtain ⟨Z,hz,hZ,hj⟩ := J.join_artin ha hb r hr hx hy hX hY
    refine ⟨recenter z Z,⟨Triple.infPoint_iff.mpr ?_,?_⟩,?_⟩
    · rw [restore_recenter]
      exact ⟨hz,hZ⟩
    · unfold disjointGraph
      rwa [restore_recenter]
    rintro v ⟨_,hv⟩
    apply restore_injective z
    rw [restore_recenter]
    exact joinedTriple_parent_unique (A := A) (B := B) (T := T) hv hj

/-- Splitting, as a map of infinitesimal families in the direction opposite to
`JoinPoint.joinMap`. Over an algebra with nilpotent residue kernel, a family on the parent with
residue `z` is the disjoint union of a unique pair of families on the two children. The residues
at ordinates one and zero distinguish the two children. -/
def splitMap :
    InfMap (T.centerIdeal z) (prodIdeal (A.centerIdeal A.displaced) (B.centerIdeal 0)) where
  graph u v := disjointGraph T A B z v u
  change h g := disjointGraph.map h g
  existsUnique r hr v hv := by
    obtain ⟨hz,hZ⟩ := Triple.infPoint_iff.mp hv
    obtain ⟨X,Y,hx,hy,hj,hX,hY⟩ := J.split_artin_at_centres r hr ha hb
      (fun f hf => RingHom.mem_ker.mpr (hZ f hf)) hz
    let u := Sum.elim (recenter A.displaced X) (recenter 0 Y)
    have hu : restore A.displaced (u ∘ Sum.inl) = X := restore_recenter _ _
    have hw : restore 0 (u ∘ Sum.inr) = Y := restore_recenter _ _
    refine ⟨u,⟨(InfPoint.prodIdeal_iff _ _ _ _).mpr
      ⟨Triple.infPoint_iff.mpr ?_,Triple.infPoint_iff.mpr ?_⟩,?_⟩,?_⟩
    · rw [hu]
      exact ⟨hx,fun f hf => RingHom.mem_ker.mp (hX hf)⟩
    · rw [hw]
      exact ⟨hy,fun f hf => RingHom.mem_ker.mp (hY hf)⟩
    · unfold disjointGraph
      rwa [hu,hw]
    rintro u' ⟨hs,hj'⟩
    obtain ⟨hl,hr'⟩ := (InfPoint.prodIdeal_iff _ _ _ _).mp hs
    obtain ⟨h₁,h₂⟩ := J.children_unique r hr hz
      (Triple.infPoint_iff.mp hl).1 (Triple.infPoint_iff.mp hr').1 hx hy hj' hj
    have h₁' := restore_injective _ (h₁.trans hu.symm)
    have h₂' := restore_injective _ (h₂.trans hw.symm)
    funext i
    cases i with
    | inl i => exact congrFun h₁' i
    | inr i => exact congrFun h₂' i

end JoinPoint
end UnionCorr.KTT
