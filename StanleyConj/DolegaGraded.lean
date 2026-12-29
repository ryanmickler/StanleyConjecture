import StanleyConj.DolegaSeries

/-!
# Passing to one Schur label and one bidegree

Exactness and finiteness in §5 of `notes/macdonald_cumulants/schur_positivity.md` are proved for the
whole complex, while the Euler characteristic of §6 is taken for one Schur label in one bidegree.
This file relates the two. It considers a family of direct summands of a complex, with projections
and inclusions that commute with the differential, such that every cochain has finitely many nonzero
projections. Each summand is then exact where the whole complex is, and if the last cokernel of the
whole complex is finite-dimensional, only finitely many summands have a nonzero last cokernel. No
bound on the degrees of the terms is assumed.
-/

namespace Dolega
noncomputable section

open Module

variable {K : Type*} [Field K] {ι : Type*}
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
  {V : ι → ℕ → Type*} [∀ b i, AddCommGroup (V b i)] [∀ b i, Module K (V b i)]
  (d : ∀ i, C i →ₗ[K] C (i+1)) (δ : ∀ b i, V b i →ₗ[K] V b (i+1))

/-- Split projections from one complex to a family of complexes indexed
by degrees. The projection and the section are cochain maps. -/
structure GradedRetracts where
  /-- Projection to a graded multiplicity space. -/
  proj : ∀ b i, C i →ₗ[K] V b i
  /-- Inclusion of the same space. -/
  incl : ∀ b i, V b i →ₗ[K] C i
  /-- Projection recovers each vector in the given summand. -/
  split : ∀ b i v, proj b i (incl b i v) = v
  /-- The projection respects the differential. -/
  project : ∀ b i x, proj b (i+1) (d i x) = δ b i (proj b i x)
  /-- The inclusion respects the differential. -/
  include_d : ∀ b i x, incl b (i+1) (δ b i x) = d i (incl b i x)
  /-- Each cochain has finite degree support. -/
  finite : ∀ i x, {b | proj b i x ≠ 0}.Finite

namespace GradedRetracts

variable {d δ} (G : GradedRetracts d δ)

/-- Projection descends to cochains modulo boundaries, also in degree zero. -/
def quotientProjection (b : ι) (i : ℕ) :
    C i ⧸ boundaries d i →ₗ[K] V b i ⧸ boundaries (δ b) i :=
  (boundaries d i).liftQ ((boundaries (δ b) i).mkQ.comp (G.proj b i)) (by
    rintro x hx
    change Submodule.Quotient.mk (G.proj b i x) = (0 : V b i ⧸ boundaries (δ b) i)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    cases i with
    | zero =>
      have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
      simp [hx0]
    | succ i =>
      obtain ⟨y, rfl⟩ := (show x ∈ LinearMap.range (d i) from hx)
      exact ⟨G.proj b i y, (G.project b i y).symm⟩)

/-- The map of quotients is given on representatives by the projection. -/
theorem quotientProjection_mk (b : ι) (i : ℕ) (x : C i) :
    G.quotientProjection b i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (G.proj b i x) := rfl

/-- Every class of the summand has a lift from the whole complex. -/
theorem surjective (b : ι) (i : ℕ) : Function.Surjective (G.quotientProjection b i) := by
  intro v
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨Submodule.Quotient.mk (G.incl b i x), by rw [G.quotientProjection_mk, G.split]⟩

include G in
/-- If the whole complex is exact below n, so is each graded summand.
For a cocycle include it, lift it through the preceding differential and
project the lift back to the given degree. -/
theorem exactBelow {n : ℕ} (h : ExactBelow d n) (b : ι) : ExactBelow (δ b) n := by
  intro i hi
  ext x
  rw [LinearMap.mem_ker]
  have hzero : δ b i x = 0 ↔ d i (G.incl b i x) = 0 := by
    rw [← G.include_d]
    constructor
    · intro hz
      rw [hz, map_zero]
    · intro hz
      rw [← G.split b (i+1) (δ b i x), hz, map_zero]
  rw [hzero, ← LinearMap.mem_ker, h i hi]
  cases i with
  | zero =>
    simp only [boundaries, Submodule.mem_bot]
    exact ⟨fun hx => by simpa [hx] using (G.split b 0 x).symm, fun hx => by simp [hx]⟩
  | succ i =>
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨G.proj b i y, by rw [← G.project, hy, G.split]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨G.incl b i y, (G.include_d b i y).symm⟩

include G in
/-- Finiteness of the whole cokernel in degree n implies that only
finitely many projected cokernels have nonzero dimension. This applies
even when the cochain spaces themselves are infinite-dimensional. -/
theorem finite_support (n : ℕ) [FiniteDimensional K (C n ⧸ boundaries d n)] :
    (Function.support fun b => finrank K (V b n ⧸ boundaries (δ b) n)).Finite := by
  obtain ⟨s, fs, hs⟩ := Submodule.fg_def.mp
    (Module.Finite.fg_top (R := K) (M := C n ⧸ boundaries d n))
  let support (x : C n ⧸ boundaries d n) := {b | G.quotientProjection b n x ≠ 0}
  have hsmall : ∀ x, (support x).Finite := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (G.finite n y).subset
    intro b hb hzero
    apply hb
    rw [G.quotientProjection_mk, hzero]
    rfl
  apply (fs.biUnion (t := support) fun x _ => hsmall x).subset
  intro b hb
  by_contra h
  have he : G.quotientProjection b n = 0 := by
    apply LinearMap.ext_on hs
    intro x hx
    change G.quotientProjection b n x = 0
    by_contra hne
    exact h (Set.mem_biUnion hx hne)
  have hzero : ∀ x : V b n ⧸ boundaries (δ b) n, x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := G.surjective b n x
    rw [he, LinearMap.zero_apply]
  let : Subsingleton (V b n ⧸ boundaries (δ b) n) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact hb finrank_zero_of_subsingleton

end GradedRetracts

end
end Dolega
