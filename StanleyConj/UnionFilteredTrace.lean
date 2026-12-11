import StanleyConj.UnionKernelEulerTrace
import Mathlib.RingTheory.Filtration
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Traces of finite subquotients of a filtered module

At a fixed torus element the action is complex linear but may move base
scalars. We take the trace on each finite-dimensional subquotient. The
kernel and cokernel of multiplication by an eigenvector give the one-variable
difference formula used in the equivariant Hilbert–Serre induction.
-/

open LinearMap
namespace UnionCorr.FilteredTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R M : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
variable [Module ℂ M] [IsScalarTower ℂ R M]
variable {P Q B : Submodule R M} {T : M →ₗ[ℂ] M}

/-- A complex-linear operator preserves a submodule over the moving base
when it maps every vector of that submodule back into it. -/
abbrev Preserves (T : M →ₗ[ℂ] M) (P : Submodule R M) : Prop :=
  ∀ x ∈ P, T x ∈ P

/-- The complex vector space of a filtration interval. For nested
submodules `Q ≤ P` this is the quotient of `P` by `Q`. -/
abbrev Piece (P Q : Submodule R M) :=
  ↥P ⧸ (Q.comap P.subtype).restrictScalars ℂ

/-- The class of an element of the upper submodule in a filtration interval. -/
def project (P Q : Submodule R M) : P →ₗ[ℂ] Piece P Q :=
  ((Q.comap P.subtype).restrictScalars ℂ).mkQ

/-- Every class of an interval has a representative in the upper submodule. -/
theorem project_surjective (P Q : Submodule R M) : Function.Surjective (project P Q) :=
  Submodule.mkQ_surjective _

/-- A representative has zero class exactly when it belongs to the lower submodule. -/
theorem project_eq_zero (x : P) : project P Q x = 0 ↔ (x : M) ∈ Q :=
  Submodule.Quotient.mk_eq_zero _

variable {N : Type*} [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]

/-- Apply a complex-linear map to representatives of two filtration intervals.
Only compatibility with the upper and lower submodules is needed. -/
def onPiece {P' Q' : Submodule R N} (f : M →ₗ[ℂ] N)
    (hP : ∀ x ∈ P, f x ∈ P') (hQ : ∀ x ∈ Q, f x ∈ Q') : Piece P Q →ₗ[ℂ] Piece P' Q' :=
  ((Q.comap P.subtype).restrictScalars ℂ).mapQ ((Q'.comap P'.subtype).restrictScalars ℂ)
    (f.restrict (p := P.restrictScalars ℂ) (q := P'.restrictScalars ℂ) hP)
    (fun x hx => hQ x hx)

/-- On representatives, the induced map is given by the original operator. -/
theorem onPiece_project {P' Q' : Submodule R N} (f : M →ₗ[ℂ] N)
    (hP : ∀ x ∈ P, f x ∈ P') (hQ : ∀ x ∈ Q, f x ∈ Q') (x : P) :
    onPiece f hP hQ (project P Q x) = project P' Q' ⟨f x, hP x x.property⟩ := rfl

/-- The character value of the operator on a filtration interval. -/
def pieceTrace (hP : Preserves T P) (hQ : Preserves T Q) : ℂ :=
  LinearMap.trace ℂ _ (onPiece T hP hQ)

/-- An interval with identical endpoints has zero character. -/
theorem pieceTrace_self (hP : Preserves T P) : pieceTrace hP hP = 0 := by
  have hz : onPiece T hP hP = 0 := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := project_surjective P P v
    exact (project_eq_zero _).mpr (hP x x.property)
  rw [pieceTrace, hz, map_zero]

/-- When two filtration levels coincide, their quotient has zero trace
independently of the proofs of invariance used at the two levels. -/
theorem pieceTrace_eq_zero_of_eq (hP : Preserves T P) (hQ : Preserves T Q) (h : P = Q) :
    pieceTrace hP hQ = 0 := by
  subst Q
  exact pieceTrace_self hP

/-- Inclusion into a larger upper submodule induces an injection with
the same lower submodule. -/
theorem inclusion_injective (h : Q ≤ P) (B : Submodule R M) :
    Function.Injective (onPiece LinearMap.id (P := Q) (P' := P) (Q := B) (Q' := B)
      (fun _ hx => h hx) (fun _ hx => hx)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨x, rfl⟩ := project_surjective Q B v
  exact (project_eq_zero x).mpr ((project_eq_zero (P := P) (Q := B) ⟨x, h x.property⟩).mp hv)

/-- Enlarging the lower submodule induces a surjection of intervals. -/
theorem projection_surjective (P : Submodule R M) (h : B ≤ Q) :
    Function.Surjective (onPiece LinearMap.id (P := P) (P' := P) (Q := B) (Q' := Q)
      (fun _ hx => hx) (fun _ hx => h hx)) := by
  intro v
  obtain ⟨x, rfl⟩ := project_surjective P Q v
  exact ⟨project P B x, rfl⟩

/-- Cutting a filtration interval at an intermediate submodule gives
an exact sequence, before any finiteness or invariance assumption. -/
theorem piece_exact (h : Q ≤ P) (k : B ≤ Q) :
    LinearMap.range (onPiece LinearMap.id (P := Q) (P' := P) (Q := B) (Q' := B)
      (fun _ hx => h hx) (fun _ hx => hx)) =
    LinearMap.ker (onPiece LinearMap.id (P := P) (P' := P) (Q := B) (Q' := Q)
      (fun _ hx => hx) (fun _ hx => k hx)) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := project_surjective Q B x
    exact (project_eq_zero (P := P) (Q := Q) ⟨y, h y.property⟩).mpr y.property
  · intro hv
    obtain ⟨x, rfl⟩ := project_surjective P B v
    exact ⟨project Q B ⟨x, (project_eq_zero (Q := Q) x).mp hv⟩, rfl⟩

/-- Traces add when a finite interval is split at a preserved intermediate
submodule. This also applies to a semilinear action over the base. -/
theorem pieceTrace_add (hP : Preserves T P) (hQ : Preserves T Q) (hB : Preserves T B)
    (h : Q ≤ P) (k : B ≤ Q) [Module.Finite ℂ (Piece P B)] :
    pieceTrace hP hB = pieceTrace hQ hB + pieceTrace hP hQ := by
  let i : Piece Q B →ₗ[ℂ] Piece P B := onPiece LinearMap.id (fun _ hx => h hx) (fun _ hx => hx)
  let q : Piece P B →ₗ[ℂ] Piece P Q := onPiece LinearMap.id (fun _ hx => hx) (fun _ hx => k hx)
  have hi : Function.Injective i := inclusion_injective h B
  have hq : Function.Surjective q := projection_surjective P k
  let := Module.Finite.of_injective i hi
  let := Module.Finite.of_surjective q hq
  refine Isospectral.trace_short_exact i q hi ?_ hq _ _ _ ?_ ?_
  · exact piece_exact h k
  · intro x
    obtain ⟨y, rfl⟩ := project_surjective Q B x
    rfl
  · intro x
    obtain ⟨y, rfl⟩ := project_surjective P B x
    rfl

variable {P' Q' : Submodule R N} {U : N →ₗ[ℂ] N}

/-- If a base-linear map has the indicated kernel on the upper submodule
and is surjective modulo the target lower submodule, it identifies the two
intervals as complex vector spaces. -/
def pieceEquivOfMap (f : M →ₗ[R] N) (hk : ∀ x ∈ P, f x ∈ Q' ↔ x ∈ Q)
    (hr : Q' ⊔ P.map f = P') : Piece P Q ≃ₗ[ℂ] Piece P' Q' := by
  have htop (x : M) (hx : x ∈ P) : f x ∈ P' :=
    hr ▸ Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
  let g : Piece P Q →ₗ[ℂ] Piece P' Q' :=
    ((Q.comap P.subtype).restrictScalars ℂ).mapQ ((Q'.comap P'.subtype).restrictScalars ℂ)
      ((f.restrictScalars ℂ).restrict (p := P.restrictScalars ℂ) (q := P'.restrictScalars ℂ) htop)
      (fun x hx => (hk x x.property).mpr hx)
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      obtain ⟨x, rfl⟩ := project_surjective P Q v
      exact (project_eq_zero x).mpr ((hk x x.property).mp
        ((project_eq_zero (P := P') (Q := Q') ⟨f x, htop x x.property⟩).mp hv))
    · intro v
      obtain ⟨y, rfl⟩ := project_surjective P' Q' v
      obtain ⟨a, ha, _, ⟨x, hx, rfl⟩, he⟩ := Submodule.mem_sup.mp (hr.symm ▸ y.property : y.val ∈ Q' ⊔ P.map f)
      refine ⟨project P Q ⟨x,hx⟩, ?_⟩
      change project P' Q' ⟨f x, htop _ hx⟩ = project P' Q' y
      rw [← sub_eq_zero, ← map_sub, project_eq_zero]
      change f x - y.val ∈ Q'
      rw [← he, sub_add_cancel_right]
      exact Q'.neg_mem ha
  exact LinearEquiv.ofBijective g hg

/-- A linear map identifying the source and target subquotients takes
the source trace to the target trace with a factor `c` if it intertwines
the source operator multiplied by `c` with the target operator. This
covers multiplication by a coordinate of character `c`. -/
theorem pieceTrace_of_map (hP : Preserves T P) (hQ : Preserves T Q)
    (hP' : Preserves U P') (hQ' : Preserves U Q') (f : M →ₗ[R] N) (c : ℂ)
    (hT : ∀ x, U (f x) = c • f (T x))
    (hk : ∀ x ∈ P, f x ∈ Q' ↔ x ∈ Q) (hr : Q' ⊔ P.map f = P') :
    pieceTrace hP' hQ' = c * pieceTrace hP hQ := by
  have htop (x : M) (hx : x ∈ P) : f x ∈ P' :=
    hr ▸ Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)
  let e := pieceEquivOfMap f hk hr
  have he : onPiece U hP' hQ' = e.conj (c • onPiece T hP hQ) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change onPiece U hP' hQ' (e x) = e ((c • onPiece T hP hQ) (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply, LinearMap.smul_apply, map_smul]
    obtain ⟨v, rfl⟩ := project_surjective P Q x
    change project P' Q' ⟨U (f v), hP' _ (htop v v.property)⟩ =
      c • project P' Q' ⟨f (T v), htop _ (hP v v.property)⟩
    rw [← map_smul]
    exact congrArg (project P' Q') (Subtype.ext (hT v))
  rw [pieceTrace, he, LinearMap.trace_conj', map_smul, smul_eq_mul, pieceTrace]

/-- For a map of two finite intervals of character `c`, the difference
of their traces is the cokernel trace minus `c` times the kernel trace.
The upper kernel and lower cokernel are taken in the original modules,
so the formula can be iterated without forming nested quotients. -/
theorem pieceTrace_difference (hP : Preserves T P) (hQ : Preserves T Q)
    (hP' : Preserves U P') (hQ' : Preserves U Q') (f : M →ₗ[R] N) (c : ℂ)
    (hT : ∀ x, U (f x) = c • f (T x)) (h : Q ≤ P) (h' : Q' ≤ P')
    (hp : P.map f ≤ P') (hq : Q ≤ Q'.comap f)
    (hk : Preserves T (P ⊓ Q'.comap f)) (hi : Preserves U (Q' ⊔ P.map f))
    [Module.Finite ℂ (Piece P Q)] [Module.Finite ℂ (Piece P' Q')] :
    pieceTrace hP' hQ' - c * pieceTrace hP hQ =
      pieceTrace hP' hi - c * pieceTrace hk hQ := by
  have him := pieceTrace_of_map hP hk hi hQ' f c hT
    (fun x hx => ⟨fun hfx => ⟨hx,hfx⟩, fun hmem => hmem.2⟩) rfl
  rw [pieceTrace_add hP' hi hQ' (sup_le h' hp) le_sup_left,
    pieceTrace_add hP hk hQ inf_le_left (le_inf h hq), him, mul_add]
  abel

/-- The coordinate difference operator on a sequence of traces. We use
forward indices so each term is defined also at the zeroth jet. Expanding
the product of the shifts minus the coordinate characters gives this sum. -/
def difference {ι : Type*} (w : ι → ℂ) (s : Finset ι) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ u ∈ s.powerset, (-1 : ℂ) ^ u.card * (∏ i ∈ u, w i) * a (n + (s.card - u.card))

/-- With no coordinates the difference operator is the identity. -/
@[simp] theorem difference_empty {ι : Type*} (w : ι → ℂ) (a : ℕ → ℂ) (n : ℕ) :
    difference w ∅ a n = a n := by simp [difference]

/-- Adding a coordinate of character `w i` takes the corresponding
first difference before applying the other factors of the numerator. -/
theorem difference_insert {ι : Type*} [DecidableEq ι] (w : ι → ℂ) {s : Finset ι}
    {i : ι} (hi : i ∉ s) (a : ℕ → ℂ) (n : ℕ) :
    difference w (insert i s) a n =
      difference w s (fun k => a (k + 1) - w i * a k) n := by
  rw [difference, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, difference]
  apply Finset.sum_congr rfl
  intro u hu
  have h := Finset.mem_powerset.mp hu
  have hiu := Finset.notMem_mono h hi
  have hcard := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiu,
    Finset.prod_insert hiu, pow_succ, Nat.add_sub_add_right,
    show n + (s.card + 1 - u.card) = n + (s.card - u.card) + 1 by omega]
  ring

/-- The finite difference is linear in the sequence of character values.
In particular it distributes over the alternating trace of a complex. -/
theorem difference_sub_mul {ι : Type*} (w : ι → ℂ) (s : Finset ι)
    (a b : ℕ → ℂ) (c : ℂ) (n : ℕ) :
    difference w s (fun k => a k - c * b k) n =
      difference w s a n - c * difference w s b n := by
  unfold difference
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

end
end UnionCorr.FilteredTrace
