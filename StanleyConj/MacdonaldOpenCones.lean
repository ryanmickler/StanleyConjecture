import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evaluating integral open cones at a character

This module proves that a finite linear identity between indicator functions of integral open
cones gives the same identity between their rational functions, at every multiplicative
character that avoids the poles, `MacdonaldFlow.Wall.OpenCone.eval_identity`. No convergence is
needed. The wall restrictions of the lattice sum in `MacdonaldCrossingWall`,
`MacdonaldJointWall`, `MacdonaldDiagonalWall` and `MacdonaldRouteWall` are proved by comparing
open cones and then applying this result.

**Objects.** Fix a finite set E of ray labels, an additive commutative group M (the lattice)
and a field K. An additive map D : (E → ℕ) → M sends a vector of nonnegative integer amounts
to a lattice point. Write δ_e for the unit vector at e ∈ E. For a label e, an amount vector a,
a set S ⊆ E and a point m ∈ M:

* ρ_e := D(δ_e) is the ray of e (`MacdonaldFlow.Wall.OpenCone.ray D e`);
* supp a := {e : a_e ≠ 0} is the support of a (`MacdonaldFlow.Wall.OpenCone.live a`);
* m lies in the open cone C°_S of S (`MacdonaldFlow.Wall.OpenCone.Member D S m`) if m = D a for
  some a with supp a = S, so that m has a positive integer coordinate on each ray of S;
* 𝟙_S : M → K is the indicator function of C°_S (`MacdonaldFlow.Wall.OpenCone.cell D S`);
* S is independent (`MacdonaldFlow.Wall.OpenCone.Independent D S`) if D is injective on the
  amount vectors supported in S, so each point of C°_S has unique integer coordinates;
* τ_m is the translation f ↦ (x ↦ f(x − m)) of functions M → K
  (`MacdonaldFlow.Wall.OpenCone.shift m`).

A character is a map χ : M → K with χ(a + b) = χ(a) χ(b). Formally, the sum of χ over the open
cone of an independent set S is ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)).

**Main results.**

* `MacdonaldFlow.Wall.OpenCone.exists_evaluator`: for a multiplicative χ and a set T ⊆ E with
  χ(ρ_e) ≠ 1 for e ∈ T, there is a K-linear functional L on the functions M → K with
  L(τ_m 𝟙_S) = χ(m) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)) for every independent S ⊆ T and every m ∈ M.
* `MacdonaldFlow.Wall.OpenCone.eval_identity`: if χ(0) = 1, χ is multiplicative, χ(ρ_e) ≠ 1 for
  every e, and ∑_{S ∈ A} f(S) 𝟙_S = ∑_{S ∈ B} g(S) 𝟙_S pointwise for finite families A and B of
  independent sets, then the same weighted sums of the products ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e))
  are equal.

**Proof.** For e ∈ S and S independent, 𝟙_S − τ_{ρ_e} 𝟙_S = τ_{ρ_e} 𝟙_{S ∖ {e}} (`cell_sub`).
Starting from a functional that evaluates point masses at χ (`point_eval`), induction over the
labels constructs L.

**Sources.** The open faces with positive integer amounts are those of §1 of the note *The
kernel on each open face of a route triangulation*, `bdd_route_faces.md`, on the unpushed branch
`codex/bdd-circular-lattice` (commit `6a0db2d`). On this branch the subsection "One integral
triangulation" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean result.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace OpenCone

variable {E M K : Type} [DecidableEq E] [Fintype E] [AddCommGroup M] [Field K]

/-- The support supp a of an amount vector a : E → ℕ, the set of labels with a nonzero amount. -/
def live (a : E → ℕ) := univ.filter fun e => a e ≠ 0

omit [DecidableEq E] in
/-- A label lies in the support of a exactly when its amount is nonzero. -/
@[simp] theorem mem_live {a : E → ℕ} {e : E} : e ∈ live a ↔ a e ≠ 0 := by
  simp [live]

/-- Adding one unit of amount at e adds e to the support. -/
theorem live_add (a : E → ℕ) (e : E) :
    live (a + Pi.single e 1) = insert e (live a) := by
  ext i
  by_cases h : i = e
  · subst i
    simp
  · simp [h, Pi.single_eq_of_ne]

/-- The ray ρ_e := D(δ_e) of the label e, the image under D of the unit vector δ_e at e. -/
def ray (D : (E → ℕ) →+ M) (e : E) : M := D (Pi.single e 1)

/-- The rays of S are independent for D if D is injective on the amount vectors supported in S.
Then every point of the cone of S has unique integer coordinates. -/
def Independent (D : (E → ℕ) →+ M) (S : Finset E) : Prop :=
  ∀ a b, live a ⊆ S → live b ⊆ S → D a = D b → a = b

/-- The point m lies in the open cone of S: m = D a for an amount vector a whose support is exactly
S, so every ray of S has a positive integer amount and no other ray is used. -/
def Member (D : (E → ℕ) →+ M) (S : Finset E) (m : M) : Prop :=
  ∃ a, live a = S ∧ D a = m

open Classical in
/-- The indicator function M → K of the open cone of S, equal to 1 at its points and 0
elsewhere. -/
def cell (D : (E → ℕ) →+ M) (S : Finset E) : M → K :=
  fun m => if Member D S m then 1 else 0

omit [DecidableEq E] in
/-- The open cone of the empty set is the origin. -/
theorem member_empty (D : (E → ℕ) →+ M) (m : M) :
    Member D ∅ m ↔ m = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hz : a = 0 := by
      ext i
      by_contra h
      have hi : i ∈ live a := mem_live.mpr h
      simp [ha] at hi
    rw [hz, map_zero]
  · rintro rfl
    exact ⟨0, by simp [live], map_zero _⟩

/-- Let e ∈ S. A point m lies in the open cone of S if and only if m − ρ_e lies in the open cone
of S or in the open cone of S ∖ {e}. The two cases correspond to an amount at e greater than
one or equal to one. -/
theorem member_step (D : (E → ℕ) →+ M) {S : Finset E} {e : E} (he : e ∈ S) (m : M) :
    Member D S m ↔ Member D S (m - ray D e) ∨ Member D (S.erase e) (m - ray D e) := by
  have step (a : E → ℕ) : D (a + Pi.single e 1) = m ↔ D a = m - ray D e := by
    rw [map_add, eq_sub_iff_add_eq, ray]
  constructor
  · rintro ⟨a, ha, hm⟩
    have hi : a e ≠ 0 := mem_live.mp (ha.symm ▸ he)
    let b := a - Pi.single e 1
    have hb : b + Pi.single e 1 = a := by
      ext i
      by_cases hh : i = e
      · subst i
        simp [b, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [b, hh]
    have hd := (step b).mp (by rw [hb, hm])
    have hs : insert e (live b) = S := by rw [← live_add, hb, ha]
    by_cases h : e ∈ live b
    · exact Or.inl ⟨b, by rwa [insert_eq_of_mem h] at hs, hd⟩
    · exact Or.inr ⟨b, by rw [← hs, erase_insert h], hd⟩
  · rintro (⟨a, ha, hm⟩ | ⟨a, ha, hm⟩)
    · exact ⟨a + Pi.single e 1, by rw [live_add, ha, insert_eq_of_mem he], (step a).mpr hm⟩
    · exact ⟨a + Pi.single e 1, by rw [live_add, ha, insert_erase he], (step a).mpr hm⟩

/-- The K-linear translation of functions M → K by m, sending f to x ↦ f (x − m). -/
def shift (m : M) : (M → K) →ₗ[K] (M → K) where
  toFun f := fun t => f (t - m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation by n followed by translation by m is translation by m + n. -/
theorem shift_add (m n : M) (f : M → K) :
    shift m (shift n f) = shift (m+n) f := by
  funext t
  change f (t - m - n) = f (t - (m+n))
  rw [sub_add_eq_sub_sub]

/-- Let e ∈ S and let the rays of S be independent. Then 𝟙_S − τ_{ρ_e} 𝟙_S = τ_{ρ_e} 𝟙_{S ∖ {e}},
where 𝟙_S is the indicator of the open cone of S and τ_m is translation by m. Independence makes
the two cases of `member_step` exclusive. After evaluation at a character χ this relates the
values at S and at S ∖ {e} by the factor χ(ρ_e)/(1 − χ(ρ_e)). -/
theorem cell_sub (D : (E → ℕ) →+ M) {S : Finset E} {e : E} (he : e ∈ S)
    (hi : Independent D S) :
    cell D S - shift (ray D e) (cell D S) =
      shift (ray D e) (cell D (S.erase e) : M → K) := by
  classical
  funext m
  have hdis : ¬ (Member D S (m - ray D e) ∧ Member D (S.erase e) (m - ray D e)) := by
    rintro ⟨⟨a, ha, hma⟩, b, hb, hmb⟩
    have eq := hi a b (by rw [ha]) (by rw [hb]; exact erase_subset _ _) (hma.trans hmb.symm)
    rw [eq, hb] at ha
    exact notMem_erase e S (ha.symm ▸ he)
  change (cell D S m : K) - cell D S (m - ray D e) = cell D (S.erase e) (m - ray D e)
  unfold cell
  rw [member_step D he m]
  by_cases ha : Member D S (m - ray D e)
  · have hb : ¬ Member D (S.erase e) (m - ray D e) := fun hb => hdis ⟨ha,hb⟩
    simp [ha, hb]
  · simp [ha]

omit [DecidableEq E] in
/-- For any function χ : M → K there is a K-linear functional L on the functions M → K that sends
the point mass at each m to χ(m). It extends evaluation on finitely supported functions, and
its values on other functions are not specified. -/
theorem point_eval (D : (E → ℕ) →+ M) (χ : M → K) :
    ∃ L : (M → K) →ₗ[K] K, ∀ m, L (shift m (cell D ∅)) = χ m := by
  classical
  let f : (M →₀ K) →ₗ[K] M → K := Finsupp.lcoeFun
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Finsupp.ext (congrFun h)))
  refine ⟨(Finsupp.linearCombination K χ).comp g, fun m => ?_⟩
  have hv : shift m (cell D ∅) = f (Finsupp.single m 1) := by
    ext t
    change cell D ∅ (t-m) = Finsupp.single m (1 : K) t
    simp [cell, member_empty, sub_eq_zero, Finsupp.single_apply, eq_comm]
  rw [hv, LinearMap.comp_apply, ← LinearMap.comp_apply g f, hg, LinearMap.id_apply,
    Finsupp.linearCombination_single, one_smul]

/-- Let χ be multiplicative and let T ⊆ E be a set of labels with χ(ρ_e) ≠ 1 for e ∈ T. Then
there is a K-linear functional L on the functions M → K such that for every independent S ⊆ T
and every m ∈ M, L(τ_m 𝟙_S) = χ(m) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)). The proof is induction on T,
starting from `point_eval`. At each new label e the functional is replaced by
(1 − χ(ρ_e))⁻¹ (L − L ∘ τ_{ρ_e}), and `cell_sub` evaluates it. -/
theorem exists_evaluator (D : (E → ℕ) →+ M) (χ : M → K)
    (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (T : Finset E) (hne : ∀ e ∈ T, χ (ray D e) ≠ 1) :
    ∃ L : (M → K) →ₗ[K] K, ∀ S ⊆ T, Independent D S → ∀ m,
      L (shift m (cell D S)) = χ m * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨L, hL⟩ := point_eval D χ
    refine ⟨L, fun S hS _ m => ?_⟩
    rw [subset_empty.mp hS, prod_empty, mul_one, hL]
  | @insert e T he ih =>
    obtain ⟨L, hL⟩ := ih fun r hr => hne r (mem_insert_of_mem hr)
    let v := ray D e
    have hn : 1 - χ v ≠ 0 := sub_ne_zero.mpr (hne e (mem_insert_self e T)).symm
    let L' : (M → K) →ₗ[K] K := (1 - χ v)⁻¹ • (L - L.comp (shift v))
    have hval (S : Finset E) (m : M) :
        L' (shift m (cell D S)) =
          (1 - χ v)⁻¹ * (L (shift m (cell D S)) - L (shift (m+v) (cell D S))) := by
      simp [L', shift_add, add_comm v]
    refine ⟨L', fun S hS hi m => ?_⟩
    rw [hval]
    by_cases h : e ∈ S
    · have hs : S.erase e ⊆ T := by
        intro i hi'
        exact (mem_insert.mp (hS (mem_erase.mp hi').2)).resolve_left (mem_erase.mp hi').1
      have hind : Independent D (S.erase e) :=
        fun a b ha hb => hi a b (ha.trans (erase_subset _ _)) (hb.trans (erase_subset _ _))
      rw [← map_sub, ← shift_add, ← map_sub, cell_sub D h hi, shift_add, hL _ hs hind,
        hmul, ← prod_erase_mul S _ h]
      change (1 - χ v)⁻¹ * (χ m * χ v * _) = χ m * (_ * (χ v / (1 - χ v)))
      rw [div_eq_mul_inv]
      simp only [div_eq_mul_inv]
      ac_rfl
    · have hs : S ⊆ T := by
        intro i hi'
        exact (mem_insert.mp (hS hi')).resolve_left (fun h' => h (h' ▸ hi'))
      rw [hL S hs hi, hL S hs hi, hmul]
      field_simp

/-- Evaluation of an identity of open cones. Let χ be a character with χ(0) = 1 and
χ(ρ_e) ≠ 1 for every label e. Let A and B be finite families of independent sets with weights
f and g, and assume ∑_{S ∈ A} f(S) 𝟙_S(m) = ∑_{S ∈ B} g(S) 𝟙_S(m) for every m ∈ M. Then

  ∑_{S ∈ A} f(S) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)) = ∑_{S ∈ B} g(S) ∏_{e ∈ S} χ(ρ_e)/(1 − χ(ρ_e)).

The proof applies the functional of `exists_evaluator` to both sides. No convergence is
used. -/
theorem eval_identity (D : (E → ℕ) →+ M) (χ : M → K) (hzero : χ 0 = 1)
    (hmul : ∀ a b, χ (a+b) = χ a * χ b)
    (hne : ∀ e, χ (ray D e) ≠ 1)
    (A B : Finset (Finset E)) (f g : Finset E → K)
    (hA : ∀ S ∈ A, Independent D S) (hB : ∀ S ∈ B, Independent D S)
    (he : ∀ m, ∑ S ∈ A, f S * cell D S m = ∑ S ∈ B, g S * cell D S m) :
    ∑ S ∈ A, f S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) =
    ∑ S ∈ B, g S * ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
  obtain ⟨L, hL⟩ := exists_evaluator D χ hmul univ fun e _ => hne e
  have ev (S : Finset E) (hi : Independent D S) :
      L (cell D S) = ∏ e ∈ S, χ (ray D e) / (1 - χ (ray D e)) := by
    have h0 : shift (0 : M) (cell D S : M → K) = cell D S := by
      ext m
      change cell D S (m-0) = (cell D S m : K)
      rw [sub_zero]
    simpa only [h0, hzero, one_mul] using hL S (subset_univ _) hi 0
  have h : ∑ S ∈ A, f S • (cell D S : M → K) = ∑ S ∈ B, g S • (cell D S : M → K) := by
    ext m
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul] using he m
  have eq := congrArg L h
  simp only [map_sum, map_smul, smul_eq_mul] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · exact sum_congr rfl fun S hS => by rw [ev S (hA S hS)]
  · exact sum_congr rfl fun S hS => by rw [ev S (hB S hS)]

end OpenCone

end MacdonaldFlow.Wall
