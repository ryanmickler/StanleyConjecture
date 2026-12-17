import StanleyConj.UnionMacTorRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exactness of taking a character space

The Koszul terms are usually infinite-dimensional. We require that every
vector be a finite sum of weight vectors and use finite dimensionality only
on the individual weight spaces. This works for an arbitrary group with
the specified distinct characters.
-/

open Module LinearMap

noncomputable section
namespace UnionCorr.ConeTor

variable {S Λ V U W : Type} [Group S] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- A family of pairwise distinct characters, indexed by the weights. -/
structure Characters (S Λ : Type) [Group S] where
  val : Λ → S →* ℂ
  inj : Function.Injective val

namespace Characters
variable (c : Characters S Λ) {a : Action S V} {b : Action S U} {d : Action S W}

/-- The simultaneous eigenspace of weight γ. -/
def space (a : Action S V) (γ : Λ) : Submodule ℂ V where
  carrier := {x | ∀ s, a.op s x = c.val γ s • x}
  zero_mem' s := by simp
  add_mem' hx hy s := by rw [map_add, hx s, hy s, smul_add]
  smul_mem' r x hx s := by rw [map_smul, hx s, smul_comm]

/-- Dimension of a single weight space. -/
def mult (a : Action S V) (γ : Λ) := finrank ℂ (c.space a γ)

/-- Every vector is a sum of finitely many weight vectors. -/
def Splits (a : Action S V) : Prop :=
  ∀ x, ∃ (s : Finset Λ) (v : Λ → V), (∀ i ∈ s, v i ∈ c.space a i) ∧ ∑ i ∈ s, v i = x

/-- Equivariant maps induce maps of each weight space. -/
def onWeight (f : V →ₗ[ℂ] U) (h : Intertwines a b f) (γ : Λ) :
    c.space a γ →ₗ[ℂ] c.space b γ :=
  f.restrict fun x hx s => by rw [h, hx s, map_smul]

/-- A finite relation between distinct weight spaces is zero in every weight.
Apply an operator minus one of its eigenvalues to remove a summand. -/
theorem independent (s : Finset Λ) (v : Λ → V) (hv : ∀ i ∈ s, v i ∈ c.space a i)
    (h : ∑ i ∈ s, v i = 0) {i : Λ} (hi : i ∈ s) : v i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases he : ∀ j ∈ s, j = i
    · rwa [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (hji (he j hj)).elim)] at h
    push Not at he
    obtain ⟨j, hj, hji⟩ := he
    obtain ⟨g, hg⟩ : ∃ g, c.val i g ≠ c.val j g := by
      by_contra! h'
      exact hji (c.inj (MonoidHom.ext h').symm)
    let u := fun k => (c.val k g - c.val j g) • v k
    have hu : ∑ k ∈ s, u k = 0 := by
      calc
        _ = ∑ k ∈ s, (a.op g (v k) - c.val j g • v k) :=
          Finset.sum_congr rfl fun k hk => by rw [hv k hk g, ← sub_smul]
        _ = 0 := by rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, h]; simp
    have hz : ∑ k ∈ s.erase j, u k = 0 := by
      rw [← Finset.sum_erase_add _ _ hj, show u j = 0 by simp [u], add_zero] at hu
      exact hu
    have hh := ih _ (Finset.erase_ssubset hj) u
      (fun k hk => (c.space a k).smul_mem _ (hv k (Finset.mem_of_mem_erase hk)))
      hz (Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩)
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hg)

/-- If a finite sum has weight γ, its other weight components vanish. -/
theorem single_weight (s : Finset Λ) (v : Λ → V) (hv : ∀ i ∈ s, v i ∈ c.space a i)
    {γ : Λ} (h : (∑ i ∈ s, v i) ∈ c.space a γ) (i : Λ) (hi : i ∈ s) (hne : i ≠ γ) :
    v i = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, c.val i g ≠ c.val γ g := by
    by_contra! e
    exact hne (c.inj (MonoidHom.ext e))
  have hzero : ∑ k ∈ s, (c.val k g - c.val γ g) • v k = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero, ← h g, map_sum]
    exact Finset.sum_congr rfl fun k hk => (hv k hk g).symm
  exact (smul_eq_zero.mp (c.independent s _ (fun k hk => (c.space a k).smul_mem _ (hv k hk))
    hzero hi)).resolve_left (sub_ne_zero.mpr hg)

/-- A surjective intertwiner with split source is onto in each weight. -/
theorem onto (f : V →ₗ[ℂ] U) (h : Intertwines a b f) (hs : c.Splits a)
    (hf : Function.Surjective f) (γ : Λ) : Function.Surjective (c.onWeight f h γ) := by
  classical
  intro y
  obtain ⟨x, hx⟩ := hf y
  obtain ⟨s, v, hv, rfl⟩ := hs x
  rw [map_sum] at hx
  have he : ∀ i ∈ s, f (v i) ∈ c.space b i :=
    fun i hi => (c.onWeight f h i ⟨_, hv i hi⟩).property
  have hz := c.single_weight s _ he (hx.symm ▸ y.property : (∑ i ∈ s, f (v i)) ∈ c.space b γ)
  by_cases hγ : γ ∈ s
  · rw [Finset.sum_eq_single_of_mem γ hγ hz] at hx
    exact ⟨⟨_, hv γ hγ⟩, Subtype.ext hx⟩
  · rw [Finset.sum_eq_zero (fun i hi => hz i hi (by rintro rfl; contradiction))] at hx
    exact ⟨0, by rw [map_zero]; exact Subtype.ext hx⟩

/-- Equivariant quotients of split modules are split. -/
theorem split_image (f : V →ₗ[ℂ] U) (h : Intertwines a b f) (hs : c.Splits a)
    (hf : Function.Surjective f) : c.Splits b := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨s, v, hv, rfl⟩ := hs x
  exact ⟨s, f ∘ v, fun i hi => (c.onWeight f h i ⟨_, hv i hi⟩).property, (map_sum f v s).symm⟩

/-- In an equivariant exact sequence, a split middle term gives a split kernel. -/
theorem split_kernel (i : V →ₗ[ℂ] U) (p : U →ₗ[ℂ] W) (hi : Function.Injective i)
    (he : i.range = p.ker) (ei : Intertwines a b i) (ep : Intertwines b d p)
    (hs : c.Splits b) : c.Splits a := by
  classical
  intro x
  obtain ⟨s, v, hv, hsum⟩ := hs (i x)
  have hz : ∑ k ∈ s, p (v k) = 0 := by
    rw [← map_sum, hsum]
    exact he.le (show i x ∈ i.range from ⟨x, rfl⟩)
  have hpiece {k} (hk : k ∈ s) := c.independent s (fun k => p (v k))
    (fun k hk => (c.onWeight p ep k ⟨_, hv k hk⟩).property) hz hk
  have hl (k) (hk : k ∈ s) : ∃ z, i z = v k :=
    he.ge (show v k ∈ p.ker from hpiece hk)
  choose! z hz' using hl
  refine ⟨s, z, fun k hk g => hi ?_, hi ?_⟩
  · rw [← ei, hz' k hk, map_smul, hz' k hk, hv k hk g]
  · rw [map_sum, Finset.sum_congr rfl hz', hsum]

/-- An injective intertwiner into a module with finite weight spaces gives
finite weight spaces on its source. -/
theorem finite_sub (i : V →ₗ[ℂ] U) (ei : Intertwines a b i) (hi : Function.Injective i)
    (γ : Λ) [Module.Finite ℂ (c.space b γ)] : Module.Finite ℂ (c.space a γ) :=
  Module.Finite.of_injective (c.onWeight i ei γ) fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

/-- Weight multiplicities add in a short exact sequence whose middle term
is split and has finite-dimensional weight spaces. -/
theorem mult_exact (i : V →ₗ[ℂ] U) (p : U →ₗ[ℂ] W) (hi : Function.Injective i)
    (he : i.range = p.ker) (hp : Function.Surjective p)
    (ei : Intertwines a b i) (ep : Intertwines b d p) (hs : c.Splits b)
    (γ : Λ) [Module.Finite ℂ (c.space b γ)] :
    c.mult b γ = c.mult a γ + c.mult d γ := by
  let j := c.onWeight i ei γ
  let q := c.onWeight p ep γ
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have hq := c.onto p ep hs hp γ
  have hjq : j.range = q.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (show p (i x) = 0 from he.le ⟨x, rfl⟩)
    · intro hy
      obtain ⟨x, hx⟩ := he.ge (show y.val ∈ p.ker from congrArg Subtype.val (mem_ker.mp hy))
      have hw : x ∈ c.space a γ := by
        intro s
        apply hi
        rw [← ei, hx, map_smul, hx, y.property s]
      exact ⟨⟨x, hw⟩, Subtype.ext hx⟩
  have h := q.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hq, finrank_top, ← hjq, finrank_range_of_inj hj, add_comm] at h
  exact h.symm

/-- A single character contributes one in its own weight and zero elsewhere. -/
theorem mult_line [DecidableEq Λ] (δ γ : Λ) :
    c.mult (Action.line (c.val δ)) γ = if γ = δ then 1 else 0 := by
  unfold mult
  split
  · subst γ
    have he : c.space (Action.line (c.val δ)) δ = ⊤ := by
      apply top_unique
      intro x _ g
      rfl
    rw [he, finrank_top, finrank_self]
  · rename_i h
    have he : c.space (Action.line (c.val δ)) γ = ⊥ := by
      apply bot_unique
      intro x hx
      by_contra hn
      apply h
      apply c.inj
      exact MonoidHom.ext fun g => mul_right_cancel₀ hn (hx g).symm
    rw [he, finrank_bot]

/-- Class of a weight line when the character is regular. The value outside
the regular characters is immaterial because such a weight has multiplicity
zero in any algebraic representation. -/
def lineClass (R : Subalgebra ℂ (S → ℂ)) (γ : Λ) : RepRing R := by
  classical
  exact if h : Algebraic R (Action.line (c.val γ)) then h.cls else 0

/-- Every weight occurring in an algebraic representation defines a regular line. -/
theorem line_algebraic {R : Subalgebra ℂ (S → ℂ)} (ha : Algebraic R a)
    (γ : Λ) (h : c.mult a γ ≠ 0) : Algebraic R (Action.line (c.val γ)) := by
  have : Nontrivial (c.space a γ) := by
    by_contra! ht
    exact h (Module.finrank_zero_of_subsingleton)
  obtain ⟨v, hv⟩ := exists_ne (0 : c.space a γ)
  have hn : v.val ≠ 0 := fun e => hv (Subtype.ext e)
  apply ha.of_injective (LinearMap.toSpanSingleton ℂ V v.val)
    (fun _ _ e => smul_left_injective ℂ hn e)
  intro g t
  change a.op g (t • v.val) = (c.val γ g * t) • v.val
  rw [map_smul, v.property g, mul_comm, mul_smul]

/-- A split, finite-dimensional representation is the sum of its character
lines in the representation ring. Induct on dimension by removing a single
eigenline. This also proves finiteness of the set of occurring weights. -/
theorem cls_sum [Module.Finite ℂ V] {R : Subalgebra ℂ (S → ℂ)}
    (ha : Algebraic R a) (hs : c.Splits a) :
    (Function.support (c.mult a)).Finite ∧
    ha.cls = ∑ᶠ γ, (c.mult a γ : ℤ) • c.lineClass R γ := by
  classical
  suffices ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      (a : Action S V) (ha : Algebraic R a), finrank ℂ V = n → c.Splits a →
      (Function.support (c.mult a)).Finite ∧
      ha.cls = ∑ᶠ γ, (c.mult a γ : ℤ) • c.lineClass R γ from
    this _ a ha rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ b hr hd hb
    by_cases ht : Nontrivial M
    · obtain ⟨x, hx⟩ := exists_ne (0 : M)
      obtain ⟨s, v, hv, he⟩ := hb x
      obtain ⟨δ, hδ, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.symm ▸ hx : (∑ i ∈ s, v i) ≠ 0)
      let i := LinearMap.toSpanSingleton ℂ M (v δ)
      have hi : Function.Injective i := fun _ _ h => smul_left_injective ℂ hn h
      have ei : Intertwines (Action.line (c.val δ)) b i := by
        intro g t
        change b.op g (t • v δ) = (c.val δ g * t) • v δ
        rw [map_smul, hv δ hδ g, mul_comm, mul_smul]
      let d := b.quot i.range (by
        rintro g _ ⟨y, rfl⟩
        exact ⟨_, (ei g y).symm⟩)
      have ep : Intertwines b d i.range.mkQ := fun _ _ => rfl
      have hdim := i.range.finrank_quotient_add_finrank
      rw [finrank_range_of_inj hi, finrank_self, hd] at hdim
      have hiR := hr.of_injective i hi ei
      have hdR := hr.of_surjective _ i.range.mkQ_surjective ep
      obtain ⟨hfin, heq⟩ := ih _ (show finrank ℂ (M ⧸ i.range) < n by omega) d hdR rfl
        (c.split_image _ ep hb i.range.mkQ_surjective)
      have hm (γ) : c.mult b γ = (if γ = δ then 1 else 0) + c.mult d γ := by
        rw [c.mult_exact i _ hi i.range.ker_mkQ.symm i.range.mkQ_surjective ei ep hb, c.mult_line]
      refine ⟨(hfin.insert δ).subset ?_, ?_⟩
      · intro γ hγ
        by_cases h : γ = δ
        · exact Set.mem_insert_iff.mpr (.inl h)
        · exact Set.mem_insert_iff.mpr (.inr (by simpa [Function.mem_support, hm, h] using hγ))
      · rw [cls_exact hiR hr hdR i _ hi i.range.ker_mkQ.symm i.range.mkQ_surjective ei ep, heq]
        simp_rw [hm, Nat.cast_add, add_smul]
        rw [finsum_add_distrib]
        · congr 1
          rw [finsum_eq_single _ δ (by intro γ h; simp [h])]
          simp [lineClass, hiR]
        · exact (Set.finite_singleton δ).subset fun γ h => by
            by_contra hn
            simp [Function.mem_support, show γ ≠ δ from hn] at h
        · exact hfin.subset fun γ h => by
            by_contra hn
            simp [Function.mem_support] at hn
            simp [Function.mem_support, hn] at h
    · have := not_nontrivial_iff_subsingleton.mp ht
      have hz : hr.cls = 0 := by
        have h := cls_exact hr hr hr LinearMap.id LinearMap.id Function.injective_id
          (Subsingleton.elim _ _) Function.surjective_id (fun _ _ => rfl) (fun _ _ => rfl)
        exact (add_left_cancel (h.symm.trans (add_zero _).symm))
      have hm : c.mult b = 0 := funext fun _ => finrank_zero_of_subsingleton
      simp [hm, hz]

end Characters
end UnionCorr.ConeTor
