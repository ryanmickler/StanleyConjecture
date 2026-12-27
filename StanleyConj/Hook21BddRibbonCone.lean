import StanleyConj.Hook21BddBalance

/-!
# Balanced path sums with independent ribbon nodes

Codex, `bdd_hook_fan.md` §§3–6 and `bdd_hook_ribbons.md` §4 (`52e4bc7`,
13 December 2026). We use the same path, subdivision and sign counts as
for vertical strips. Only the map from demands to Laurent monomials
changes. The row and column nodes may be arbitrary Laurent monomials
provided the ray characters have ordinary hook labels with the
prescribed signs and no pole.

The prefix `Hook21Bdd` places this module in the family layer, because it imports the
`Hook21Bdd*` path modules. Its results hold for every hook input.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Ribbon

open SymFun StanleySmooth.MacAux Finset
open scoped Classical

local notation "β" => macQ / macT

variable {n m : ℕ}

/-- Value of a demand with first cost `t` at row and column weights `x,y`. -/
def value (x y : Fin n → QQt) (p : Demands n) (t : ℤ) : QQt :=
  demandWeight x y p * β ^ t

/-- The path numerator before reversal, at a given integral demand. -/
def numerator (x y : Fin (m+2) → QQt) (p : Demands (m+2)) : QQt :=
  value x y p (interior m p).data.T

variable {x y : Fin (m+2) → QQt} {z : Index (m+1) → Label}
  {b : Vertex (m+1) → ℚ} {F S : Finset (Index (m+1))}

/-- Restriction to one assigned piece after clearing the rays in `S`. -/
def part (x y : Fin (m+2) → QQt) (b : Vertex (m+1) → ℚ)
    (F S : Finset (Index (m+1))) (p : Demands (m+2)) : QQt :=
  if Piece b F S p then numerator x y p else 0

/-- One difference deletes precisely the points with a predecessor.
The remaining points have the same numerator because the first cost
changes by the prescribed cost of the ray. -/
theorem part_difference (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hz : ∀ i, value x y (vector i) (cost i) = (z i).character)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    {i : Index (m+1)} (hi : i ∈ F) (hn : i ∉ S) :
    difference (vector i) (z i).character (part x y b F S) =
      part x y b F (insert i S) := by
  funext p
  simp only [difference, part, piece_insert hf hi hn]
  by_cases h : Piece b F S (p - vector i)
  · obtain ⟨hp, ht⟩ := h.forward hf hi hn
    have he : numerator x y p = (z i).character * numerator x y (p - vector i) := by
      rw [← hz, numerator, numerator, value, value, value, ← ht,
        zpow_add₀ (div_ne_zero macQ_ne_zero macT_ne_zero),
        show demandWeight x y p = demandWeight x y (p - vector i) *
          demandWeight x y (vector i) by rw [← weight_add hx hy, sub_add_cancel]]
      ring
    simp [h, hp, he]
  · simp [h]

/-- Clearing all remaining directions reduces the series to its finite
set of representatives, without any lattice index restriction. -/
theorem part_total (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hz : ∀ i, value x y (vector i) (cost i) = (z i).character)
    (hne : ∀ i, 1 - (z i).character ≠ 0)
    (hf : Subdivision.Cell (project (m+1)) (objective m) F)
    (R : Finset (Index (m+1))) (hu : R ∪ S = F) (hdj : Disjoint R S) :
    HasTotal (part x y b F S) ((∑ p ∈ representatives b F, numerator x y p) /
      ∏ i ∈ R, (1 - (z i).character)) := by
  induction R using Finset.induction_on generalizing S with
  | empty =>
    rw [empty_union] at hu
    subst S
    rw [prod_empty, div_one]
    have hs : Function.support (part x y b F F) ⊆ ↑(representatives b F) := by
      intro p hp
      apply (mem_representatives b).mpr
      by_contra h
      exact hp (by simp [part, h])
    refine .finite ((representatives b F).finite_toSet.subset hs) ?_
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact sum_congr rfl fun p hp => ite_eq_left ((mem_representatives b).mp hp)
  | @insert i R hi ih =>
    obtain ⟨hn, hdj⟩ := disjoint_insert_left.mp hdj
    have hmem : i ∈ F := hu ▸ (mem_union_left S (mem_insert_self i R))
    have hr := ih (S := insert i S) (by simp [← hu]) (disjoint_insert_right.mpr ⟨hi, hdj⟩)
    apply HasTotal.clear (vector i) _ (hne i)
    rw [part_difference hx hy hz hf hmem hn, prod_insert hi,
      ← mul_div_assoc, mul_div_mul_left _ _ (hne i)]
    exact hr

/-- The generic displacement partitions the graph at any row and column
weights. Every demand on the graph has a unique assigned full cell. -/
theorem partition (hb : Subdivision.Generic (project (m+1)) b) :
    weighted x y (graphArray β) = fun p => ∑ F : Full m, part x y b F.val ∅ p := by
  funext p
  by_cases h : Balanced p ∧ total p = target (interior m p)
  · obtain ⟨F, ⟨hf, hp⟩, hu⟩ := unique_piece b h.1 h.2
    let G : Full m := ⟨F, hf, hp.full hb hf⟩
    rw [sum_eq_single G]
    · simp [weighted, graphArray, h.1, h.2, part, G, hp, numerator, value]
    · intro H _ hne
      have ha : ¬Piece b H.val ∅ p := fun hn =>
        hne (Subtype.ext (hu H.val ⟨H.property.1, hn⟩))
      exact ite_eq_right ha
    · simp
  · rw [sum_eq_zero (fun F _ => show part x y b F.val ∅ p = 0 from
      ite_eq_right (fun hp => h (Piece.graph F.property.1 hp)))]
    by_cases he : Balanced p
    · have hn : total p ≠ target (interior m p) := fun ht => h ⟨he, ht⟩
      simp [weighted, graphArray, he, hn]
    · simp [weighted, he]

/-- Equation (2) of the path calculation, with its original even-edge
product and pivot, before specializing their exponents. -/
def series (x y : Fin (m+2) → QQt) : QQt :=
  (1 - x (Fin.last _) * y 0) / edgeProduct β x y (full (m+1)) *
    (-evenProduct β x y * (β ^ (m+1) * gMacF (m+2) x y β⁻¹) +
      pivot β x y * (1 - evenProduct β x y) / (1 - pivot β x y))

/-- Each minimizing cell contributes one denominator per ray. Summing
over representatives computes the rational function for independent nodes. -/
theorem series_expansion (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (hp : 1 - pivot β x y ≠ 0) (hw : edgeProduct β x y (full (m+1)) ≠ 0)
    (hz : ∀ i, value x y (vector i) (cost i) = (z i).character)
    (hne : ∀ i, 1 - (z i).character ≠ 0)
    (hb : Subdivision.Generic (project (m+1)) b) :
    series x y = ∑ F : Full m, ∑ p ∈ representatives b F.val,
      numerator x y p / ∏ i ∈ F.val, (1 - (z i).character) := by
  symm
  apply graph_total (div_ne_zero macQ_ne_zero macT_ne_zero) beta_ne_one hi hj hx hy hxy hp hw
  rw [partition hb]
  apply HasTotal.sum
  intro F _
  rw [← sum_div]
  exact part_total hx hy hz hne F.property.1 F.val (union_empty _) (disjoint_empty_right _)

/-- When both sets of nodes are Laurent monomials, the two exponent
maps on demands evaluate the signed label lifts on any realizing cone. -/
theorem cone (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (hp : 1 - pivot β x y ≠ 0) (hw : edgeProduct β x y (full (m+1)) ≠ 0)
    (hz : ∀ i, value x y (vector i) (cost i) = (z i).character)
    (hne : ∀ i, 1 - (z i).character ≠ 0)
    (hsign : ∀ i, (z i).negative = true ↔ weight i < 0)
    (hx' : ∀ i, ∃ a b, x i = qtMono a b) (hy' : ∀ j, ∃ a b, y j = qtMono a b) :
    Nonempty (ConeSum (m+1) z (series x y)) := by
  choose a c ha using hx'
  choose d e hd using hy'
  let Q := exponent a d
  let T := exponent c e
  have hv (p : Demands (m+2)) (t : ℤ) : value x y p t = qtMono (Q p + t) (T p - t) := by
    have he : demandWeight x y p = qtMono (Q p) (T p) := by
      rw [funext ha, funext hd]
      exact weight_monomial _ _ _ _ _
    have ht : β ^ t = qtMono t (-t) := by
      rw [qtMono, div_zpow, zpow_neg, div_eq_mul_inv]
    rw [value, he, ht, qtMono_mul, sub_eq_add_neg]
  have hs (i : Index (m+1)) :
      Q (vector i) + cost i = signed Label.a (z i) ∧
      T (vector i) - cost i = signed Label.b (z i) := by
    apply qtMono_inj
    rw [← hv, hz]
    cases h : (z i).negative <;> simp [Label.character, signed, qtMono, h, Label.h, mul_comm]
  obtain ⟨b, hb⟩ := Subdivision.exists_generic (project (m+1))
  have hr (j : TermIndex b) : Piece b j.1.val j.1.val j.2.val :=
    (mem_representatives b).mp j.2.property
  unfold Piece at hr
  choose u hcut hr using hr
  refine ⟨{
    J := TermIndex b
    F := fun j => j.1.val
    full := fun j => j.1.property.2
    balance := ?_
    u := u
    bounds := fun j i _ => (hcut j).bounds i
    a := fun j => Q j.2.val + (interior m j.2.val).data.T
    b := fun j => T j.2.val - (interior m j.2.val).data.T
    liftQ := ?_
    liftT := ?_
    identity := ?_
  }⟩
  · intro j
    simpa only [hsign] using signCounts_holds m j.1
  · intro j
    rw [← price_signed (hcut j).assigned.2.1, Int.cast_add, ← (hr j).first,
      ← (hr j).evaluate (hcut j).assigned.1 Q]
    simp only [price, Fintype.linearCombination_apply, smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add, ← Int.cast_add, (hs i).1]
  · intro j
    rw [← price_signed (hcut j).assigned.2.1, Int.cast_sub, ← (hr j).first,
      ← (hr j).evaluate (hcut j).assigned.1 T]
    simp only [price, Fintype.linearCombination_apply, smul_eq_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub, ← Int.cast_sub, (hs i).2]
  · rw [series_expansion hi hj hx hy hxy hp hw hz hne hb, Fintype.sum_sigma]
    apply sum_congr rfl
    intro F _
    rw [← sum_attach]
    apply sum_congr rfl
    intro p _
    rw [numerator, hv]
    rfl

end UnionCorr.Zeta.HookFan.Lattice.Ribbon
