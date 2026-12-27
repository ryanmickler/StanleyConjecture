import StanleyConj.HookRibbonConnectedLift
import StanleyConj.HookRibbonConnectedCompare

/-!
# Two independent shortest paths for paired words

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §4, Proposition 5 and §5, Theorem 1. We work
solely with adjacent swaps. The two block sizes can be any positive integers. The two
increasing shuffles specify membership in the blocks. For each colour, number the pairs
by the first block's increasing order and specify the order from the opposite second
block by a permutation. The second block is read backward in both positions and letters.

`JoinedWords.exists_paths` is the word-level test in Proposition 5, retaining the cut
orders. It uses the two independent internal words directly. `JoinedWords.connected`
lifts the exchanges at the cuts to exchanges of single flags in the two original words.
No assertion here identifies these flaggings with grid supports.
-/

namespace SymFun.HookRibbon.Words

open Relation

/-- Two words with complementary block sizes. The first blocks have sizes `r + 1` and
`s + 1`, respectively. The endpoint permutations `d` and `e` are the final orders of
the two sets of pairs, numbered by their initial orders. -/
structure JoinedWords (r s : ℕ) where
  /-- Available swaps in the first word. -/
  A : List (Fin (r + 1 + s))
  /-- Available swaps in the second word. -/
  B : List (Fin (s + 1 + r))
  /-- Prescribed first-block letters for `A`. -/
  D : Set (Fin (r + 1 + s + 1))
  /-- Prescribed first-block letters for `B`. -/
  E : Set (Fin (s + 1 + r + 1))
  /-- Increasing order within the two prescribed blocks of `A`. -/
  ρ : Equiv.Perm (Fin (r + 1 + s + 1))
  /-- Increasing order within the two prescribed blocks of `B`. -/
  τ : Equiv.Perm (Fin (s + 1 + r + 1))
  /-- The first shuffle realizes its prescription. -/
  first : IsShuffle (r + 1) D ρ
  /-- The second shuffle realizes its prescription. -/
  second : IsShuffle (s + 1) E τ
  /-- Order from the second block of `B`, relative to the first block of `A`. -/
  d : Equiv.Perm (Fin (r + 1))
  /-- Order from the second block of `A`, relative to the first block of `B`. -/
  e : Equiv.Perm (Fin (s + 1))

/-- A pair of flaggings of words whose first and second blocks have complementary sizes. -/
abbrev FlagPair (r s : ℕ) :=
  List (Fin (r + 1 + s) × Bool) × List (Fin (s + 1 + r) × Bool)

variable {r s : ℕ}

/-- A single exchange of flags, either within one word or between the two words. -/
def PairExch (p q : FlagPair r s) : Prop :=
  (Exch p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Exch p.2 q.2) ∨
  (Deletes p.1 q.1 ∧ Deletes q.2 p.2) ∨ (Deletes q.1 p.1 ∧ Deletes p.2 q.2)

/-- A single exchange can be undone. -/
theorem PairExch.symm {p q : FlagPair r s} (h : PairExch p q) : PairExch q p := by
  rcases h with h | h | h | h
  · exact .inl ⟨h.1.symm, h.2.symm⟩
  · exact .inr (.inl ⟨h.1.symm, h.2.symm⟩)
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))

/-- When both block sizes coincide, the exchange is literally an exchange of flags
in the concatenation of the two original words. -/
theorem PairExch.append {p q : FlagPair r r} (h : PairExch p q) :
    Exch (p.1 ++ p.2) (q.1 ++ q.2) := by
  have cross : ∀ {a b c d : List (Fin (r + 1 + r) × Bool)}, Deletes a b → Deletes d c →
      Exch (a ++ c) (b ++ d) := by
    rintro _ _ _ _ ⟨A, i, B, rfl, rfl⟩ ⟨C, j, D, rfl, rfl⟩
    exact ⟨A, B ++ C, D, i, j, true, by simp, by simp⟩
  rcases h with ⟨⟨A, B, C, i, j, f, h₁, h₂⟩, he⟩ |
      ⟨he, ⟨A, B, C, i, j, f, h₁, h₂⟩⟩ | h | h
  · exact ⟨A, B, C ++ q.2, i, j, f, by simp [h₁, he], by simp [h₂]⟩
  · exact ⟨q.1 ++ A, B, C, i, j, f, by simp [h₁, he], by simp [h₂]⟩
  · exact cross h.1 h.2
  · exact (cross h.1 h.2).symm

namespace JoinedWords

variable (J : JoinedWords r s)

/-- Each original word attains at least one output with its prescribed membership.
The two outputs do not yet have to agree at a join. -/
def Feasible : Prop :=
  (∃ σ, Attains J.A σ ∧ HasBlocks (r + 1) J.D σ) ∧
  (∃ σ, Attains J.B σ ∧ HasBlocks (s + 1) J.E σ)

/-- Full first output at intermediate orders `u,v`. The second block uses the
relative order from the opposite end of the second path, read backward. -/
def firstOut (u : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (s + 1))) :=
  J.ρ * blockSum u (mirror (J.e⁻¹ * v))

/-- Full second output at the same intermediate orders. -/
def secondOut (u : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (s + 1))) :=
  J.τ * blockSum v (mirror (J.d⁻¹ * u))

/-- The pair `p` realizes the prescribed outputs at `u,v`, and both orders satisfy
the shortest-path condition (2). -/
def AtOrders (u : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (s + 1)))
    (p : FlagPair r s) : Prop :=
  Shortest J.d u ∧ Shortest J.e v ∧
    Realizes J.A (J.firstOut u v) p.1 ∧ Realizes J.B (J.secondOut u v) p.2

/-- A valid pair of reduced realizations at some pair of shortest-path orders. -/
def Solution (p : FlagPair r s) : Prop := ∃ u v, J.AtOrders u v p

/-- One exchange preserving the full conditions on both original words. -/
def Step (p q : FlagPair r s) : Prop := J.Solution p ∧ J.Solution q ∧ PairExch p q

variable {J} {u u' : Equiv.Perm (Fin (r + 1))} {v v' : Equiv.Perm (Fin (s + 1))}
  {p q : FlagPair r s}

/-- Any valid pair in particular gives feasibility of both block prescriptions. -/
theorem Solution.feasible (hp : J.Solution p) : J.Feasible := by
  obtain ⟨u, v, _, _, ha, hb⟩ := hp
  exact ⟨⟨_, exists_realizes.mp ⟨_, ha⟩, J.first.blocks.blockSum_mul _ _⟩,
    ⟨_, exists_realizes.mp ⟨_, hb⟩, J.second.blocks.blockSum_mul _ _⟩⟩

/-- The total number of set flags is constant. It counts the cross-block inversions
in the two shuffles and the distances of the two shortest paths. -/
theorem Solution.flags_eq (hp : J.Solution p) :
    flags p.1 + flags p.2 = inv J.ρ + inv J.τ + inv J.d + inv J.e := by
  obtain ⟨u, v, hu, hv, ⟨_, ha, h₁⟩, _, hb, h₂⟩ := hp
  rw [← h₁, ← h₂, ha, hb, firstOut, secondOut, J.first.inv_blockSum, J.second.inv_blockSum,
    inv_mirror, inv_mirror]
  unfold Shortest at hu hv
  omega

/-- At fixed intermediate orders one may test the original words independently. -/
theorem exists_atOrders_iff :
    (∃ p, J.AtOrders u v p) ↔ Shortest J.d u ∧ Shortest J.e v ∧
      Attains J.A (J.firstOut u v) ∧ Attains J.B (J.secondOut u v) := by
  constructor
  · rintro ⟨p, hu, hv, ha, hb⟩
    exact ⟨hu, hv, exists_realizes.mp ⟨_, ha⟩, exists_realizes.mp ⟨_, hb⟩⟩
  · rintro ⟨hu, hv, ha, hb⟩
    obtain ⟨L, hl⟩ := exists_realizes.mpr ha
    obtain ⟨R, hr⟩ := exists_realizes.mpr hb
    exact ⟨(L, R), hu, hv, hl, hr⟩

/-- Split both available words. Each colour has a pair of words read toward its cut,
independently of the other colour. The second word of each pair uses reversed indices. -/
theorem exists_middle_words (h : J.Feasible) :
    ∃ (U V : List (Fin r)) (X Y : List (Fin s)), ∀ u v,
      (∃ p, J.AtOrders u v p) ↔ Middle U V J.d u ∧ Middle X Y J.e v := by
  obtain ⟨⟨_, ha, hd⟩, ⟨_, hb, he⟩⟩ := h
  obtain ⟨U, Y, h₁⟩ := J.first.exists_words ha hd
  obtain ⟨X, V, h₂⟩ := J.second.exists_words hb he
  refine ⟨U, V.map Fin.rev, X, Y.map Fin.rev, ?_⟩
  intro u v
  rw [exists_atOrders_iff, firstOut, secondOut, h₁, h₂, Middle, Middle,
    attains_mirror_iff, attains_mirror_iff]
  constructor
  · rintro ⟨hu, hv, ⟨ha, hy⟩, hx, hb⟩
    exact ⟨⟨ha, hb, hu⟩, hx, hy, hv⟩
  · rintro ⟨⟨ha, hb, hu⟩, hx, hy, hv⟩
    exact ⟨hu, hv, ⟨ha, hy⟩, hx, hb⟩

/-- Proposition 5 at word level. Under separate feasibility, the two joined words
test existence of a solution by (3). More precisely, each pair of intermediate orders
is realized exactly when it occurs at the two cuts of reduced subwords. -/
theorem exists_paths (h : J.Feasible) :
    ∃ (U V : List (Fin r)) (X Y : List (Fin s)),
      ((∃ p, J.Solution p) ↔ ReducedAttains (U ++ V.reverse) J.d ∧
        ReducedAttains (X ++ Y.reverse) J.e) ∧
      ∀ u v, (∃ p, J.AtOrders u v p) ↔
        (∃ L, Realizes (U ++ V.reverse) J.d L ∧ out (L.take U.length) = u) ∧
        (∃ R, Realizes (X ++ Y.reverse) J.e R ∧ out (R.take X.length) = v) := by
  obtain ⟨U, V, X, Y, he⟩ := exists_middle_words h
  refine ⟨U, V, X, Y, ?_, ?_⟩
  · rw [← exists_middle_iff, ← exists_middle_iff]
    constructor
    · rintro ⟨p, u, v, hp⟩
      obtain ⟨hu, hv⟩ := (he u v).mp ⟨p, hp⟩
      exact ⟨⟨u, hu⟩, v, hv⟩
    · rintro ⟨⟨u, hu⟩, v, hv⟩
      obtain ⟨p, hp⟩ := (he u v).mpr ⟨hu, hv⟩
      exact ⟨p, u, v, hp⟩
  · intro u v
    rw [he, middle_iff_cut, middle_iff_cut]

/-- A chain of valid exchanges can be traversed in reverse. -/
theorem reverse_chain (h : ReflTransGen J.Step p q) : ReflTransGen J.Step q p := by
  exact ReflTransGen.mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) _ _
    (ReflTransGen.swap _ _ h)

/-- At the two fixed intermediate orders all reduced realizations are connected.
First exchange flags in the first word and then in the second. -/
theorem AtOrders.connected (hp : J.AtOrders u v p) (hq : J.AtOrders u v q) :
    ReflTransGen J.Step p q := by
  obtain ⟨hu, hv, ha, hb⟩ := hp
  obtain ⟨_, _, ha', hb'⟩ := hq
  apply ReflTransGen.trans (b := (q.1, p.2))
  · refine ReflTransGen.lift (fun L => (L, p.2)) ?_ _ _ (ha.connected ha')
    rintro L R ⟨hl, hr, he⟩
    exact ⟨⟨u, v, hu, hv, hl, hb⟩, ⟨u, v, hu, hv, hr, hb⟩, .inl ⟨he, rfl⟩⟩
  · refine ReflTransGen.lift (fun R => (q.1, R)) ?_ _ _ (hb.connected hb')
    rintro L R ⟨hl, hr, he⟩
    exact ⟨⟨u, v, hu, hv, ha', hl⟩, ⟨u, v, hu, hv, ha', hr⟩, .inr (.inl ⟨rfl, he⟩)⟩

/-- Lift opposite changes of the full inversion counts. Delete a crossing from each
of the two longer realizations. The resulting shorter realizations may differ from
the given ones, so connect within each fixed pair of outputs before and after the
single exchange across the two words. -/
theorem AtOrders.lift (hp : J.AtOrders u v p) (hq : J.AtOrders u' v' q)
    (ha : Down (J.firstOut u v) (J.firstOut u' v'))
    (hb : Down (J.secondOut u' v') (J.secondOut u v)) : ReflTransGen J.Step p q := by
  obtain ⟨A, hA, hx⟩ := ha.delete hp.2.2.1 (exists_realizes.mp ⟨_, hq.2.2.1⟩)
  obtain ⟨B, hB, hy⟩ := hb.delete hq.2.2.2 (exists_realizes.mp ⟨_, hp.2.2.2⟩)
  have hp' : J.AtOrders u v (p.1, B) := ⟨hp.1, hp.2.1, hp.2.2.1, hB⟩
  have hq' : J.AtOrders u' v' (A, q.2) := ⟨hq.1, hq.2.1, hA, hq.2.2.2⟩
  exact ((hp.connected hp').tail
    (show J.Step (p.1, B) (A, q.2) from
      ⟨⟨_, _, hp'⟩, ⟨_, _, hq'⟩, .inr (.inr (.inl ⟨hx, hy⟩))⟩)).trans (hq'.connected hq)

/-- A change of the first cut transposes one pair in the first block of `A` and
one pair in the second block of `B`. The two counts change in opposite directions. -/
theorem AtOrders.change_first (hp : J.AtOrders u v p) (hq : J.AtOrders u' v q)
    (h : Down u u' ∨ Down u' u) : ReflTransGen J.Step p q := by
  rcases h with h | h
  · exact hp.lift hq (h.left J.first _) ((h.opposite hp.1 hq.1).right J.second _)
  · exact reverse_chain (hq.lift hp (h.left J.first _) ((h.opposite hq.1 hp.1).right J.second _))

/-- A change of the second cut acts on the first block of `B` and second block of
`A`, again with opposite changes of inversion count. -/
theorem AtOrders.change_second (hp : J.AtOrders u v p) (hq : J.AtOrders u v' q)
    (h : Down v v' ∨ Down v' v) : ReflTransGen J.Step p q := by
  rcases h with h | h
  · exact reverse_chain
      (hq.lift hp ((h.opposite hp.2.1 hq.2.1).right J.first _) (h.left J.second _))
  · exact hp.lift hq ((h.opposite hq.2.1 hp.2.1).right J.first _) (h.left J.second _)

/-- Lift a chain of cut orders when every intermediate order has a realization,
each fixed order has connected realizations and adjacent orders can be connected. -/
theorem lift_chain {m : ℕ} {U V : List (Fin m)} {d x y : Equiv.Perm (Fin (m + 1))}
    (F : Equiv.Perm (Fin (m + 1)) → FlagPair r s → Prop)
    (hex : ∀ z, Middle U V d z → ∃ p, F z p)
    (same : ∀ {z p q}, F z p → F z q → ReflTransGen J.Step p q)
    (change : ∀ {z z' p q}, F z p → F z' q → (Down z z' ∨ Down z' z) →
      ReflTransGen J.Step p q)
    (h : ReflTransGen (MiddleStep U V d) x y) (hp : F x p) (hq : F y q) :
    ReflTransGen J.Step p q := by
  induction h generalizing q with
  | refl => exact same hp hq
  | tail _ he ih =>
    obtain ⟨t, ht⟩ := hex _ he.1
    exact (ih ht).trans (change ht hq he.2.2)

/-- Word-level connectivity in §5 for all positive block sizes. Any two solution pairs
are joined by exchanges of one set and one clear flag. Every intermediate pair consists
of reduced realizations of the two prescribed memberships and satisfies both shortest
path equalities. No separate feasibility or principal interval hypothesis is needed. -/
theorem connected (hp : J.Solution p) (hq : J.Solution q) : ReflTransGen J.Step p q := by
  obtain ⟨U, V, X, Y, he⟩ := exists_middle_words hp.feasible
  obtain ⟨u, v, hp⟩ := hp
  obtain ⟨u', v', hq⟩ := hq
  obtain ⟨hu, hv⟩ := (he u v).mp ⟨_, hp⟩
  obtain ⟨hu', hv'⟩ := (he u' v').mp ⟨_, hq⟩
  obtain ⟨t, ht⟩ := (he u' v).mpr ⟨hu', hv⟩
  apply ReflTransGen.trans (b := t)
  · exact lift_chain (fun z => J.AtOrders z v) (fun z hz => (he z v).mpr ⟨hz, hv⟩)
      (fun h h' => h.connected h') (fun h h' => h.change_first h') (hu.connected hu') hp ht
  · exact lift_chain (J.AtOrders u') (fun z hz => (he u' z).mpr ⟨hu', hz⟩)
      (fun h h' => h.connected h') (fun h h' => h.change_second h') (hv.connected hv') ht hq

end JoinedWords
end SymFun.HookRibbon.Words
