import StanleyConj.HookRibbonConnectedEncoding

/-!
# Largest supports as shortest pairs of subwords

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §3, Lemma 4 and §5. Use
a witness support over the prescribed contacts to specify both block
memberships and the partner permutation. Any flagging fitting these data
gives a face with the same rank bounds, so the witness minimizes the number
of crossings. This proves the shortest-path conditions without an explicit
formula for the length in terms of the label.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Finset Equiv

variable {n a b : ℕ} {P S T : Finset (LSite (n+1))} {C : Decisions}
  {J : JoinedWords n n} {q : FlagPair n n}

/-- Membership in a specified first block is equivalent to the corresponding
test at the end of the forward sweep. -/
theorem block_iff (hk : Keeps P C) (c : Bool) (D : Set (Fin (n+1+n+1))) :
    HasBlocks (n+1) D (out (trace P C c ((n+1)*(n+1)))) ↔
      ∀ x : Fin (n+1+n+1), finish (n+1) C c x.val < n+1 ↔ x ∈ D := by
  simp only [finish, ← trace_out hk c _ le_rfl]
  refine ⟨fun h => h.pos, fun h z => ?_⟩
  simpa only [Perm.inv_def, symm_apply_apply] using
    (h (out (trace P C c ((n+1)*(n+1))) z)).symm

/-- Partners in the pair of words are inputs meeting at opposite positions
in the two completed square sweeps. -/
theorem pair_partner_iff (hk : Keeps P C) (x y : Fin (n+1+n+1)) :
    partner (out (pair P C).1) (out (pair P C).2) x = y ↔
      finish (n+1) C false x.val + finish (n+1) C true y.val + 1 = 2*(n+1) := by
  rw [partner_iff]
  simp only [pair, trace_out hk _ _ le_rfl, finish]
  omega

/-- The fixed words attached to a witness test the halves and the joined
input pairing of arbitrary decisions that keep the prescribed contacts. -/
theorem fits_iff_matches (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (h₀ : J.Fits (pair P (contactAt S))) (hk : Keeps P C) :
    J.Fits (pair P C) ↔ Matches S C := by
  have hks := keeps_of_subset hp
  have left := (block_iff hks false J.D).mp h₀.blocks.1
  have right := (block_iff hks true J.E).mp h₀.blocks.2
  simp only [finish_support hs] at left right
  constructor
  · intro h
    have meet (x y : ℕ) (hx : x < 2*(n+1)) (hy : y < 2*(n+1))
        (he : finish (n+1) C false x + finish (n+1) C true y + 1 = 2*(n+1)) :
        exits S false x + exits S true y + 1 = 2*(n+1) := by
      let i : Fin (n+1+n+1) := ⟨x, by omega⟩
      let j : Fin (n+1+n+1) := ⟨y, by omega⟩
      have e := (pair_partner_iff hk i j).mpr he
      rw [h.partner_eq h₀, pair_partner_iff hks, finish_support hs, finish_support hs] at e
      exact e
    constructor
    · intro c x hx
      let i : Fin (n+1+n+1) := ⟨x, by omega⟩
      cases c
      · exact ((block_iff hk false J.D).mp h.blocks.1 i).trans (left i).symm
      · exact ((block_iff hk true J.E).mp h.blocks.2 i).trans (right i).symm
    · intro c x y hx hy he
      cases c
      · exact meet x y hx hy he
      · rw [Nat.add_comm (finish _ _ true x)] at he
        rw [Nat.add_comm (exits _ true x)]
        exact meet y x hy hx he
  · intro h
    obtain ⟨ha,hb⟩ := pair_map P C (contactAt S)
    apply h₀.of_partner (ha.trans h₀.1) (hb.trans h₀.2.1)
    · apply (block_iff hk false J.D).mpr
      intro i
      exact (h.top false _ (by omega)).trans (left i)
    · apply Perm.ext
      intro i
      let j := partner (out (pair P C).1) (out (pair P C).2) i
      have e := (pair_partner_iff hk i j).mp rfl
      rw [pair_partner_iff hks, finish_support hs, finish_support hs]
      exact h.meet false i.val j.val (by omega) (by omega) e


/-- A fitting flagging gives a set of triangular sites over the prescribed
ones, whose cardinality is bounded by that of the witness. -/
theorem sites_of_fits (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (h₀ : J.Fits (pair P (contactAt S))) (hq : J.Fits q) :
    ∃ T, P ⊆ T ∧ T.card ≤ S.card ∧ pair P (contactAt T) = q := by
  obtain ⟨C, hk, rfl⟩ := exists_pair (hq.1.trans h₀.1.symm) (hq.2.1.trans h₀.2.1.symm)
  have h := (fits_iff_matches hs hp h₀ hk).mp hq
  exact ⟨_, hk.subset, h.card_le hs, pair_sites P h hs⟩

/-- The witness is a shortest solution. Any shorter realization of the
same pairing would give a face strictly larger than the witness. -/
theorem witness_solution (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (h₀ : J.Fits (pair P (contactAt S))) : J.Solution (pair P (contactAt S)) := by
  refine JoinedWords.solution_iff_minimum.mpr ⟨h₀, fun q hq => ?_⟩
  obtain ⟨T, ht, hc, rfl⟩ := sites_of_fits hs hp h₀ hq
  have := pair_count hp
  have := pair_count ht
  omega

/-- The grid correspondence. Once one support over the prescribed sites
specifies the data, the solutions are precisely the encodings of the
largest supports over those sites with its label. -/
theorem solution_iff_support (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (h₀ : J.Fits (pair P (contactAt S))) :
    J.Solution q ↔ ∃ T, P ⊆ T ∧ T ∈ supports (n+1) a b ∧ label T = label S ∧
      pair P (contactAt T) = q := by
  have hsol := witness_solution hs hp h₀
  constructor
  · intro hq
    obtain ⟨T, ht, _, rfl⟩ := sites_of_fits hs hp h₀ hq.fits
    have eq := hq.flags_eq.trans hsol.flags_eq.symm
    have hc : T.card = S.card := by
      have := pair_count hp
      have := pair_count ht
      omega
    have h := (fits_iff_matches hs hp h₀ (keeps_of_subset ht)).mp hq.fits
    have hm := h.support_label hs (by rwa [sites_contactAt])
    rw [sites_contactAt] at hm
    exact ⟨T, ht, hm.1, hm.2, rfl⟩
  · rintro ⟨T, ht, ht', hl, rfl⟩
    have h := (fits_iff_matches hs hp h₀ (keeps_of_subset ht)).mpr
      (matches_of_label hs ht' hl)
    apply h.solution_of_le hsol
    have hc := (mem_supports.mp ht').1.trans (mem_supports.mp hs).1.symm
    have := pair_count hp
    have := pair_count ht
    omega

end SymFun.HookRibbon.Circular.Connected
