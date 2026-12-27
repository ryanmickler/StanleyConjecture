import StanleyConj.HookRibbonConnectedExchange

/-!
# Connectivity at fixed label over any prescribed sites

This proves Theorem 1 of GPT Astra 6.3, *Connectivity for a fixed matching in
the hook degeneration*, unpublished `bdd_circular_subwords.md` at `52e4bc7`, and
the fixed-label assertion of §4, Lemma 5 of *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `d4c3a3e`. The
proof applies to any two members of `supports p a b`, in particular for both
ordinary and residual ranks. It uses one member as the witness for the joined
words. It does not decide which labels are available.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Finset Relation

variable {p n a b : ℕ}

/-- Two members of the fixed-label family are adjacent if they are distinct
and share all but one site. Both must contain the prescribed sites `P`. -/
def LabelAdj (a b : ℕ) (P : Finset (LSite p)) (l : List (ℕ × ℕ))
    (S T : Finset (LSite p)) : Prop :=
  S ∈ supports p a b ∧ T ∈ supports p a b ∧ label S = l ∧ label T = l ∧
    S ≠ T ∧ P ⊆ S ∧ P ⊆ T ∧ (S ∩ T).card + 1 = T.card

variable {P S T : Finset (LSite (n+1))} {J : JoinedWords n n}

/-- In positive size, every nonempty fixed-label family over `P` has a pair
of joined words whose solutions encode exactly its members, each uniquely. -/
theorem exists_correspondence (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S) :
    ∃ J : JoinedWords n n, ∀ q, J.Solution q ↔
      ∃! T, P ⊆ T ∧ T ∈ supports (n+1) a b ∧ label T = label S ∧ pair P (contactAt T) = q := by
  obtain ⟨J, h₀⟩ := JoinedWords.exists_fitting (pair P (contactAt S))
  refine ⟨J, fun q => ?_⟩
  rw [solution_iff_support hs hp h₀]
  constructor
  · rintro ⟨T, ht, h⟩
    refine ⟨T, ⟨ht,h⟩, ?_⟩
    rintro U ⟨hu, _, _, e⟩
    exact pair_inj hu ht (e.trans h.2.2.symm)
  · exact ExistsUnique.exists

/-- Lift a chain of flag exchanges to a chain of site exchanges with the
same endpoints. Each intermediate solution recovers an actual support
of the witness label and includes all prescribed sites. -/
theorem lift_path (hs : S ∈ supports (n+1) a b) (hp : P ⊆ S)
    (h₀ : J.Fits (pair P (contactAt S))) (ht : T ∈ supports (n+1) a b) (hq : P ⊆ T)
    (hl : label T = label S)
    (path : ReflTransGen J.Step (pair P (contactAt S)) (pair P (contactAt T))) :
    ReflTransGen (LabelAdj a b P (label S)) S T := by
  have lift : ∀ q, ReflTransGen J.Step (pair P (contactAt S)) q →
      ∀ U, U ∈ supports (n+1) a b → P ⊆ U → label U = label S → pair P (contactAt U) = q →
        ReflTransGen (LabelAdj a b P (label S)) S U := by
    intro q h
    induction h with
    | refl =>
      intro U _ hu _ e
      rw [pair_inj hu hp e]
    | @tail q r _ step ih =>
      intro U hu hpu hlu e
      obtain ⟨V, hpv, hv, hlv, f⟩ := (solution_iff_support hs hp h₀).mp step.1
      have ex := step.2.2
      rw [← f, ← e] at ex
      have hc := (mem_supports.mp hv).1.trans (mem_supports.mp hu).1.symm
      obtain ⟨ne, card⟩ := pair_exchange hpv hc ex
      exact (ih V hv hpv hlv f).tail ⟨hv, hu, hlv, hlu, ne, hpv, hpu, card⟩
  exact lift _ path T ht hq hl rfl

/-- **Theorem 1** of the subwords note and the fixed-label part of
**Lemma 5** of the residual note cited above. For any two largest supports
of the same label over `P`, a chain of single-site exchanges preserves the
label and `P` throughout. The hypotheses include no rank sum restriction,
so this applies both to `p = a+b+1` and to `p = a+b`, including zero sizes. -/
theorem fixed_label_connected {P S T : Finset (LSite p)} {l : List (ℕ × ℕ)}
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (hp : P ⊆ S) (hq : P ⊆ T) (hls : label S = l) (hlt : label T = l) :
    ReflTransGen (LabelAdj a b P l) S T := by
  subst l
  cases p with
  | zero =>
    have he : S = T := by
      ext z
      exact Fin.elim0 z.src
    rw [he]
  | succ n =>
    obtain ⟨J, h₀⟩ := JoinedWords.exists_fitting (pair P (contactAt S))
    have h₁ := witness_solution hs hp h₀
    have h₂ : J.Solution (pair P (contactAt T)) :=
      (solution_iff_support hs hp h₀).mpr ⟨T, hq, ht, hlt, rfl⟩
    exact lift_path hs hp h₀ ht hq hlt (JoinedWords.connected h₁ h₂)

end SymFun.HookRibbon.Circular.Connected
