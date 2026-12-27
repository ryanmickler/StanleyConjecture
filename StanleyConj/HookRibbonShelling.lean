import StanleyConj.HookRibbonUniversal

/-!
# Expansions of the active factor from a shelling

Let `E` be a finite set of sites, each with a character `χ_e`. The face term of a set `S` of
sites is `∏_{e ∈ S} χ_e ∏_{e ∉ S} (1 - χ_e)`, and the face sum of a simplicial complex is the
sum of the face terms of its faces. For the Stanley–Reisner ring of the complex this sum is the
K-polynomial, the Hilbert series times `∏_e (1 - χ_e)`.

This module proves the passage from a shelling to a positive expansion, Lemma 2 of
`mixed_hook_shells.md` (Codex's notes at `6a9e64d`; the written proof is by GPT Astra 6.3
and is unpublished).

* `sum_interval`: the face terms of a Boolean interval `[A, F]` sum to
  `∏_{e ∈ A} χ_e ∏_{e ∉ F} (1 - χ_e)`.
* `IsShelling`, `existsUnique_of_mem_faces`: for an order of the facets in which the
  restriction set of each facet lies in no earlier facet, the faces are the disjoint union of
  the intervals `[R_k, F_k]`. No purity is needed.
* `sum_faces`: the face sum of a shelled complex is the sum over its facets of the interval
  terms.
* `intervalTerm_signed`: with positive characters `v_e` and negative characters `v_e⁻¹`, each
  interval term is a sign times a Laurent monomial times `∏_{e ∉ F} (1 - v_e)`.
* `isShelling_of_local`: the local criterion. If the facets all have `d` sites, the facets over
  every face are connected through ridges, and every face of `d - 2` sites is a sink over at most
  one facet, then the order is a shelling.
* `universalActiveExpansion_of_shelling`: if the active factor at the universal nodes is a signed
  Laurent monomial times the face sum of a shelled complex, with `p² + 1` sites outside each
  facet, a common sign and monomial shifts with nonnegative exponents, then
  `UniversalActiveExpansion p a` holds.

For the hook family the complex is the circular complex of ranks `a` and `b`, and the face
identity is the character identity of `bdd_hook_circular.md`, Theorem 2, combined with its
squarefree degeneration. Neither is formalized here. The theorem in this module states the
reduction for an arbitrary complex.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Face terms and Boolean intervals -/

section Ring

variable {R : Type*} [CommRing R]

/-- The face term `∏_{e ∈ S} χ_e ∏_{e ∉ S} (1 - χ_e)` of a set of sites. -/
def faceTerm (χ : E → R) (S : Finset E) : R :=
  (∏ e ∈ S, χ e) * ∏ e ∈ univ \ S, (1 - χ e)

/-- The interval term `∏_{e ∈ A} χ_e ∏_{e ∉ F} (1 - χ_e)` of a pair of sets of sites. -/
def intervalTerm (χ : E → R) (A F : Finset E) : R :=
  (∏ e ∈ A, χ e) * ∏ e ∈ univ \ F, (1 - χ e)

/-- For `A ⊆ F` and `T ⊆ F \ A`, the face term of `A ∪ T` is the interval term of `[A, F]` times
the face term of `T` inside `F \ A`. -/
theorem faceTerm_union (χ : E → R) {A F T : Finset E} (hAF : A ⊆ F) (hT : T ⊆ F \ A) :
    faceTerm χ (A ∪ T) =
      intervalTerm χ A F * ((∏ e ∈ T, χ e) * ∏ e ∈ (F \ A) \ T, (1 - χ e)) := by
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro e heA heT
    exact (Finset.mem_sdiff.mp (hT heT)).2 heA
  have hcompl : univ \ (A ∪ T) = (univ \ F) ∪ ((F \ A) \ T) := by
    ext e
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    constructor
    · intro h
      by_cases heF : e ∈ F
      · exact Or.inr ⟨⟨heF, fun h' => h (Or.inl h')⟩, fun h' => h (Or.inr h')⟩
      · exact Or.inl heF
    · rintro (h | ⟨⟨heF, heA⟩, heT⟩)
      · rintro (h' | h')
        · exact h (hAF h')
        · exact h (Finset.mem_sdiff.mp (hT h')).1
      · rintro (h' | h')
        · exact heA h'
        · exact heT h'
  have hdisj2 : Disjoint (univ \ F) ((F \ A) \ T) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he').1).1
  rw [faceTerm, intervalTerm, prod_union hdisj, hcompl, prod_union hdisj2]
  ring

/-- The face terms of the Boolean interval `[A, F]` sum to the interval term. -/
theorem sum_interval (χ : E → R) {A F : Finset E} (hAF : A ⊆ F) :
    ∑ S ∈ F.powerset.filter (A ⊆ ·), faceTerm χ S = intervalTerm χ A F := by
  have himage : F.powerset.filter (A ⊆ ·) = (F \ A).powerset.image (A ∪ ·) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hSF, hAS⟩
      refine ⟨S \ A, Finset.sdiff_subset_sdiff hSF le_rfl, ?_⟩
      exact Finset.union_sdiff_of_subset hAS
    · rintro ⟨T, hT, rfl⟩
      exact ⟨Finset.union_subset hAF (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  have hinj : Set.InjOn (A ∪ ·) ((F \ A).powerset : Set (Finset E)) := by
    intro T hT T' hT' h
    have hT1 : Disjoint A T := Finset.disjoint_of_subset_right (mem_powerset.mp hT)
      Finset.disjoint_sdiff
    have hT2 : Disjoint A T' := Finset.disjoint_of_subset_right (mem_powerset.mp hT')
      Finset.disjoint_sdiff
    have := congrArg (· \ A) h
    simp only at this
    rwa [Finset.union_sdiff_cancel_left hT1, Finset.union_sdiff_cancel_left hT2] at this
  rw [himage, sum_image hinj]
  rw [sum_congr rfl fun T hT => faceTerm_union χ hAF (mem_powerset.mp hT), ← mul_sum]
  have hsplit := Finset.prod_add (s := F \ A) (fun e => χ e) (fun e => 1 - χ e)
  simp only [add_sub_cancel, prod_const_one] at hsplit
  rw [← hsplit, mul_one]

end Ring

/-! ### Shellings -/

variable {n : ℕ}

/-- The restriction set of the facet `F_k` in the order `F`: the sites `e` of `F_k` such that
`F_k \ {e}` lies in an earlier facet. -/
def restriction (F : Fin n → Finset E) (k : Fin n) : Finset E :=
  (F k).filter fun e => ∃ j < k, (F k).erase e ⊆ F j

/-- The faces of the complex with facets `F_k`: all subsets of some `F_k`. -/
def faces (F : Fin n → Finset E) : Finset (Finset E) :=
  univ.biUnion fun k => (F k).powerset

/-- **Shelling.** The restriction set of each facet lies in no earlier facet. For a pure complex
this is equivalent to the usual definition of a shelling. It is the test of the facet order in
`check_mixed_hook_shells.py` at `6a9e64d`. -/
def IsShelling (F : Fin n → Finset E) : Prop :=
  ∀ k j : Fin n, j < k → ¬ restriction F k ⊆ F j

omit [Fintype E] in
theorem restriction_subset (F : Fin n → Finset E) (k : Fin n) : restriction F k ⊆ F k :=
  filter_subset _ _

omit [Fintype E] in
theorem mem_faces {F : Fin n → Finset E} {S : Finset E} : S ∈ faces F ↔ ∃ k, S ⊆ F k := by
  simp [faces]

omit [Fintype E] in
/-- In a shelling every face lies in exactly one interval `[R_k, F_k]`: the one of the first
facet containing it. -/
theorem existsUnique_of_mem_faces {F : Fin n → Finset E} (hF : IsShelling F) {S : Finset E}
    (hS : S ∈ faces F) : ∃! k, restriction F k ⊆ S ∧ S ⊆ F k := by
  classical
  obtain ⟨k₀, hk₀⟩ := mem_faces.mp hS
  let P : Fin n → Prop := fun k => S ⊆ F k
  have hex : ∃ k, P k := ⟨k₀, hk₀⟩
  let k := Finset.min' (univ.filter P) ⟨k₀, by simp [P, hk₀]⟩
  have hk : S ⊆ F k := by
    have := Finset.min'_mem (univ.filter P) ⟨k₀, by simp [P, hk₀]⟩
    simpa [P] using this
  have hmin : ∀ j, S ⊆ F j → k ≤ j := fun j hj =>
    Finset.min'_le _ _ (by simp [P, hj])
  refine ⟨k, ⟨?_, hk⟩, ?_⟩
  · intro e he
    by_contra heS
    obtain ⟨-, j, hjk, hj⟩ := mem_filter.mp he
    have hSj : S ⊆ F j := fun x hx => hj (mem_erase.mpr ⟨fun h => heS (h ▸ hx), hk hx⟩)
    exact absurd (hmin j hSj) (not_le.mpr hjk)
  · rintro k' ⟨hR, hS'⟩
    rcases lt_trichotomy k' k with h | h | h
    · exact absurd (hmin k' hS') (not_le.mpr h)
    · exact h
    · exact absurd (hR.trans hk) (hF k' k h)

omit [Fintype E] in
/-- The faces of a shelled complex are the disjoint union of the intervals `[R_k, F_k]`. -/
theorem faces_eq_biUnion (F : Fin n → Finset E) :
    faces F = univ.biUnion fun k => (F k).powerset.filter (restriction F k ⊆ ·) := by
  ext S
  simp only [faces, mem_biUnion, mem_univ, true_and, mem_powerset, mem_filter]
  constructor
  · rintro ⟨k₀, hk₀⟩
    classical
    let P : Fin n → Prop := fun k => S ⊆ F k
    let k := Finset.min' (univ.filter P) ⟨k₀, by simp [P, hk₀]⟩
    have hk : S ⊆ F k := by
      have := Finset.min'_mem (univ.filter P) ⟨k₀, by simp [P, hk₀]⟩
      simpa [P] using this
    have hmin : ∀ j, S ⊆ F j → k ≤ j := fun j hj =>
      Finset.min'_le _ _ (by simp [P, hj])
    refine ⟨k, hk, ?_⟩
    intro e he
    by_contra heS
    obtain ⟨-, j, hjk, hj⟩ := mem_filter.mp he
    have hSj : S ⊆ F j := fun x hx => hj (mem_erase.mpr ⟨fun h => heS (h ▸ hx), hk hx⟩)
    exact absurd (hmin j hSj) (not_le.mpr hjk)
  · rintro ⟨k, hk, -⟩
    exact ⟨k, hk⟩

/-- **The face sum of a shelled complex** is the sum over the facets of the interval terms
`∏_{e ∈ R_k} χ_e ∏_{e ∉ F_k} (1 - χ_e)`. -/
theorem sum_faces {R : Type*} [CommRing R] (χ : E → R) {F : Fin n → Finset E}
    (hF : IsShelling F) :
    ∑ S ∈ faces F, faceTerm χ S = ∑ k, intervalTerm χ (restriction F k) (F k) := by
  rw [faces_eq_biUnion, sum_biUnion]
  · exact sum_congr rfl fun k _ => sum_interval χ (restriction_subset F k)
  · intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS hS'
    simp only [mem_filter, mem_powerset] at hS hS'
    have hmem : S ∈ faces F := mem_faces.mpr ⟨k, hS.1⟩
    exact hkk' ((existsUnique_of_mem_faces hF hmem).unique ⟨hS.2, hS.1⟩ ⟨hS'.2, hS'.1⟩)

/-! ### The local criterion for a shelling

Orient each ridge shared by two facets towards the earlier facet. Over a face `S`, a facet
`F_k ⊇ S` has an exchange to an earlier facet keeping `S` exactly when its restriction set is not
contained in `S`; otherwise it is a sink over `S`. The order is a shelling when every face has
exactly one sink. The test of `mixed_hook_choices.md`, §2 (at `68c2f28`, written by GPT Astra
6.3, unpublished) reduces this to the faces two sites short of a facet, when the facets over
every face are connected through ridges containing it. The Lean proof is ours. -/

section Local

/-- An **exchange over** `S` from the facet `F_k` to an earlier facet `F_j`: both contain `S`, and
`F_k \ {x} ⊆ F_j` for a site `x` of `F_k` outside `S`. -/
def StepOver (F : Fin n → Finset E) (S : Finset E) (k j : Fin n) : Prop :=
  j < k ∧ S ⊆ F j ∧ ∃ x ∈ F k, x ∉ S ∧ (F k).erase x ⊆ F j

/-- A **sink over** `S`: a facet containing `S` whose restriction set lies in `S`. -/
def IsSinkOver (F : Fin n → Finset E) (S : Finset E) (k : Fin n) : Prop :=
  S ⊆ F k ∧ restriction F k ⊆ S

/-- Two facets are **adjacent over** `S` if they are distinct, both contain `S` and their
intersection has one site fewer than the second. -/
def AdjOver (F : Fin n → Finset E) (S : Finset E) (j k : Fin n) : Prop :=
  j ≠ k ∧ S ⊆ F j ∧ S ⊆ F k ∧ (F j ∩ F k).card + 1 = (F k).card

variable {F : Fin n → Finset E}

omit [Fintype E] in
/-- An exchange goes to an earlier facet. -/
theorem StepOver.lt {S : Finset E} {k j : Fin n} (h : StepOver F S k j) : j < k := h.1

omit [Fintype E] in
/-- The target of an exchange over `S` contains `S`. -/
theorem StepOver.subset {S : Finset E} {k j : Fin n} (h : StepOver F S k j) : S ⊆ F j := h.2.1

omit [Fintype E] in
/-- An exchange over a larger set is an exchange over a smaller one. -/
theorem StepOver.mono {S T : Finset E} (hST : S ⊆ T) {k j : Fin n} (h : StepOver F T k j) :
    StepOver F S k j := by
  obtain ⟨hjk, hT, x, hx, hxT, hsub⟩ := h
  exact ⟨hjk, hST.trans hT, x, hx, fun hxS => hxT (hST hxS), hsub⟩

omit [Fintype E] in
/-- A chain of exchanges does not increase the index. -/
theorem le_of_reflTransGen {S : Finset E} {k j : Fin n}
    (h : Relation.ReflTransGen (StepOver F S) k j) : j ≤ k := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact hstep.lt.le.trans ih

omit [Fintype E] in
/-- A sink has no exchange to an earlier facet keeping `S`. -/
theorem IsSinkOver.not_step {S : Finset E} {k j : Fin n} (hk : IsSinkOver F S k) :
    ¬ StepOver F S k j := by
  rintro ⟨hjk, -, x, hx, hxS, hsub⟩
  exact hxS (hk.2 (mem_filter.mpr ⟨hx, j, hjk, hsub⟩))

omit [Fintype E] in
/-- A facet over `S` that is not a sink has an exchange keeping `S`. -/
theorem exists_step {S : Finset E} {k : Fin n} (hS : S ⊆ F k) (hk : ¬ IsSinkOver F S k) :
    ∃ j, StepOver F S k j := by
  have hR : ¬ restriction F k ⊆ S := fun h => hk ⟨hS, h⟩
  obtain ⟨x, hxR, hxS⟩ := not_subset.mp hR
  obtain ⟨hx, j, hjk, hsub⟩ := mem_filter.mp hxR
  refine ⟨j, hjk, fun y hy => hsub (mem_erase.mpr ⟨?_, hS hy⟩), x, hx, hxS, hsub⟩
  rintro rfl
  exact hxS hy

omit [Fintype E] in
/-- Following exchanges from any facet over `S` ends at a sink over `S`. -/
theorem exists_reach {S : Finset E} (k : Fin n) (hS : S ⊆ F k) :
    ∃ s, Relation.ReflTransGen (StepOver F S) k s ∧ IsSinkOver F S s := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    by_cases hk : IsSinkOver F S k
    · exact ⟨k, .refl, hk⟩
    · obtain ⟨j, hj⟩ := exists_step hS hk
      obtain ⟨s, hs, hsink⟩ := ih j hj.lt hj.subset
      exact ⟨s, Relation.ReflTransGen.head hj hs, hsink⟩

omit [Fintype E] in
/-- Two distinct facets of size `d` that contain a set `A` of `d - 1` sites give an exchange
from the later one to the earlier one, keeping every `S ⊆ A`. -/
theorem step_of_ridge {d : ℕ} (hpure : ∀ k, (F k).card = d)
    {S A : Finset E} {i j : Fin n} (hji : j < i) (hSA : S ⊆ A) (hAi : A ⊆ F i)
    (hAj : A ⊆ F j) (hA : A.card + 1 = d) : StepOver F S i j := by
  have hcard : (F i \ A).card = 1 := by
    rw [card_sdiff_of_subset hAi, hpure]
    omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hcard
  have hzi : z ∈ F i := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
  have hzA : z ∉ A := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
  refine ⟨hji, hSA.trans hAj, z, hzi, fun hzS => hzA (hSA hzS), ?_⟩
  intro w hw
  obtain ⟨hwz, hwi⟩ := mem_erase.mp hw
  by_contra hwj
  have hwA : w ∉ A := fun h => hwj (hAj h)
  have : w ∈ F i \ A := mem_sdiff.mpr ⟨hwi, hwA⟩
  rw [hz, mem_singleton] at this
  exact hwz this

omit [Fintype E] in
/-- **Claim A.** If every face two sites short of a facet has at most one sink, then all chains
of exchanges over `S` from one facet end at the same sink. -/
theorem reach_unique {d : ℕ} (hpure : ∀ k, (F k).card = d)
    (hloc : ∀ T : Finset E, T.card + 2 = d → ∀ j k, IsSinkOver F T j → IsSinkOver F T k → j = k)
    {S : Finset E} (k : Fin n) (hS : S ⊆ F k) {s s' : Fin n}
    (hs : Relation.ReflTransGen (StepOver F S) k s) (hsink : IsSinkOver F S s)
    (hs' : Relation.ReflTransGen (StepOver F S) k s') (hsink' : IsSinkOver F S s') : s = s' := by
  induction k using WellFoundedLT.induction generalizing s s' with
  | _ k ih =>
    rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨j, hkj, hjs⟩
    · rcases Relation.ReflTransGen.cases_head hs' with rfl | ⟨j', hkj', -⟩
      · rfl
      · exact absurd hkj' hsink.not_step
    · rcases Relation.ReflTransGen.cases_head hs' with rfl | ⟨j', hkj', hjs'⟩
      · exact absurd hkj hsink'.not_step
      · obtain ⟨hjk, hSj, x, hx, hxS, hxj⟩ := hkj
        obtain ⟨hjk', hSj', y, hy, hyS, hyj'⟩ := hkj'
        have hdk := hpure k
        by_cases hxy : x = y
        · subst hxy
          have hA : ((F k).erase x).card + 1 = d := by
            rw [card_erase_of_mem hx]
            have : 0 < (F k).card := card_pos.mpr ⟨x, hx⟩
            omega
          have hSA : S ⊆ (F k).erase x := fun z hz =>
            mem_erase.mpr ⟨fun h => hxS (h ▸ hz), hS hz⟩
          rcases lt_trichotomy j j' with h | rfl | h
          · have hst : StepOver F S j' j := step_of_ridge hpure h hSA hyj' hxj hA
            exact ih j' hjk' hSj' (Relation.ReflTransGen.head hst hjs) hsink hjs' hsink'
          · exact ih j hjk hSj hjs hsink hjs' hsink'
          · have hst : StepOver F S j j' := step_of_ridge hpure h hSA hxj hyj' hA
            exact ih j hjk hSj hjs hsink (Relation.ReflTransGen.head hst hjs') hsink'
        · set T := ((F k).erase x).erase y with hTdef
          have hyx : y ∈ (F k).erase x := mem_erase.mpr ⟨fun h => hxy h.symm, hy⟩
          have hT : T.card + 2 = d := by
            have h2 : 1 < (F k).card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
            rw [hTdef, card_erase_of_mem hyx, card_erase_of_mem hx]
            omega
          have hST : S ⊆ T := fun z hz =>
            mem_erase.mpr ⟨fun h => hyS (h ▸ hz), mem_erase.mpr ⟨fun h => hxS (h ▸ hz), hS hz⟩⟩
          have hTj : T ⊆ F j := (erase_subset _ _).trans hxj
          have hTj' : T ⊆ F j' := fun z hz => by
            obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
            exact hyj' (mem_erase.mpr ⟨hzy, (mem_erase.mp hz').2⟩)
          obtain ⟨t, ht, htsink⟩ := exists_reach (S := T) j hTj
          obtain ⟨t', ht', htsink'⟩ := exists_reach (S := T) j' hTj'
          obtain rfl := hloc T hT t t' htsink htsink'
          obtain ⟨u, hu, husink⟩ := exists_reach (S := S) t (hST.trans htsink.1)
          have hmono : ∀ {a b : Fin n}, Relation.ReflTransGen (StepOver F T) a b →
              Relation.ReflTransGen (StepOver F S) a b := by
            intro a b h
            induction h with
            | refl => exact .refl
            | tail _ h' ih => exact ih.tail (StepOver.mono hST h')
          rw [ih j hjk hSj hjs hsink ((hmono ht).trans hu) husink,
            ih j' hjk' hSj' hjs' hsink' ((hmono ht').trans hu) husink]

omit [Fintype E] in
/-- **Claim B.** If moreover the facets over every face are connected by ridges, then every face
has exactly one sink. -/
theorem sink_unique {d : ℕ} (hpure : ∀ k, (F k).card = d)
    (hconn : ∀ (S : Finset E) (j k : Fin n), S ⊆ F j → S ⊆ F k →
      Relation.ReflTransGen (AdjOver F S) j k)
    (hloc : ∀ T : Finset E, T.card + 2 = d → ∀ j k, IsSinkOver F T j → IsSinkOver F T k → j = k)
    {S : Finset E} {s s' : Fin n} (hs : IsSinkOver F S s) (hs' : IsSinkOver F S s') : s = s' := by
  have key : ∀ m, Relation.ReflTransGen (AdjOver F S) s m → ∀ u,
      Relation.ReflTransGen (StepOver F S) m u → IsSinkOver F S u → u = s := by
    intro m hm
    induction hm with
    | refl => exact fun u hu husink => reach_unique hpure hloc s hs.1 hu husink .refl hs
    | @tail m m' _ hadj ih =>
      intro u hu husink
      obtain ⟨hne, hSm, hSm', hcard⟩ := hadj
      have hA : (F m ∩ F m').card + 1 = d := by rw [hcard, hpure]
      rcases lt_or_gt_of_ne hne with h | h
      · have hst : StepOver F S m' m :=
          step_of_ridge hpure h (subset_inter hSm hSm') inter_subset_right inter_subset_left hA
        obtain ⟨w, hw, hwsink⟩ := exists_reach m hSm
        rw [reach_unique hpure hloc m' hSm' hu husink (Relation.ReflTransGen.head hst hw) hwsink,
          ih w hw hwsink]
      · have hst : StepOver F S m m' :=
          step_of_ridge hpure h (subset_inter hSm hSm') inter_subset_left inter_subset_right hA
        exact ih u (Relation.ReflTransGen.head hst hu) husink
  exact (key s' (hconn S s s' hs.1 hs'.1) s' .refl hs').symm

omit [Fintype E] in
/-- **The local criterion for a shelling** (`mixed_hook_choices.md`, §2, at `68c2f28`). Let the
facets `F_k` all have `d` sites. Suppose that over every face the facets containing it are
connected through ridges containing it, and that every face of `d - 2` sites is the
restriction-bounded face of at most one facet. Then the order is a shelling. -/
theorem isShelling_of_local {d : ℕ} (hpure : ∀ k, (F k).card = d)
    (hconn : ∀ (S : Finset E) (j k : Fin n), S ⊆ F j → S ⊆ F k →
      Relation.ReflTransGen (AdjOver F S) j k)
    (hloc : ∀ T : Finset E, T.card + 2 = d → ∀ j k, IsSinkOver F T j → IsSinkOver F T k → j = k) :
    IsShelling F := by
  intro k j hjk hR
  have hk : IsSinkOver F (restriction F k) k := ⟨restriction_subset F k, subset_rfl⟩
  obtain ⟨u, hu, husink⟩ := exists_reach (S := restriction F k) j hR
  have huj := le_of_reflTransGen hu
  rw [sink_unique hpure hconn hloc husink hk] at huj
  exact absurd huj (not_le.mpr hjk)

end Local

/-! ### Signed characters -/

section Signed

variable {p : ℕ} {K : Type*} [Field K]

/-- The character of a site at the values `g`: the monomial `g^{v_e}` at a positive site and its
inverse at a negative site. -/
def signedChar (pos : E → Bool) (v : E → HookVar p →₀ ℕ) (g : HookVar p → K) (e : E) : K :=
  if pos e then mono g (v e) else (mono g (v e))⁻¹

/-- The integral exponent vector of a monomial. -/
def zexp (α : HookVar p →₀ ℕ) : HookVar p → ℤ := fun w => (α w : ℤ)

/-- The Laurent exponent of an interval term after the negative factors outside the facet are
written as `1 - v_e⁻¹ = -v_e⁻¹ (1 - v_e)`: the signed sum of the exponents on `A` minus the sum
of the negative exponents outside `F`. -/
def shift (pos : E → Bool) (v : E → HookVar p →₀ ℕ) (A F : Finset E) : HookVar p → ℤ :=
  (∑ e ∈ A, if pos e then zexp (v e) else -zexp (v e)) -
    ∑ e ∈ (univ \ F).filter (fun e => pos e = false), zexp (v e)

/-- The number of negative sites outside a facet. -/
def negOutside (pos : E → Bool) (F : Finset E) : ℕ :=
  ((univ \ F).filter fun e => pos e = false).card

omit [Fintype E] [DecidableEq E] in
theorem zmono_zexp (g : HookVar p → K) (α : HookVar p →₀ ℕ) : zmono g (zexp α) = mono g α :=
  (mono_eq_zmono g α).symm

/-- With positive and negative characters each interval term is
`(-1)^{#neg outside F} g^{shift} ∏_{e ∉ F} (1 - g^{v_e})`. -/
theorem intervalTerm_signed (pos : E → Bool) (v : E → HookVar p →₀ ℕ) {g : HookVar p → K}
    (hg : ∀ w, g w ≠ 0) (A F : Finset E) :
    intervalTerm (signedChar pos v g) A F =
      (-1) ^ negOutside pos F * zmono g (shift pos v A F) *
        ∏ e ∈ univ \ F, (1 - mono g (v e)) := by
  have hm : ∀ e, mono g (v e) ≠ 0 := fun e => mono_ne_zero hg _
  have hA : ∏ e ∈ A, signedChar pos v g e =
      zmono g (∑ e ∈ A, if pos e then zexp (v e) else -zexp (v e)) := by
    rw [zmono_sum hg]
    refine prod_congr rfl fun e _ => ?_
    unfold signedChar
    split_ifs
    · exact (zmono_zexp g _).symm
    · rw [zmono_neg, zmono_zexp]
  have hout : ∏ e ∈ univ \ F, (1 - signedChar pos v g e) =
      (-1) ^ negOutside pos F *
        zmono g (-∑ e ∈ (univ \ F).filter (fun e => pos e = false), zexp (v e)) *
          ∏ e ∈ univ \ F, (1 - mono g (v e)) := by
    rw [zmono_neg, zmono_sum hg, negOutside]
    rw [← prod_filter_mul_prod_filter_not (univ \ F) (fun e => pos e = false)]
    rw [← prod_filter_mul_prod_filter_not (s := univ \ F) (f := fun e => 1 - mono g (v e))
      (fun e => pos e = false)]
    have hneg : ∏ e ∈ (univ \ F).filter (fun e => pos e = false),
        (1 - signedChar pos v g e) =
        (-1) ^ ((univ \ F).filter fun e => pos e = false).card *
          (∏ e ∈ (univ \ F).filter (fun e => pos e = false), zmono g (zexp (v e)))⁻¹ *
          ∏ e ∈ (univ \ F).filter (fun e => pos e = false), (1 - mono g (v e)) := by
      rw [← prod_inv_distrib, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun e he => ?_
      have hpe : pos e = false := (mem_filter.mp he).2
      simp only [signedChar, hpe, Bool.false_eq_true, ↓reduceIte, zmono_zexp]
      field_simp [hm e]
      ring
    have hpos : ∏ e ∈ (univ \ F).filter (fun e => ¬ pos e = false),
        (1 - signedChar pos v g e) =
        ∏ e ∈ (univ \ F).filter (fun e => ¬ pos e = false), (1 - mono g (v e)) := by
      refine prod_congr rfl fun e he => ?_
      have hpe : pos e = true := by simpa using (mem_filter.mp he).2
      simp [signedChar, hpe]
    rw [hneg, hpos]
    ring
  rw [intervalTerm, hA, hout, shift, sub_eq_add_neg, zmono_add hg]
  ring

end Signed

/-! ### The reduction for the active factor -/

section Reduction

variable {p : ℕ}

/-- The monomial with the exponents of a vector with nonnegative entries. -/
def toExp (s : HookVar p → ℤ) : HookVar p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun w => (s w).toNat

theorem mono_toExp {K : Type*} [Field K] (g : HookVar p → K) {s : HookVar p → ℤ}
    (hs : ∀ w, 0 ≤ s w) : mono g (toExp s) = zmono g s := by
  rw [mono_eq_zmono]
  congr 1
  funext w
  simp [toExp, Int.toNat_of_nonneg (hs w)]

/-- **The interval sum of the active factor.** Under the face identity `hid` and the sign
condition `hsign`, the active factor at an admissible point is the sum over the facets of
`g^{U + shift(R_k, F_k)} ∏_{e ∉ F_k} (1 - g^{v_e})`. -/
theorem activeFactor_eq_sum_shift {a : ℕ} (pos : E → Bool) (v : E → HookVar p →₀ ℕ)
    (F : Fin n → Finset E) (hF : IsShelling F) (s : ℕ) (U : HookVar p → ℤ)
    (hsign : ∀ k, Even (s + negOutside pos (F k)))
    (hid : ∀ (K : Type) [Field K] (g : HookVar p → K), Admissible g →
      activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
        (-1) ^ s * zmono g U * ∑ S ∈ faces F, faceTerm (signedChar pos v g) S)
    (K : Type) [Field K] (g : HookVar p → K) (hA : Admissible g) :
    activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
      ∑ k, zmono g (U + shift pos v (restriction F k) (F k)) *
        ∏ e ∈ univ \ F k, (1 - mono g (v e)) := by
  have hg := hA.ne_zero
  rw [hid K g hA, sum_faces _ hF, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalTerm_signed pos v hg, zmono_add hg]
  obtain ⟨c, hc⟩ := hsign k
  have hpow : ((-1 : K) ^ s) * (-1) ^ negOutside pos (F k) = 1 := by
    rw [← pow_add, hc, ← two_mul, pow_mul]
    norm_num
  calc (-1) ^ s * zmono g U *
        ((-1) ^ negOutside pos (F k) * zmono g (shift pos v (restriction F k) (F k)) *
          ∏ e ∈ univ \ F k, (1 - mono g (v e)))
      = ((-1) ^ s * (-1) ^ negOutside pos (F k)) *
          (zmono g U * zmono g (shift pos v (restriction F k) (F k)) *
            ∏ e ∈ univ \ F k, (1 - mono g (v e))) := by ring
    _ = _ := by rw [hpow, one_mul]

/-- **Expansion from a shelling** (Lemma 2 of `mixed_hook_shells.md` at `6a9e64d`, for an
arbitrary complex). Let the sites `E` have exponents `v_e` involving `q` or `t`, positive or
negative. Let `F_0, …, F_{n-1}` be a shelling with `p² + 1` sites outside each facet. Suppose
that at every admissible choice of values the active factor at the universal nodes is
`(-1)^s g^U` times the face sum of the complex. If `s` plus the number of negative sites outside
each facet is even, and each shift `U + shift(R_k, F_k)` has nonnegative entries, then
`UniversalActiveExpansion p a` holds, with one term for each facet. -/
theorem universalActiveExpansion_of_shelling {a : ℕ} (pos : E → Bool)
    (v : E → HookVar p →₀ ℕ) (hv : ∀ e, v e HookVar.q ≠ 0 ∨ v e HookVar.t ≠ 0)
    (F : Fin n → Finset E) (hF : IsShelling F) (hcard : ∀ k, (univ \ F k).card = p ^ 2 + 1)
    (s : ℕ) (U : HookVar p → ℤ) (hsign : ∀ k, Even (s + negOutside pos (F k)))
    (hshift : ∀ k w, 0 ≤ (U + shift pos v (restriction F k) (F k)) w)
    (hid : ∀ (K : Type) [Field K] (g : HookVar p → K), Admissible g →
      activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
        (-1) ^ s * zmono g U * ∑ S ∈ faces F, faceTerm (signedChar pos v g) S) :
    UniversalActiveExpansion p a := by
  let term : Fin n → (HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ) := fun k =>
    (toExp (U + shift pos v (restriction F k) (F k)), (univ \ F k).val.map v)
  refine ⟨(univ : Finset (Fin n)).val.map term, ?_, ?_⟩
  · intro e he
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp he
    refine ⟨?_, ?_⟩
    · change Multiset.card ((univ \ F k).val.map v) = _
      rw [Multiset.card_map]
      exact hcard k
    · intro β hβ
      obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp hβ
      exact hv e
  · intro K _ g hA
    rw [activeFactor_eq_sum_shift pos v F hF s U hsign hid K g hA, hookSum, Multiset.map_map]
    change _ = ∑ k, _
    refine sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, term, Multiset.map_map]
    rw [mono_toExp g (hshift k)]
    rfl

end Reduction

end SymFun.HookRibbon.Shelling
