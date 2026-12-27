import StanleyConj.HookRibbonTours

/-!
# The restriction set and small links in the tour order

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 2, Corollary 4
and the square case of Theorem 7 (unpublished).

We prove a slightly more general version of the square argument. If two
distinct sinks exist over an interior face two sites short, then some
completion uses a site outside their union. This argument uses only the
first different exit. The boundary argument uses opposite signs and the
interiority of the positive contacts.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Shelling

variable {E Z : Type*} [DecidableEq E] {n d : ℕ}
variable {X : Finset (Finset E)} {F G T : Finset E} {x y : E}

/-- A face is interior if every ridge containing it has another completion. -/
def Interior (X : Finset (Finset E)) (T : Finset E) : Prop :=
  ∀ F ∈ X, ∀ x ∈ F, T ⊆ F.erase x → ∃ G ∈ X, G ≠ F ∧ F.erase x ⊆ G

/-- Interiority passes to larger sets by inclusion. -/
theorem Interior.mono (hi : Interior X T) (hs : T ⊆ F) : Interior X F :=
  fun G hg x hx h => hi G hg x hx (hs.trans h)

/-- A subset of codimension one omits exactly one site. -/
theorem exists_erase_eq (h : T ⊆ G) (hc : T.card + 1 = G.card) :
    ∃ y ∈ G, G.erase y = T := by
  have hc' : (G \ T).card = 1 := by rw [card_sdiff_of_subset h]; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp hc'
  obtain ⟨hyg,hyt⟩ := mem_sdiff.mp (hy ▸ mem_singleton_self y : y ∈ G \ T)
  refine ⟨y, hyg, Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    by_contra hzt
    exact hne (mem_singleton.mp (hy ▸ mem_sdiff.mpr ⟨hz,hzt⟩ : z ∈ ({y} : Finset E)))
  · exact fun z hz => mem_erase.mpr ⟨fun he => hyt (he ▸ hz), h hz⟩

/-- A ridge in a second facet of the same size gives a repair by a distinct site. -/
theorem other_repair (hne : F ≠ G) (hc : F.card = G.card) (hx : x ∈ F)
    (h : F.erase x ⊆ G) : ∃ y ∈ G, x ≠ y ∧ F.erase x = G.erase y := by
  have hp := card_pos.mpr (show F.Nonempty from ⟨x,hx⟩)
  obtain ⟨y,hy,he⟩ := exists_erase_eq h (by rw [card_erase_of_mem hx]; omega)
  refine ⟨y,hy,?_,he.symm⟩
  rintro rfl
  exact hne (by rw [← insert_erase hx, ← he, insert_erase hy])

namespace Machine

variable {M : Machine E Z} {f : Fin n → Finset E}

/-- The two repairs of a shared ridge have opposite signs. -/
def Opposite (M : Machine E Z) (X : Finset (Finset E)) : Prop :=
  ∀ F ∈ X, ∀ G ∈ X, ∀ x ∈ F, ∀ y ∈ G, x ≠ y → F.erase x = G.erase y →
    (M.Negative F x ↔ ¬ M.Negative G y)

/-- Theorem 3 of the source, in the weaker form needed for Corollary 4. -/
def PositiveInterior (M : Machine E Z) (X : Finset (Finset E)) : Prop :=
  ∀ F ∈ X, ∀ T, (∀ x ∈ F, ¬ M.Negative F x → x ∈ T) → Interior X T

/-- A completion with only positive contacts outside the face. -/
def PositiveOver (M : Machine E Z) (T F : Finset E) : Prop :=
  T ⊆ F ∧ ∀ x ∈ F, x ∉ T → ¬ M.Negative F x

/-- Among repairs with opposite signs, the positive one comes first. -/
theorem negative_of_later (lt : M.key F < M.key G)
    (he : F.erase x = G.erase y) (opp : M.Negative F x ↔ ¬ M.Negative G y) :
    M.Negative G y := by
  obtain ⟨u, hu, -⟩ := M.first_difference lt
  rcases hu with ⟨hf,hg,hp⟩ | ⟨hg,hf,hn⟩
  · have h : u = x := by
      by_contra ne
      have h : u ∈ F.erase x := mem_erase.mpr ⟨ne,hf⟩
      rw [he] at h
      exact hg (mem_erase.mp h).2
    subst u
    exact not_not.mp (hp ∘ opp.mpr)
  · have h : u = y := by
      by_contra ne
      have h : u ∈ G.erase y := mem_erase.mpr ⟨ne,hg⟩
      rw [← he] at h
      exact hf (mem_erase.mp h).2
    exact h ▸ hn

/-- The first sentence of Theorem 2. Under the opposite sign and interiority
hypotheses, the restriction set in the key order consists of the negative
contacts. -/
theorem restriction_iff (hX : univ.image f = X) (ho : StrictMono (M.key ∘ f))
    (pure : ∀ F ∈ X, F.card = d) (opp : M.Opposite X) (hi : M.PositiveInterior X)
    (k : Fin n) (x : E) : x ∈ restriction f k ↔ x ∈ f k ∧ M.Negative (f k) x := by
  have mem (i : Fin n) : f i ∈ X := hX ▸ mem_image_of_mem f (mem_univ i)
  have later (i j : Fin n) (lt : i < j) {y : E} (hy : y ∈ f j)
      (h : (f j).erase y ⊆ f i) : M.Negative (f j) y := by
    have ne : f j ≠ f i := fun e => lt.ne (ho.injective (congrArg M.key e.symm))
    obtain ⟨z,hz,hne,he⟩ :=
      other_repair ne ((pure _ (mem j)).trans (pure _ (mem i)).symm) hy h
    exact negative_of_later (ho lt) he.symm
      (opp _ (mem i) _ (mem j) z hz y hy hne.symm he.symm)
  rw [restriction, mem_filter]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨j,hj,h⟩
    exact later j k hj hx h
  · intro neg
    have hr : Interior X ((f k).erase x) := by
      apply hi _ (mem k)
      intro z hz hp
      exact mem_erase.mpr ⟨fun e => hp (e.symm ▸ neg),hz⟩
    obtain ⟨G,hg,hne,hs⟩ := hr _ (mem k) x hx Subset.rfl
    rw [← hX] at hg
    obtain ⟨j,-,rfl⟩ := mem_image.mp hg
    refine ⟨j, ?_, hs⟩
    rcases lt_trichotomy j k with lt | rfl | gt
    · exact lt
    · exact (hne rfl).elim
    · obtain ⟨y,hy,ne,e⟩ :=
        other_repair hne.symm ((pure _ (mem k)).trans (pure _ (mem j)).symm) hx hs
      exact ((opp _ (mem k) _ (mem j) x hx y hy ne e).mp neg
        (later k j gt hy (e ▸ erase_subset _ _))).elim

/-- Under Theorem 2, a sink is precisely a positive completion. -/
theorem isSinkOver_iff (hr : ∀ k x, x ∈ restriction f k ↔ x ∈ f k ∧ M.Negative (f k) x)
    (k : Fin n) (T : Finset E) : IsSinkOver f T k ↔ M.PositiveOver T (f k) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h x hx hxt neg => hxt (h ((hr k x).mpr ⟨hx,neg⟩))
  · intro h x hx
    obtain ⟨hx,neg⟩ := (hr k x).mp hx
    exact by_contra fun hxt => h x hx hxt neg

/-- **Interior links with at most four vertices**, including the square of
Theorem 7. If all completions lie in the union of two given completions,
the later of these cannot be a sink. No hypotheses about signs are needed. -/
theorem not_sink_of_covered (hX : univ.image f = X) (ho : StrictMono (M.key ∘ f))
    (pure : ∀ k, (f k).card = d) (ht : T.card + 2 = d) (hi : Interior X T)
    {i j : Fin n} (lt : i < j) (hfi : T ⊆ f i) (hfj : T ⊆ f j)
    (hcov : ∀ H ∈ X, T ⊆ H → H ⊆ f i ∪ f j) : ¬ IsSinkOver f T j := by
  intro sink
  have mem (k : Fin n) : f k ∈ X := hX ▸ mem_image_of_mem f (mem_univ k)
  have avoid (k : Fin n) (hk : k < j) (hs : T ⊆ f k) (u : E) (hu : u ∉ T)
      (hu' : u ∈ f j) (hu'' : u ∈ f k) : False :=
    sink.not_step (step_of_ridge pure hk (subset_insert u T)
      (insert_subset hu' hfj) (insert_subset hu'' hs) (by rw [card_insert_of_notMem hu]; omega))
  have inter : f i ∩ f j ⊆ T := by
    intro u hu
    obtain ⟨hf,hg⟩ := mem_inter.mp hu
    exact by_contra fun ne => avoid i lt hfi u ne hg hf
  obtain ⟨x, h, win⟩ := M.first_difference (F := f i) (G := f j) (ho lt)
  rcases h with ⟨hx,hx',-⟩ | ⟨hx,hx',-⟩
  · have hxt : x ∉ T := fun h => hx' (hfj h)
    obtain ⟨y,hy,e⟩ := exists_erase_eq (insert_subset hx hfi)
      (by rw [card_insert_of_notMem hxt, pure]; omega)
    obtain ⟨H,hm,ne,sub⟩ := hi _ (mem i) y hy (e.symm ▸ subset_insert x T)
    rw [e] at sub
    rw [← hX] at hm
    obtain ⟨k,-,rfl⟩ := mem_image.mp hm
    have sk : T ⊆ f k := (subset_insert x T).trans sub
    have hk : k < j := ho.lt_iff_lt.mp (win _ (inter.trans sk) (hcov _ (mem k) sk)
      (iff_of_true hx (sub (mem_insert_self _ _))))
    have hn : ¬ f k ⊆ f i := fun h =>
      ne (eq_of_subset_of_card_le h (by rw [pure,pure]))
    obtain ⟨u,hu,hu'⟩ := not_subset.mp hn
    exact avoid k hk sk u (fun h => hu' (hfi h))
      ((mem_union.mp (hcov _ (mem k) sk hu)).resolve_left hu') hu
  · have hxt : x ∉ T := fun h => hx' (hfi h)
    have hsub : T ⊆ (f j).erase x := fun u hu =>
      mem_erase.mpr ⟨fun he => hxt (he ▸ hu),hfj hu⟩
    obtain ⟨H,hm,ne,sub⟩ := hi _ (mem j) x hx hsub
    rw [← hX] at hm
    obtain ⟨k,-,rfl⟩ := mem_image.mp hm
    have sk := hsub.trans sub
    have hn : x ∉ f k := fun he =>
      ne (eq_of_subset_of_card_le ((erase_subset_iff_of_mem he).mp sub)
        (by rw [pure,pure])).symm
    have hk : k < j := ho.lt_iff_lt.mp (win _ (inter.trans sk) (hcov _ (mem k) sk)
      (iff_of_false hx' hn))
    exact sink.not_step ⟨hk,sk,x,hx,hxt,sub⟩
/-- A ridge has at most two completions if each pair has opposite signs.
Three completions would give three pairwise opposite signs. -/
theorem third_eq (opp : M.Opposite X) (pure : ∀ F ∈ X, F.card = d)
    {H : Finset E} (hf : F ∈ X) (hg : G ∈ X) (hh : H ∈ X) (hx : x ∈ F)
    (ng : F ≠ G) (nh : F ≠ H) (sg : F.erase x ⊆ G) (sh : F.erase x ⊆ H) :
    G = H := by
  obtain ⟨y,hy,nxy,ey⟩ := other_repair ng ((pure _ hf).trans (pure _ hg).symm) hx sg
  obtain ⟨z,hz,nxz,ez⟩ := other_repair nh ((pure _ hf).trans (pure _ hh).symm) hx sh
  by_cases e : y = z
  · subst z
    rw [← insert_erase hy, ← ey, ez, insert_erase hz]
  have h₁ := opp _ hf _ hg _ hx _ hy nxy ey
  have h₂ := opp _ hf _ hh _ hx _ hz nxz ez
  have h₃ := opp _ hg _ hh _ hy _ hz e (ey.symm.trans ez)
  tauto

/-- **The boundary case of Corollary 4.** At a boundary face two sites short,
at most one earlier neighbour is possible. Two different deletions would
leave every positive contact in the boundary face, contrary to interiority. -/
theorem step_unique_of_boundary (hX : univ.image f = X) (hinj : Function.Injective f)
    (pure : ∀ F ∈ X, F.card = d) (opp : M.Opposite X) (hi : M.PositiveInterior X)
    (hr : ∀ k x, x ∈ restriction f k ↔ x ∈ f k ∧ M.Negative (f k) x)
    (ht : T.card + 2 = d) (hb : ¬ Interior X T)
    {k i j : Fin n} (hk : T ⊆ f k) (si : StepOver f T k i) (sj : StepOver f T k j) :
    i = j := by
  have mem (l : Fin n) : f l ∈ X := hX ▸ mem_image_of_mem f (mem_univ l)
  obtain ⟨li, -, x, hx, hxt, hs⟩ := si
  obtain ⟨lj, -, y, hy, hyt, hs'⟩ := sj
  by_cases hxy : x = y
  · subst y
    exact hinj (third_eq opp pure (mem k) (mem i) (mem j) hx (hinj.ne li.ne.symm)
      (hinj.ne lj.ne.symm) hs hs')
  have nx := ((hr k x).mp (mem_filter.mpr ⟨hx,i,li,hs⟩)).2
  have ny := ((hr k y).mp (mem_filter.mpr ⟨hy,j,lj,hs'⟩)).2
  exfalso
  apply hb
  apply hi _ (mem k)
  intro z hz hp
  have he : insert x (insert y T) = f k := by
    apply eq_of_subset_of_card_le (insert_subset hx (insert_subset hy hk))
    rw [pure _ (mem k), card_insert_of_notMem (by simp [hxy,hxt]),
      card_insert_of_notMem hyt]
    omega
  rw [← he, mem_insert, mem_insert] at hz
  rcases hz with rfl | rfl | hz
  · exact (hp nx).elim
  · exact (hp ny).elim
  · exact hz

/-- Deterministic descent preserves the terminal sink along a chain of
facet adjacencies. Only determinism over this particular face is used. -/
theorem sinks_eq_of_step_unique (pure : ∀ k, (f k).card = d)
    (det : ∀ {k i j}, T ⊆ f k → StepOver f T k i → StepOver f T k j → i = j)
    {s t : Fin n} (hs : IsSinkOver f T s) (ht : IsSinkOver f T t)
    (path : Relation.ReflTransGen (AdjOver f T) s t) : s = t := by
  have lift : ∀ u, Relation.ReflTransGen (AdjOver f T) s u →
      Relation.ReflTransGen (StepOver f T) u s := by
    intro u h
    induction h with
    | refl => exact .refl
    | @tail i j _ ha ih =>
      obtain ⟨ne,hi,hj,hcard⟩ := ha
      rw [pure] at hcard
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact .head (step_of_ridge pure lt (subset_inter hi hj)
          inter_subset_right inter_subset_left hcard) ih
      · have step := step_of_ridge pure gt (subset_inter hi hj)
          inter_subset_left inter_subset_right hcard
        rcases Relation.ReflTransGen.cases_head ih with rfl | ⟨l,hstep,hls⟩
        · exact (hs.not_step step).elim
        · exact (det hi hstep step) ▸ hls
  rcases Relation.ReflTransGen.cases_head (lift t path) with e | ⟨_,h,-⟩
  · exact e.symm
  · exact (ht.not_step h).elim

end Machine

/-- The vertices of the link of `T` are the possible single additions to `T`. -/
def vertices (X : Finset (Finset E)) (T : Finset E) : Finset E :=
  (X.filter (T ⊆ ·)).biUnion fun F => F \ T

/-- Every completion contributes all its additional sites to the link. -/
theorem sdiff_subset_vertices (hf : F ∈ X) (hs : T ⊆ F) : F \ T ⊆ vertices X T :=
  fun _ h => mem_biUnion.mpr ⟨F, mem_filter.mpr ⟨hf, hs⟩, h⟩

/-- At an interior face with two sites missing and at most four link vertices
there is at most one sink for any order by the tour key. This includes every
square, independently of how its sites are distributed across the two grids. -/
theorem Machine.sinks_eq_of_small {M : Machine E Z} {f : Fin n → Finset E}
    (hX : univ.image f = X) (ho : StrictMono (M.key ∘ f)) (pure : ∀ k, (f k).card = d)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : (vertices X T).card ≤ 4)
    {i j : Fin n} (si : IsSinkOver f T i) (sj : IsSinkOver f T j) : i = j := by
  have mem (l : Fin n) : f l ∈ X := hX ▸ mem_image_of_mem f (mem_univ l)
  suffices aux : ∀ i j, i < j → IsSinkOver f T i → IsSinkOver f T j → False by
    rcases lt_trichotomy i j with lt | e | gt
    · exact (aux i j lt si sj).elim
    · exact e
    · exact (aux j i gt sj si).elim
  intro i j lt si sj
  apply Machine.not_sink_of_covered hX ho pure ht hi lt si.1 sj.1 _ sj
  have he : f i ∩ f j = T := by
    refine Subset.antisymm ?_ (subset_inter si.1 sj.1)
    intro u hu
    obtain ⟨hfi,hfj⟩ := mem_inter.mp hu
    exact by_contra fun h => sj.not_step (step_of_ridge pure lt (subset_insert u T)
      (insert_subset hfj sj.1) (insert_subset hfi si.1) (by rw [card_insert_of_notMem h]; omega))
  have eq : (f i ∪ f j) \ T = vertices X T := by
    apply eq_of_subset_of_card_le
    · rw [union_sdiff_distrib]
      exact union_subset (sdiff_subset_vertices (mem i) si.1)
        (sdiff_subset_vertices (mem j) sj.1)
    · have h := card_union_add_card_inter (f i) (f j)
      rw [he,pure,pure] at h
      rw [card_sdiff_of_subset (si.1.trans subset_union_left)]
      omega
  intro H hH hT u hu
  by_cases h : u ∈ T
  · exact mem_union_left _ (si.1 h)
  · have hv' := sdiff_subset_vertices hH hT (mem_sdiff.mpr ⟨hu,h⟩)
    rw [← eq] at hv'
    exact (mem_sdiff.mp hv').1

end SymFun.HookRibbon.Circular.Tours
