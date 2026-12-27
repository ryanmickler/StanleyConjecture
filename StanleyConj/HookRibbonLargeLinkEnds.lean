import StanleyConj.HookRibbonResidualTour

/-!
# Changes of label at the ends of a shortest word

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6,
"A fixed label" and "The crossing graph when the label varies". See also
*A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `8709e14`, §§3–5 (unpublished).

For the original shortest word there is a shortcut to the two changes.
Take the first and last sites used by any completion. At either extreme,
the two alternative omissions lie on the same side of the fixed omission
in time. Equal final permutations would force the same transposition at
both alternatives. Shortestness then places them in different grids and
forces distinct halves. In particular a fixed label is impossible here.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {E : Type*} [DecidableEq E] {X : Finset (Finset E)} {T F : Finset E}
  {x y : E} {d : ℕ}

/-- Two sites outside the face form a completion together. -/
def Joins (X : Finset (Finset E)) (T : Finset E) (x y : E) : Prop :=
  x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ insert y (insert x T) ∈ X

/-- The definition of a completing pair is symmetric. -/
theorem Joins.symm (p : Joins X T x y) : Joins X T y x :=
  ⟨p.1.symm, p.2.2.1, p.2.1, by rw [insert_comm]; exact p.2.2.2⟩

/-- A site of a completing pair is a link vertex. -/
theorem Joins.vertex (p : Joins X T x y) : x ∈ vertices X T := by
  exact sdiff_subset_vertices p.2.2.2
    ((subset_insert x T).trans (subset_insert y _))
    (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), p.2.1⟩)

/-- In a pure complex every link vertex over a codimension-two face has
a partner. -/
theorem partner (pure : ∀ F ∈ X, F.card = d) (ht : T.card + 2 = d)
    (hx : x ∈ vertices X T) : ∃ y, Joins X T x y := by
  obtain ⟨F, hf, hx⟩ := mem_biUnion.mp hx
  obtain ⟨hf, hs⟩ := mem_filter.mp hf
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  obtain ⟨y, hy, he⟩ := exists_erase_eq (insert_subset hx hs)
    (by rw [card_insert_of_notMem hn, pure F hf]; omega)
  have ny : y ∉ insert x T := he ▸ notMem_erase y F
  simp only [mem_insert, not_or] at ny
  exact ⟨y, Ne.symm ny.1, hn, ny.2, by rw [← he, insert_erase hy]; exact hf⟩

/-- At an interior face a given partner can be replaced by a distinct
one while keeping the common site. -/
theorem Joins.alternative (p : Joins X T x y) (pure : ∀ F ∈ X, F.card = d)
    (hi : Interior X T) : ∃ z, y ≠ z ∧ Joins X T x z := by
  have hf := p.2.2.2
  have ny : y ∉ insert x T := by simp [p.1.symm, p.2.2.1]
  have hy := mem_insert_self y (insert x T)
  have he := erase_insert ny
  obtain ⟨G, hg, ne, sg⟩ := hi _ hf y hy (by rw [he]; exact subset_insert _ _)
  obtain ⟨z, hz, yz, e⟩ := other_repair ne.symm ((pure _ hf).trans (pure _ hg).symm) hy sg
  rw [he] at e
  have nz : z ∉ insert x T := by rw [e]; exact notMem_erase _ _
  simp only [mem_insert, not_or] at nz
  exact ⟨z, yz, Ne.symm nz.1, p.2.1, nz.2, by rw [e, insert_erase hz]; exact hg⟩

/-- At any shared site the two alternatives have opposite signs. -/
theorem Joins.opposite {Z : Type*} {M : Machine E Z} {z : E}
    (p : Joins X T x y) (q : Joins X T x z) (ne : y ≠ z) (opp : M.Opposite X) :
    M.Negative (insert y (insert x T)) y ↔ ¬ M.Negative (insert z (insert x T)) z := by
  apply opp _ p.2.2.2 _ q.2.2.2 y (mem_insert_self _ _) z (mem_insert_self _ _) ne
  rw [erase_insert (by simp [p.1.symm, p.2.2.1]), erase_insert (by simp [q.1.symm, q.2.2.1])]

/-- The omissions on the original paths, ordered by joined time. The
permutation `swap x` exchanges the two path names of the letter at `x`.
The function `half` records membership in the top half at the join.
Shortestness is required only for letters used in the link. -/
structure Shortest (V : Finset E) where
  time : E → ℕ
  cut : ℕ
  swap : E → Perm ℕ
  half : ℕ → Bool
  ordered : Set.InjOn time ↑V
  reduced : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → swap x = swap y →
    ¬ (time x < cut ↔ time y < cut) ∧ half ∘ swap x ≠ half

namespace Shortest

variable {V : Finset E} (W : Shortest V)

/-- The permutation at the join caused by a single omission. -/
def before (x : E) : Perm ℕ := if W.time x < W.cut then W.swap x else 1

/-- The output renaming and the half assignment of the input paths for
two omissions, first `x` and then `y`. Each swap is its own inverse. -/
def label (x y : E) : Perm ℕ × (ℕ → Bool) :=
  (W.swap x * W.swap y, W.half ∘ W.before y ∘ W.before x)

/-- A single omission is determined by its transposition and the resulting
halves. Repeating a transposition changes the halves in just one grid. -/
theorem single_inj {z : E} (hy : y ∈ V) (hz : z ∈ V)
    (e : W.swap y = W.swap z) (hh : W.half ∘ W.before y = W.half ∘ W.before z) : y = z := by
  by_contra ne
  obtain ⟨diff, nz⟩ := W.reduced y hy z hz ne e
  unfold before at hh
  split at hh <;> split at hh
  · exact diff (by tauto)
  · exact nz hh
  · rw [← e] at hh
    exact nz hh.symm
  · exact diff (by tauto)

/-- Two distinct later alternatives to the first omission give different
labels by cancellation on the left and surjectivity at the join. -/
theorem first_change {z : E} (x : E) (hy : y ∈ V) (hz : z ∈ V) (ne : y ≠ z) :
    W.label x y ≠ W.label x z := by
  intro e
  apply ne
  apply W.single_inj hy hz (mul_left_cancel (congrArg Prod.fst e))
  funext i
  obtain ⟨j, rfl⟩ := (W.before x).surjective i
  exact congrFun (congrArg Prod.snd e) j

/-- At the last omission cancellation is on the right. If that omission
is before the join then both alternatives are in the first grid. -/
theorem last_change {z : E} (hy : y ∈ V) (hz : z ∈ V) (ne : y ≠ z)
    (ly : W.time y < W.time x) (lz : W.time z < W.time x) :
    W.label y x ≠ W.label z x := by
  intro e
  apply ne
  apply W.single_inj hy hz (mul_right_cancel (congrArg Prod.fst e))
  by_cases pre : W.time x < W.cut
  · exact ((W.reduced y hy z hz ne (mul_right_cancel (congrArg Prod.fst e))).1
      (iff_of_true (ly.trans pre) (lz.trans pre))).elim
  · have eq := congrArg Prod.snd e
    simpa [label, before, pre, Function.comp_def] using eq

/-- A change at an extreme of the used letters, with its two distinct
completion labels. -/
def Extreme (X : Finset (Finset E)) (T : Finset E) (x : E) : Prop :=
  ∃ y z, Joins X T x y ∧ Joins X T x z ∧
    ((W.time x < W.time y ∧ W.time x < W.time z ∧ W.label x y ≠ W.label x z) ∨
     (W.time y < W.time x ∧ W.time z < W.time x ∧ W.label y x ≠ W.label z x))

/-- A nonempty interior link in a shortest word has at least two changes.
The proof needs neither connectivity nor any comparisons of priorities. -/
theorem extremes (W : Shortest (vertices X T)) (pure : ∀ F ∈ X, F.card = d)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : (vertices X T).Nonempty) :
    ∃ a b, a ≠ b ∧ W.Extreme X T a ∧ W.Extreme X T b := by
  obtain ⟨a, ha, lo⟩ := exists_min_image (vertices X T) W.time hv
  obtain ⟨b, hb, up⟩ := exists_max_image (vertices X T) W.time hv
  have left {y} (p : Joins X T a y) : W.time a < W.time y :=
    lt_of_le_of_ne (lo _ p.symm.vertex) fun e => p.1 (W.ordered ha p.symm.vertex e)
  have right {y} (p : Joins X T b y) : W.time y < W.time b :=
    lt_of_le_of_ne (up _ p.symm.vertex) fun e => p.1 (W.ordered hb p.symm.vertex e.symm)
  obtain ⟨y, py⟩ := partner pure ht ha
  obtain ⟨z, yz, pz⟩ := py.alternative pure hi
  obtain ⟨u, pu⟩ := partner pure ht hb
  obtain ⟨v, uv, pv⟩ := pu.alternative pure hi
  have ab : W.time a < W.time b := (left py).trans_le (up _ py.symm.vertex)
  exact ⟨a, b, fun e => ab.ne (congrArg W.time e),
    ⟨y, z, py, pz, Or.inl ⟨left py, left pz, W.first_change a py.symm.vertex pz.symm.vertex yz⟩⟩,
    ⟨u, v, pu, pv, Or.inr ⟨right pu, right pv,
      W.last_change pu.symm.vertex pv.symm.vertex uv (right pu) (right pv)⟩⟩⟩

end Shortest

end SymFun.HookRibbon.Circular.Tours.LargeLink
