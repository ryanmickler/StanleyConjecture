import StanleyConj.HookRibbonLargeLinkLegal
import StanleyConj.HookRibbonLargeLinkActiveSigns

/-!
# The actual positive completions give winning patterns

In §6, "Restricting to the interacting arcs", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished), the two
contact signs are read in the short orbit. We keep the original
comparison names and compute the second contact in the names left
by the first. This applies to both grid conventions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b n : ℕ} {s : Bool} {T : Finset (Site p)} {X : Finset (Finset (Site p))}
  {x y : Site p} {d : Bool → ℕ → Bool × ℕ}

/-- The first contact uses the original inputs. The second uses
the inputs renamed by the first omitted letter. -/
theorem pattern_entries (j : Joins X T x y) (sx : side x = s) (sy : side y = s)
    (lt : time (localSite x) < time (localSite y)) (c : Bool) :
    entry (insert y (insert x T)) x c = entry T x c ∧
    entry (insert y (insert x T)) y c = changeAt T x (entry T y c) := by
  constructor
  · apply (pos (insert y (insert x T)) (side x) (time (localSite x))).injective
    rw [pos_entry,sx,pos_pair j sx sy lt]
    simp only [renameAt,ite_eq_right lt.not_gt,lt_irrefl,ite_false,Perm.one_apply]
    rw [← sx,pos_entry]
  · apply (pos (insert y (insert x T)) (side y) (time (localSite y))).injective
    rw [pos_entry,sy,pos_pair j sx sy lt]
    simp only [renameAt,ite_eq_left lt,lt_irrefl,ite_false,Perm.one_apply,changeAt,swap_apply_self]
    rw [← sy,pos_entry]

namespace ActiveCut

variable {w : Slot p} (A : ActiveCut X T s a d w)

/-- Return on the original names, before any omitted letters. -/
noncomputable def returnMap := A.exterior ∘ pos T s (length p)

/-- The visit list of the pattern agrees exactly with the compressed
order for the completion. -/
theorem pattern_order (j : Joins X T x y) (sx : side x = s) (sy : side y = s)
    (lt : time (localSite x) < time (localSite y)) :
    (patternOf T x y).visits (active T s a) A.returnMap A.root =
      A.order (insert y (insert x T)) := by
  have eq : A.returnMap ∘ (patternOf T x y).act =
      A.exterior ∘ pos (insert y (insert x T)) s (length p) := by
    funext i
    simp only [Function.comp_apply,returnMap,pattern_exit j sx sy lt]
  rw [Pattern.visits,eq,order]

end ActiveCut


namespace ActiveCut

variable {R F G : Finset (Site (n+1))} {U : Finset (Finset (Site (n+1)))}
  {z : Slot (n+1)} {M : Machine (Site (n+1)) State}
  (A : ActiveCut U R s a d z) (H : ShortGrid U R s a b)
  (m : SlotMachine M d z)
  (circuits : ∀ F ∈ U, ∃ σ : Perm (Slot (n+1)), ReadsSlots d F σ ∧
    σ.IsCycleOn (univ : Finset (Slot (n+1))))
include H m circuits

/-- Each positive facet gives a legal winning pattern on the original
active inputs. Every ordered comparison in that pattern comes from a
site of the facet outside the common face. -/
theorem winning (hf : F ∈ U) (pf : M.PositiveOver R F) :
    ∃ q : Pattern, q.Legal (active R s a) (Xcoord (n+1)) (yEnd R s) ∧
      q.Wins (active R s a) A.returnMap A.root ∧
      ∀ u ∈ q.names, ∃ x ∈ F \ R, (letter R x).names = u := by
  obtain ⟨x,y,j,eq⟩ := pair_of_facet H.pure rfl hf pf.1
  obtain ⟨x,y,j,lt,eq⟩ :
      ∃ x y, Joins U R x y ∧ time (localSite x) < time (localSite y) ∧
        F = insert y (insert x R) := by
    rcases lt_or_gt_of_ne (time_ne j.1 ((H.line _ j.vertex).trans (H.line _ j.symm.vertex).symm))
      with lt|lt
    · exact ⟨x,y,j,lt,eq⟩
    · exact ⟨y,x,j.symm,lt,eq.trans (insert_comm _ _ _)⟩
  rw [eq] at hf pf ⊢
  have hx : x ∈ insert y (insert x R) \ R :=
    mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),j.2.1⟩
  have hy : y ∈ insert y (insert x R) \ R := mem_sdiff.mpr ⟨mem_insert_self _ _,j.2.2.1⟩
  refine ⟨patternOf R x y,H.legal j lt,?_,?_⟩
  · obtain ⟨σ,read,cy⟩ := circuits _ hf
    have sx := H.line _ j.vertex
    have sy := H.line _ j.symm.vertex
    have pos := (A.positive_iff H m hf pf.1 read cy).mp pf
    have e := pattern_entries j sx sy lt
    rw [Pattern.Wins,A.pattern_order j sx sy lt]
    refine ⟨fun _ hi => (A.mem_order hf pf.1 read cy).mpr hi,?_,?_⟩
    · have l := pos x hx
      rw [(e false).1,(e true).1] at l
      exact l
    · have r := pos y hy
      rw [(e false).2,(e true).2] at r
      exact r
  · intro u hu
    rw [Pattern.names,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨x,hx,rfl⟩
    · exact ⟨y,hy,rfl⟩

/-- **Reduction to overlap on four to six paths.** A common ordered
comparison identifies a common site in the two facets, and opposite
ridge signs then force equality. No reverse lifting is required. -/
theorem unique_of_overlap (opp : M.Opposite U)
    (check : Pattern.Overlap (active R s a) (Xcoord (n+1)) (yEnd R s) A.returnMap A.root)
    (hf : F ∈ U) (hg : G ∈ U) (pf : M.PositiveOver R F) (pg : M.PositiveOver R G) : F = G := by
  obtain ⟨q,l,f,qf⟩ := A.winning H m circuits hf pf
  obtain ⟨t,r,g,tg⟩ := A.winning H m circuits hg pg
  obtain ⟨u,h⟩ := check q t l r f g
  obtain ⟨x,hx,ex⟩ := qf _ (mem_inter.mp h).1
  obtain ⟨y,hy,ey⟩ := tg _ (mem_inter.mp h).2
  have e := Prod.mk.inj (show (entry R x false,entry R x true) =
    (entry R y false,entry R y true) from ex.trans ey.symm)
  have eq := H.entry_inj (sdiff_subset_vertices hf pf.1 hx)
    (sdiff_subset_vertices hg pg.1 hy) (by rintro (_|_); exact e.1; exact e.2)
  subst y
  obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
  apply Connected.positive_ridge_unique (P := insert x R) opp hf hg
  · rw [card_insert_of_notMem nx,H.pure _ hf]
  · rw [card_insert_of_notMem nx,H.pure _ hg]
  · exact ⟨insert_subset mx pf.1,fun v mv nv => pf.2 _ mv (fun h => nv (mem_insert_of_mem h))⟩
  · exact ⟨insert_subset (mem_sdiff.mp hy).1 pg.1,
      fun v mv nv => pg.2 _ mv (fun h => nv (mem_insert_of_mem h))⟩

end ActiveCut

end SymFun.HookRibbon.Circular.Tours.LargeLink
