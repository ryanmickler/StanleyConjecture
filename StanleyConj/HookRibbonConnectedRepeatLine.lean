import StanleyConj.HookRibbonConnectedRepeat

/-!
# Repeating an endpoint of a line

For our contraction argument in Theorem S1, §2 of the unpublished
`shelling.md` at `787214f`, first repeat the initial block names cyclically
at the end. The common admissible cut can then be used to lift the line to
one in the original family.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U V : Finset ℕ} {x y t : ℕ → ℕ} {k z : ℕ} {R : Finset ℕ → ℕ}

/-- Duplicating 0 inside or outside U according to its membership
does not separate points of any old block. -/
theorem Closed.repeat (e : Closed A U x) (h : Ends A z)
    (hv : ∀ i ∈ A, i ∈ V ↔ i ∈ U) (hz : z ∈ V ↔ 0 ∈ U) :
    Closed (insert z A) V (repeatZero z x) := by
  intro i j hi hj eq
  rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hj with rfl | b
  · exact Iff.rfl
  · rw [repeatZero_last,h.old b] at eq
    rw [hz,hv _ b,e h.first b eq]
  · rw [repeatZero_last,h.old a] at eq
    rw [hz,hv _ a,e a h.first eq]
  · rw [h.old a,h.old b] at eq
    rw [hv _ a,hv _ b,e a b eq]

/-- A line stays a line when 0 is repeated as the last point. The moving
set includes z precisely when it includes 0. -/
theorem Line.repeat (l : Line A U x y) (h : Ends A z) :
    ∃ V, Line (insert z A) V (repeatZero z x) (repeatZero z y) := by
  let V := if 0 ∈ U then insert z U else U
  have hu : z ∉ U := mt (@l.1.sub z) h.fresh
  have hv (i : ℕ) (hi : i ∈ A) : i ∈ V ↔ i ∈ U := by
    by_cases e : 0 ∈ U <;> simp [V,e,(h.last _ hi).ne]
  have hz : z ∈ V ↔ 0 ∈ U := by by_cases e : 0 ∈ U <;> simp [V,e,hu]
  have sub : V ⊆ insert z A := by
    unfold V
    split
    · exact insert_subset_insert _ l.1.sub
    exact l.1.sub.trans (subset_insert _ _)
  have off : SameOff (insert z A) V (repeatZero z x) (repeatZero z y) := by
    refine ⟨l.1.first.repeat h hv hz,l.1.second.repeat h hv hz,?_⟩
    intro i hi hn
    rcases mem_insert.mp hi with rfl | a
    · rw [repeatZero_last,repeatZero_last]
      exact l.1.eq _ h.first (mt hz.mpr hn)
    rw [h.old a,h.old a]
    exact l.1.eq _ a (mt (hv _ a).mpr hn)
  have images {α : Type} [DecidableEq α] (f g : ℕ → α) (old : ∀ i ∈ A, g i = f i)
      (last : g z = f 0) : V.image g = U.image f := by
    have eq : U.image g = U.image f :=
      image_congr (fun i hi => old i (l.1.sub hi))
    unfold V
    split
    · next e => rw [image_insert,eq,last,insert_eq_of_mem (mem_image_of_mem _ e)]
    exact eq
  have old (i : ℕ) (hi : i ∈ A) :
      joint (repeatZero z x) (repeatZero z y) i = joint x y i :=
    Prod.ext (h.old hi) (h.old hi)
  have last : joint (repeatZero z x) (repeatZero z y) z = joint x y 0 :=
    Prod.ext (repeatZero_last _ _) (repeatZero_last _ _)
  refine ⟨V,⟨off,sub,?_,?_,?_⟩,?_⟩
  · rw [count,images x _ (fun _ hi => h.old hi) (repeatZero_last _ _)]
    exact l.1.two
  · rw [count,images y _ (fun _ hi => h.old hi) (repeatZero_last _ _)]
    exact l.1.other
  · rw [images _ _ old last,l.1.three]
  · intro a b c d ha hb hc hd e f g
    have := h.le (sub hd)
    have a' := (mem_insert.mp (sub ha)).resolve_left (by omega)
    have b' := (mem_insert.mp (sub hb)).resolve_left (by omega)
    have c' := (mem_insert.mp (sub hc)).resolve_left (by omega)
    rw [old _ a',old _ b',old _ c']
    have au := (hv _ a').mp ha
    have bu := (hv _ b').mp hb
    have cu := (hv _ c').mp hc
    rcases mem_insert.mp (sub hd) with rfl | d'
    · rw [last]
      by_cases a₀ : a = 0
      · subst a
        exact ⟨fun _ => .inr rfl,fun e' => .inl e'.symm⟩
      have p := l.2 (hz.mp hd) au bu cu (Nat.pos_of_ne_zero a₀) e f
      exact arcs_rotate (arcs_rotate (arcs_rotate p))
    · rw [old _ d']
      exact l.2 au bu cu ((hv _ d').mp hd) e f g

/-- An actual line in the contracted problem has adjacent lifts, with
a cut at the same index in both expanded partitions. -/
theorem lift_contracted_line (h : Ends A z) (hr : Positroid (insert z A) (k+1) R)
    (hp : 0 < R {0,z}) (ht : t z = t 0)
    (hx : Vertex A k (pin z R) t x) (hy : Vertex A k (pin z R) t y) (l : Line A U x y) :
    ∃ c u v, c < z ∧ Split (insert z A) (repeatZero z x) c u ∧
      Split (insert z A) (repeatZero z y) c v ∧ Step (insert z A) (k+1) R t u v := by
  obtain ⟨V,hl⟩ := l.repeat h
  have rx := hx.1.ready h hr.toRank hr.unit hp
  have ry := hy.1.ready h hr.toRank hr.unit hp
  have h₀ : R {0} ≤ 1 := by simpa [hr.empty] using hr.unit.insert_le ∅ 0
  obtain ⟨c,s,hc,u,v,hs⟩ := hl.shared_cut hr.toRank h₀ rx ry
  obtain ⟨n,hn,hm⟩ := exists_fresh (insert z A) (repeatZero z x) (repeatZero z y)
  have sx := paint_split hn c s
  have sy := paint_split hm c s
  exact ⟨c,_,_,hc,sx,sy,hx.expand h hr ht rx sx hc u,hy.expand h hr ht ry sy hc v,
    .inr ⟨_,hl.paint_line rx ry hc hs hn hm⟩⟩

end SymFun.HookRibbon.Circle
