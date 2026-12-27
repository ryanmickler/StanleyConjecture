import StanleyConj.HookRibbonLargeLinkArcs

/-!
# Labelling the boundary of a disk by first return

In the annulus of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, §6, and *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b`, §5 (unpublished),
each end has the name of the first named slot reached from it.
An input has positive sign on its own side, and an output has the
opposite convention. Each named end then has positive sign.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn

open Finset Boundary Hexagon

variable {p a b : ℕ} {T : Finset (Site p)} {X : Finset (Finset (Site p))}
  {d : Bool → ℕ → Bool × ℕ} (A : SplitReturn X T d)

/-- Read the first named slot from a side and input index. The default
value for a pair outside the slot set will not be used. -/
def fromPair (z : Bool × ℕ) : Input :=
  if h : z.2 < 2*p then A.project (exists_read z.1 h).choose else (false,0)

/-- On a slot this is the common projection used for all repairs. -/
theorem from_read (z : Slot p) : A.fromPair (readSlot z) = A.project z := by
  have h : (readSlot z).2 < 2*p := read_lt z
  rw [fromPair,dite_eq_left h]
  exact congrArg _ (read_injective (exists_read (readSlot z).1 h).choose_spec)

/-- Input sign relative to the side containing the first hit. -/
def signed (s : Bool) (w : Input → ℤ) (u : Input) : ℤ :=
  if u.1 = s then w u else -w u

/-- The signed weight entering the word at an input. -/
def enter (s : Bool) (w : Input → ℤ) (i : ℕ) := signed s w (A.fromPair (s,i))

/-- The signed weight leaving the word at an output. -/
def leave (s : Bool) (w : Input → ℤ) (j : ℕ) := -signed s w (A.fromPair (d s j))

/-- The pair read at a word exit gives the first hit after that slot. -/
theorem after_read {s : Bool} {i : ℕ} {z : Slot p} (e : readSlot z = (s,i)) :
    A.fromPair (d s (Triple.out T s i)) = A.project (A.original z) := by
  have h := A.read z
  rw [e] at h
  rw [← A.from_read (A.original z),h]
  rfl

variable {s : Bool} (H : Triple T s a b)

/-- Position of a strand named by its incoming end. On the opposite
side the inverse exterior map identifies the outgoing end. -/
def loc (u : Input) : ℕ :=
  if u.1 = s then Xcoord p (H.idx u.2)
  else Triple.Y T s (H.idx (((Equiv.ofBijective A.exterior A.bijective).symm u).2))

/-- On this side a name locates its own input. -/
theorem loc_input (i : Fin 3) : A.loc H (s,i) = Xcoord p (H.idx i) := by simp [loc]

/-- On the other side a name locates the output from which it was reached. -/
theorem loc_output (i : Fin 3) :
    A.loc H (A.exterior (s,i)) = Triple.Y T s (H.idx i) := by
  have ne : (A.exterior (s,i)).1 ≠ s := A.between _
  rw [loc,ite_eq_right ne]
  let e := Equiv.ofBijective A.exterior A.bijective
  change Triple.Y T s (H.idx (e.symm (e (s,i))).2) = _
  rw [e.symm_apply_apply]

/-- With names and inactive weights from the original tour, each disk
satisfies the gap and local planarity conditions. -/
def rim : Rim where
  pos := A.loc H
  arcs := H.arcs
  x := Xcoord p
  y := Triple.Y T s
  charge := A.enter s
  gap i hi := by
    let c := fun z => Boundary.cmp (Xcoord p i) z - Boundary.cmp (Triple.Y T s i) z
    refine ⟨c (Triple.Y T s (H.idx 0)),fun u => ?_⟩
    unfold loc
    split
    · exact H.gap hi _ 0
    · exact (H.gap hi 0 _).symm.trans (H.gap hi 0 0)
  planar _ hi _ hj := H.planar hi hj

/-- The three comparisons give precisely the diameter orders on the
named ends. -/
theorem diameter_order : Diameters (A.rim H) A.exterior s := by
  apply diameters
  intro i
  simp only [rim,A.loc_input,A.loc_output]
  exact H.quarter i

/-- The six names in one disk consist of its three inputs and the
three first hits from its outputs, without repetitions. -/
theorem sum_names (s : Bool) (f : Input → ℤ) :
    ∑ u, f u = ∑ i : Fin 3, (f (s,i) + f (A.exterior (s,i))) := by
  let g : Input → Input := fun u => if u.1 then A.exterior (s,u.2) else (s,u.2)
  have ne (i : Fin 3) : (A.exterior (s,i)).1 ≠ s := A.between _
  have inj : Function.Injective g := by
    rintro ⟨_ | _,i⟩ ⟨_ | _,j⟩ h
    · exact Prod.ext rfl (Prod.mk.inj h).2
    · exact (ne j (Prod.mk.inj h.symm).1).elim
    · exact (ne i (Prod.mk.inj h).1).elim
    · exact Prod.ext rfl (Prod.mk.inj (A.bijective.1 h)).2
  rw [← Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)) f,
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro i _
  simp [g,add_comm]

end SymFun.HookRibbon.Circular.Tours.LargeLink.SplitReturn
