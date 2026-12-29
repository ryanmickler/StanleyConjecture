import StanleyConj.HiveGrid
import StanleyConj.HiveIncidence

/-!
# The incidence matrix after deleting flat diagonals

In §§2–3 of `notes/inprogress/hive_library/incidence.md` (7cf1bf54) a
matched pair has one equation per pair of opposite sides. We give
the two equations separate nodes. The difference at the first node
is the rhombus slack and the difference at the second is its negative.
-/

noncomputable section
open Finset TriGrid
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {f : Vtx → ℚ} {p q : Vtx} {d t : Fin 3}

/-- An unpaired up triangle. -/
def LoneUp (n : ℕ) (f : Vtx → ℚ) (p : Vtx) : Prop :=
  Up n p ∧ ∀ d, ¬ Mark n f p d

/-- An unpaired down triangle. -/
def LoneDown (n : ℕ) (f : Vtx → ℚ) (q : Vtx) : Prop :=
  Down n q ∧ ∀ d, ¬ Mark n f (adj q d) d

/-- Nodes are unpaired triangles and opposite-side equations of marked pairs. -/
inductive Node (n : ℕ) (f : Vtx → ℚ) where
  | up (p : Vtx) (hp : LoneUp n f p)
  | down (q : Vtx) (hq : LoneDown n f q)
  | pair (p : Vtx) (t d : Fin 3) (ht : Mark n f p t) (hne : d ≠ t)

instance : Finite (Node n f) := by
  let enc : Node n f → ↥(triFinset n) × (Bool ⊕ Fin 3 × Fin 3)
    | .up p h => (⟨p,mem_triFinset.mpr ⟨h.1.1, h.1.2.1, h.1.2.2.le⟩⟩, .inl true)
    | .down q h => (⟨q,mem_triFinset.mpr ⟨h.1.1, h.1.2.1.le, h.1.2.2.le⟩⟩, .inl false)
    | .pair p t d h _ => (⟨p,mem_triFinset.mpr
        ⟨h.inside.1.1,h.inside.1.2.1,h.inside.1.2.2.le⟩⟩, .inr (t,d))
  refine Finite.of_injective enc ?_
  intro a b
  cases a <;> cases b <;> simp [enc]

instance : Fintype (Node n f) := Fintype.ofFinite _

/-- The edge of an up triangle occurs with a plus sign at this node. -/
def Pos (p : Vtx) (d : Fin 3) : Node n f → Prop
  | .up r _ => r = p
  | .down _ _ => False
  | .pair r _ e _ _ => r = p ∧ e = d

/-- The edge of a down triangle occurs with a minus sign at this node. -/
def Neg (q : Vtx) (d : Fin 3) : Node n f → Prop
  | .up _ _ => False
  | .down r _ => r = q
  | .pair r t e _ _ => across r t = q ∧ e = d

/-- Each retained side of an up triangle occurs at exactly one positive node. -/
theorem pos_unique (hf : SmallFlatspaces n f) (hp : Up n p) (hd : ¬ Mark n f p d) :
    ∃! v : Node n f, Pos p d v := by
  by_cases h : ∃ t, Mark n f p t
  · obtain ⟨t,ht⟩ := h
    refine ⟨.pair p t d ht (by rintro rfl; contradiction), ⟨rfl,rfl⟩, ?_⟩
    rintro (⟨r,hr⟩|⟨r,hr⟩|⟨r,s,e,hs,he⟩) hv
    · change r = p at hv
      subst r
      exact (hr.2 _ ht).elim
    · exact False.elim hv
    · change r = p ∧ e = d at hv
      obtain ⟨rfl,rfl⟩ := hv
      cases unique_up hf hs ht
      rfl
  · push Not at h
    refine ⟨.up p ⟨hp,h⟩, rfl, ?_⟩
    rintro (⟨r,hr⟩|⟨r,hr⟩|⟨r,s,e,hs,he⟩) hv
    · change r = p at hv
      subst r; rfl
    · exact False.elim hv
    · change r = p ∧ e = d at hv
      exact (h _ (hv.1 ▸ hs)).elim

/-- Each retained side of a down triangle occurs at exactly one negative node. -/
theorem neg_unique (hf : SmallFlatspaces n f) (hq : Down n q) (hd : ¬ Mark n f (adj q d) d) :
    ∃! v : Node n f, Neg q d v := by
  by_cases h : ∃ t, Mark n f (adj q t) t
  · obtain ⟨t,ht⟩ := h
    refine ⟨.pair (adj q t) t d ht (by rintro rfl; contradiction), ⟨across_adj _ _,rfl⟩, ?_⟩
    rintro (⟨r,hr⟩|⟨r,hr⟩|⟨r,s,e,hs,he⟩) hv
    · exact False.elim hv
    · change r = q at hv
      subst r
      exact (hr.2 _ ht).elim
    · change across r s = q ∧ e = d at hv
      obtain ⟨hv,rfl⟩ := hv
      have hr : r = adj q s := by rw [← hv, adj_across]
      subst r
      cases unique_down hf hs ht
      rfl
  · push Not at h
    refine ⟨.down q ⟨hq,h⟩, rfl, ?_⟩
    rintro (⟨r,hr⟩|⟨r,hr⟩|⟨r,s,e,hs,he⟩) hv
    · exact False.elim hv
    · change r = q at hv
      subst r; rfl
    · change across r s = q ∧ e = d at hv
      exact (h s (by rw [← hv.1, adj_across]; exact hs)).elim

/-- The local equation at a node. A marked diagonal occurs in no equation. -/
def balance (x : Field) : Node n f → ℚ
  | .up p _ => ∑ d, x p d
  | .down q _ => -∑ d, x (adj q d) d
  | .pair p t d _ _ => x p d - x (adj (across p t) d) d

/-- The balances depend linearly on the increments. -/
def matrix (n : ℕ) (f : Vtx → ℚ) : Field →ₗ[ℚ] (Node n f → ℚ) where
  toFun := balance
  map_add' x y := by
    funext v; cases v <;> simp [balance, sum_add_distrib] <;> ring
  map_smul' r x := by
    funext v; cases v <;> simp [balance, mul_sum, mul_sub]

/-- The free coordinates are interior edges other than marked diagonals. -/
abbrev Free (n : ℕ) (f : Vtx → ℚ) :=
  {e : Vtx × Fin 3 // Up n e.1 ∧ Down n (across e.1 e.2) ∧ ¬ Mark n f e.1 e.2}

instance : Finite (Free n f) := by
  let enc : Free n f → ↥(triFinset n) × Fin 3 := fun e =>
    (⟨e.val.1, mem_triFinset.mpr ⟨e.property.1.1,e.property.1.2.1,e.property.1.2.2.le⟩⟩,e.val.2)
  refine Finite.of_injective enc fun a b h => Subtype.ext ?_
  exact Prod.ext (congrArg (fun e => e.1.val) h) (Prod.mk.inj h).2

instance : Fintype (Free n f) := Fintype.ofFinite _

/-- Extend the free coordinates by zero on boundary edges and deleted diagonals. -/
def extend (n : ℕ) (f : Vtx → ℚ) : (Free n f → ℚ) →ₗ[ℚ] Field where
  toFun x p d := if h : Up n p ∧ Down n (across p d) ∧ ¬ Mark n f p d then
    x ⟨(p,d),h⟩ else 0
  map_add' x y := by funext p d; simp only [Pi.add_apply]; split <;> simp [*]
  map_smul' r x := by funext p d; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp [*]

/-- Restriction to free coordinates is a left inverse to extension. -/
theorem extend_apply (x : Free n f → ℚ) (e : Free n f) :
    extend n f x e.val.1 e.val.2 = x e := by
  simp [extend, e.property]

/-- The column for an interior edge has one positive and one negative endpoint. -/
theorem column (hf : SmallFlatspaces n f) (e : Free n f) :
    ∃ a b : Node n f, Pos e.val.1 e.val.2 a ∧ Neg (across e.val.1 e.val.2) e.val.2 b ∧
      ∀ r : ℚ, matrix n f (extend n f (Pi.single e r)) = Pi.single a r - Pi.single b r := by
  obtain ⟨⟨p,d⟩,hp,hq,hd⟩ := e
  obtain ⟨a,ha,hua⟩ := pos_unique hf hp hd
  obtain ⟨b,hb,hub⟩ := neg_unique hf hq (by simpa using hd : ¬ Mark n f (adj (across p d) d) d)
  refine ⟨a,b,ha,hb,fun r => ?_⟩
  have hs (w : Vtx) (i : Fin 3) :
      extend n f (Pi.single ⟨(p,d),hp,hq,hd⟩ r) w i = if w = p ∧ i = d then r else 0 := by
    simp only [extend, LinearMap.coe_mk, AddHom.coe_mk]
    split
    · simp [Pi.single_apply, Subtype.ext_iff]
    · split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact False.elim (by grind)
      · rfl
  have hs' (w : Vtx) (i : Fin 3) : adj w i = p ∧ i = d ↔ w = across p d ∧ i = d := by
    constructor
    · rintro ⟨rfl,rfl⟩; simp
    · rintro ⟨rfl,rfl⟩; simp
  funext v
  have h1 : v = a ↔ Pos p d v := ⟨by rintro rfl; exact ha,hua v⟩
  have h2 : v = b ↔ Neg (across p d) d v := ⟨by rintro rfl; exact hb,hub v⟩
  change balance _ v = (Pi.single a r : Node n f → ℚ) v - (Pi.single b r : Node n f → ℚ) v
  simp only [Pi.single_apply, h1, h2]
  cases v <;> simp [balance, hs, hs', Pos, Neg, ite_and] <;> split_ifs <;> first | rfl | grind

end Hive.Grid
