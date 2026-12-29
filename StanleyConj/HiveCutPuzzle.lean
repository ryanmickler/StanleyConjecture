import StanleyConj.HiveCut

/-!
# The puzzle determined by a separating cut

An unpaired triangle has a constant binary label. A marked pair whose
two nodes lie on the same side of the cut consists of two monochromatic
triangles. A separated pair has label 10 on its diagonal and label 1
on the two sides contributing positive slack in `Hive.Grid.grad_slack`.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive.Grid.Cut

variable {n : ℕ} {f : Vtx → ℚ} {p : Vtx} {t d : Fin 3} (C : Cut n f)

/-- Encode a side of the cut by a binary puzzle label. -/
def bit (P : Prop) : PuzzleLabel := if P then .one else .zero

/-- A binary label is never the internal rhombus label. -/
theorem bit_ne (P : Prop) : bit P ≠ .ten := by unfold bit; split <;> decide

/-- The diagonal of a marked pair is internal exactly when the cut
separates its two nodes. -/
def middle (A B : Prop) : PuzzleLabel := if A ∧ ¬ B then .ten else bit A

/-- Read the label at the up triangle of the edge. -/
def label (p : Vtx) (d : Fin 3) : PuzzleLabel :=
  if ht : Mark n f p d then middle (C.side (plus ht)) (C.side (minus ht))
  else bit (∃ v, Pos p d v ∧ C.side v)

/-- Evaluate a retained label at the positive endpoint. -/
theorem label_pos (hf : SmallFlatspaces n f) (hp : Up n p) (hd : ¬ Mark n f p d)
    {a : Node n f} (ha : Pos p d a) : C.label p d = bit (C.side a) := by
  have he : (∃ v, Pos p d v ∧ C.side v) ↔ C.side a := by
    constructor
    · rintro ⟨v,hv,hs⟩
      rwa [← (pos_unique hf hp hd).unique hv ha]
    · exact fun h => ⟨a,ha,h⟩
  simp [label,hd,he]

/-- The cut gives the same retained label when read at the down triangle. -/
theorem label_neg (hf : SmallFlatspaces n f) {q : Vtx} (hq : Down n q)
    (hd : ¬Mark n f (adj q d) d) {b : Node n f} (hb : Neg q d b) :
    C.label (adj q d) d = bit (C.side b) := by
  have hp := hq.adj_up d
  obtain ⟨a,ha,_⟩ := pos_unique hf hp hd
  have he := C.edge _ d hp (by simpa) hd a b ha (by simpa)
  rw [C.label_pos hf hp hd ha, he]

/-- Local validity for a single triangle in either orientation. -/
def Local (a : Fin 3 → PuzzleLabel) : Prop :=
  ValidUp (a 0) (a 2) (a 1) ∧ ValidDown (a 2) (a 0) (a 1)

/-- A constant binary label gives valid triangles. -/
theorem local_const {a : Fin 3 → PuzzleLabel} {A : Prop} (ha : ∀ i, a i = bit A) : Local a := by
  by_cases h : A <;> simp [Local,ValidUp,ValidDown,ha,bit,h]

/-- The two possible constant pairs and the single allowed separated
pair give precisely the required cyclic order. -/
theorem local_pair {a : Fin 3 → PuzzleLabel} {A B : Prop} (h : B → A)
    (ht : a t = middle A B) (hu : a (t+1) = bit A) (hv : a (t+2) = bit B) : Local a := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
  all_goals
    simp only [zero_add,show (1 : Fin 3)+1 = 2 by decide,show (1 : Fin 3)+2 = 0 by decide,
      show (2 : Fin 3)+1 = 0 by decide,show (2 : Fin 3)+2 = 1 by decide] at hu hv
    by_cases hA : A <;> by_cases hB : B <;>
      first | exact (hA (h hB)).elim |
        simp [Local,ValidUp,ValidDown,ht,hu,hv,middle,bit,hA,hB]

/-- Every up triangle obeys the puzzle rule. -/
theorem up_rule (hf : SmallFlatspaces n f) (hp : Up n p) : Local (C.label p) := by
  by_cases h : ∃ t, Mark n f p t
  · obtain ⟨t,ht⟩ := h
    have hn (d : Fin 3) (hd : d ≠ t) : ¬ Mark n f p d :=
      fun h => hd (unique_up hf h ht)
    exact local_pair (C.closed _ _ ht) (by simp [label,ht] : C.label p t = _)
      (C.label_pos hf hp (hn _ (next_ne t)) (a := plus ht) ⟨rfl,rfl⟩)
      (C.label_pos hf hp (hn _ (prev_ne t)) (a := minus ht) ⟨rfl,rfl⟩)
  · push Not at h
    exact local_const fun i => C.label_pos hf hp (h i) (a := .up p ⟨hp,h⟩) rfl

/-- Every down triangle obeys the puzzle rule. -/
theorem down_rule (hf : SmallFlatspaces n f) {q : Vtx} (hq : Down n q) :
    Local (fun i => C.label (adj q i) i) := by
  by_cases h : ∃ t, Mark n f (adj q t) t
  · obtain ⟨t,ht⟩ := h
    have hn (d : Fin 3) (hd : d ≠ t) : ¬ Mark n f (adj q d) d :=
      fun h => hd (unique_down hf h ht)
    apply local_pair (t := t) (C.closed _ _ ht)
    · simp [label,ht]
    · exact C.label_neg hf hq (hn _ (next_ne t)) (b := plus ht) ⟨across_adj _ _,rfl⟩
    · exact C.label_neg hf hq (hn _ (prev_ne t)) (b := minus ht) ⟨across_adj _ _,rfl⟩
  · push Not at h
    exact local_const fun i => C.label_neg hf hq (h i) (b := .down q ⟨hq,h⟩) rfl

/-- Recover the up triangle from the base point of an oriented grid edge. -/
def owner (p : Vtx) (d : Fin 3) : Vtx := ![p,p,(p.1,p.2-1)] d

/-- A grid edge and its up triangle give the same base point. -/
@[simp] theorem base_owner (p : Vtx) (d : Fin 3) : base (owner p d) d = p := by
  fin_cases d <;> simp [owner,base]

/-- The up triangle is recovered from its own side. -/
@[simp] theorem owner_base (p : Vtx) (d : Fin 3) : owner (base p d) d = p := by
  fin_cases d <;> simp [owner,base]

/-- Puzzle edges in the coordinates of `Hive.Puzzle`. -/
def edgeLabel (p : Vtx) (d : Fin 3) :=
  if EdgeIn n p d then C.label (owner p d) d else .zero

/-- Every side of an up triangle has the specified label. -/
theorem edge_base (hp : Up n p) (d : Fin 3) : C.edgeLabel (base p d) d = C.label p d := by
  have h : EdgeIn n (base p d) d := by
    obtain ⟨j,i⟩ := p
    fin_cases d <;> simp [Up,base,edgeIn_zero_iff,edgeIn_one_iff,edgeIn_two_iff] at hp ⊢ <;> omega
  simp [edgeLabel,h]

/-- An internal puzzle edge is a flat rhombus of the original grid. -/
theorem flat_edge (h : C.edgeLabel p d = .ten) : Flat n f p (dirZMod d) := by
  unfold edgeLabel label at h
  split at h
  · split at h
    · next ht => simpa [Mark] using ht
    · exact (bit_ne _ h).elim
  · contradiction

/-- Positions of boundary edges labeled one. -/
def indices (n : ℕ) (a : ℕ → PuzzleLabel) := (range n).filter fun i => a i = .one

/-- Every binary edge sequence agrees with its set of selected positions. -/
theorem binary {a : ℕ → PuzzleLabel} {i : ℕ} (hi : i < n) (ha : a i ≠ .ten) :
    a i = if i ∈ indices n a then .one else .zero := by
  simp only [indices,mem_filter,mem_range,hi,true_and]
  cases e : a i <;> simp_all

/-- A separating cut produces a puzzle with at least one rhombus, all
of whose rhombi are flat at the chosen hive. -/
theorem exists_puzzle (hf : SmallFlatspaces n f) (C : Cut n f) :
    ∃ I J K : Finset ℕ, I ⊆ range n ∧ J ⊆ range n ∧ K ⊆ range n ∧
      ∃ P : Puzzle n I J K, P.rhombi.Nonempty ∧
        ∀ x ∈ P.rhombi, Flat n f x.1 (dirZMod x.2) := by
  let I := indices n (fun i => C.edgeLabel (i,n) 2)
  let J := indices n (fun i => C.edgeLabel (0,i) 0)
  let K := indices n (fun i => C.edgeLabel (i,i) 1)
  have hpuz : ∃ P : Puzzle n I J K, P.edge = C.edgeLabel := by
    refine ⟨⟨C.edgeLabel,fun p d h => by simp [edgeLabel,h],?_,?_,?_,?_,?_⟩,rfl⟩
    · intro j i hji hi
      have hp : Up n (j,i) := by simp [Up]; omega
      have h := (C.up_rule hf hp).1
      rw [← C.edge_base hp 0,← C.edge_base hp 2,← C.edge_base hp 1] at h
      simpa [base] using h
    · intro j i hji hi
      have hq : Down n (j,i) := by simp [Down]; omega
      have h := (C.down_rule hf hq).2
      dsimp only at h
      rw [← C.edge_base (hq.adj_up 2) 2,← C.edge_base (hq.adj_up 0) 0,
        ← C.edge_base (hq.adj_up 1) 1] at h
      simpa [base,adj] using h
    · intro i hi
      apply binary (a := fun i => C.edgeLabel (0,i) 0) hi
      intro ht
      have a := (C.flat_edge ht).1
      simp [dirZMod,rhombIn_zero_iff] at a
    · intro i hi
      apply binary (a := fun i => C.edgeLabel (i,n) 2) hi
      intro ht
      have a := (C.flat_edge ht).1
      simp [dirZMod,rhombIn_two_iff] at a
    · intro i hi
      apply binary (a := fun i => C.edgeLabel (i,i) 1) hi
      intro ht
      have a := (C.flat_edge ht).1
      simp [dirZMod,rhombIn_one_iff] at a
  obtain ⟨P,he⟩ := hpuz
  refine ⟨I,J,K,filter_subset _ _,filter_subset _ _,filter_subset _ _,P,?_,?_⟩
  · obtain ⟨p,t,ht,ha,hb⟩ := C.separates
    refine ⟨(base p t,t),P.mem_rhombi.mpr ?_⟩
    rw [he,C.edge_base ht.inside.1]
    simp [label,ht,middle,ha,hb]
  · rintro ⟨p,d⟩ h
    exact C.flat_edge (by rw [← he]; exact P.mem_rhombi.mp h)

end Hive.Grid.Cut
