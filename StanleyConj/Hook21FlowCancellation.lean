import StanleyConj.Hook21FlowTriangulation

/-!
# Cancellation inside the bounded hook polytope

This is our finite argument for the cleared form of Mickler's
`thm:triexpansion`. With the through margins written on their unique
open face, let T be the sum of that coefficient table and the direct
mask. We may toggle a direct edge whenever T has entry at least two
there. We prove cancellation for *every* function of the total margins
and the number of occupied through endpoints. In particular, the proof
works separately in each margin fibre. It makes no assertion about the
differentials in a free resolution.

See `notes/inprogress/macdonald_flow_polytope/hook_triangulation.md`.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- A table of combined multiplicities and its direct mask. The table is
computed from the triangulation, independently of a return witness. -/
abbrev Marking (n : ℕ) := (Box n → ℤ) × Finset (Box n)

/-- The through coefficients left after removing the direct edges. -/
def through (a : Marking n) : Box n → ℤ := a.1 - bits a.2

/-- Forget the choice of triangulation and read the actual forward flow. -/
def decode (a : Marking n) : Flow n 1 1 := assemble (bits a.2) (boundary (through a))

/-- The table T records the total margins. -/
theorem totals (a : Marking n) :
    boundary (bits a.2) + boundary (through a) = boundary a.1 := by
  rw [← boundary_add, through, add_sub_cancel]

/-- Total margins agree with the margins used in the full lattice sum. -/
theorem margins_decode (a : Marking n) : margins (decode a) = boundary a.1 := by
  rw [decode, margins_assemble, totals]

/-- The mask sign changes when an occupied direct edge is exchanged
for an extra copy of the same through root. -/
def flip {ι : Type} [DecidableEq ι] (P : Finset ι) (e : ι) : Finset ι :=
  if e ∈ P then P.erase e else insert e P

/-- Flipping twice restores the mask. -/
theorem flip_twice {ι : Type} [DecidableEq ι] (P : Finset ι) (e : ι) :
    flip (flip P e) e = P := by
  by_cases h : e ∈ P <;> simp [flip,h]

/-- Toggling one bit changes the parity of the cardinality. -/
theorem flip_sign {K : Type} [Ring K] (P : Finset (Box n)) (e : Box n) :
    (-1 : K) ^ (flip P e).card = -(-1 : K) ^ P.card := by
  unfold flip
  split
  · rename_i h
    conv_rhs => rw [← card_erase_add_one h, pow_succ]
    simp
  · rename_i h
    rw [card_insert_of_notMem h, pow_succ, mul_neg_one]

/-- A repeated root is an entry of T of multiplicity at least two. -/
def Repeated (T : Box n → ℤ) : Prop := ∃ e, 1 < T e

open Classical in
/-- Choose a repeated edge using T alone. Both members of a pair make
the same choice. On a table without repetitions this is the identity. -/
def partner (a : Marking n) : Marking n :=
  (a.1, if h : Repeated a.1 then flip a.2 h.choose else a.2)

/-- The selected exchange leaves T unchanged. -/
@[simp] theorem partner_table (a : Marking n) : (partner a).1 = a.1 := rfl

/-- The exchange is an involution. -/
theorem partner_partner (a : Marking n) : partner (partner a) = a := by
  by_cases h : Repeated a.1 <;> simp [partner,h,flip_twice]

/-- There are no fixed points among the repeated tables. -/
theorem partner_ne {a : Marking n} (h : Repeated a.1) : partner a ≠ a := by
  intro he
  have hf := congrArg Prod.snd he
  simp only [partner,dite_eq_left h] at hf
  have hm : h.choose ∈ flip a.2 h.choose ↔ h.choose ∉ a.2 := by
    by_cases hh : h.choose ∈ a.2 <;> simp [flip,hh]
  rw [hf] at hm
  exact iff_not_self hm

/-- Nonnegativity and the entire open support are preserved. At the
chosen edge, both possible through multiplicities are strictly positive. -/
theorem through_partner (a : Marking n) (ha : ∀ e, 0 ≤ through a e) :
    (∀ e, 0 ≤ through (partner a) e) ∧ support (through (partner a)) = support (through a) := by
  by_cases h : Repeated a.1
  · have step (e : Box n) :
        0 ≤ through (partner a) e ∧ (0 < through (partner a) e ↔ 0 < through a e) := by
      by_cases he : e = h.choose
      · subst e
        have hh := h.choose_spec
        simp only [through,Pi.sub_apply,partner_table,bits]
        split_ifs <;> omega
      · have hb : bits (partner a).2 e = bits a.2 e := by
          by_cases ht : h.choose ∈ a.2 <;> simp [partner,h,flip,ht,bits,he]
        simp only [through,Pi.sub_apply,partner_table,hb]
        exact ⟨ha e,trivial⟩
    exact ⟨fun e => (step e).1, Finset.ext fun e => by simpa using (step e).2⟩
  · simpa [partner,h] using ha

namespace Triangulation
variable (D : Triangulation n)

/-- Exactly the constraints left in triangulation coordinates. -/
def Valid (a : Marking n) : Prop :=
  D.OnFace (through a) ∧ Attainable (boundary a.1)

/-- Feasibility in the original polytope follows from the two constraints. -/
theorem decode_mem {a : Marking n} (ha : D.Valid a) : decode a ∈ flows n 1 1 := by
  rw [decode,mem_flows_assemble,totals]
  exact ⟨boundary_inCone ha.1.1,ha.2⟩

/-- The exchange stays in the same open face and in the bounded polytope. -/
theorem valid_partner {a : Marking n} (ha : D.Valid a) : D.Valid (partner a) := by
  obtain ⟨hl,he⟩ := through_partner a ha.1.1
  exact ⟨⟨hl,by rw [he]; exact ha.1.2⟩,ha.2⟩

/-- There is a valid marking for each integral forward flow. -/
theorem exists_marking {f : Flow n 1 1} (hf : f ∈ flows n 1 1) :
    ∃ a, D.Valid a ∧ decode a = f := by
  obtain ⟨P,m,rfl⟩ := exists_assemble hf
  obtain ⟨hm,ht⟩ := (mem_flows_assemble P m).mp hf
  obtain ⟨t,⟨ha,rfl⟩,_⟩ := D.mickler2026_open_face_lattice_partition hm
  refine ⟨(bits P + t,P),?_,?_⟩
  · simpa [Valid,through,boundary_add] using And.intro ha ht
  · simp [decode,through]

/-- On valid markings decoding is injective. -/
theorem decode_inj {a b : Marking n} (ha : D.Valid a) (hb : D.Valid b)
    (he : decode a = decode b) : a = b := by
  have hh : (bits a.2,boundary (through a)) = (bits b.2,boundary (through b)) :=
    (coordinates n ℤ).injective he
  have hp := bits_injective (congrArg Prod.fst hh)
  have ht := D.unique ha.1 hb.1 (congrArg Prod.snd hh)
  unfold through at ht
  rw [hp] at ht
  exact Prod.ext (sub_left_inj.mp ht) hp

/-- Finite enumeration of the valid markings by the original flows. -/
def markings : Finset (Marking n) :=
  (flows n 1 1).attach.image fun f => (D.exists_marking f.property).choose

/-- The enumeration includes all and only valid markings. -/
@[simp] theorem mem_markings (a : Marking n) : a ∈ D.markings ↔ D.Valid a := by
  rw [markings,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact (D.exists_marking f.property).choose_spec.1
  · intro ha
    have h := D.decode_mem ha
    exact ⟨⟨decode a,h⟩,mem_attach _ _,D.decode_inj
      (D.exists_marking h).choose_spec.1 ha (D.exists_marking h).choose_spec.2⟩

/-- Reindex an arbitrary finite lattice sum by marked tables. -/
theorem sum_markings {K : Type} [AddCommMonoid K] (f : Flow n 1 1 → K) :
    ∑ a ∈ D.markings, f (decode a) = ∑ x ∈ flows n 1 1, f x := by
  refine sum_bij (fun a _ => decode a) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a ha => D.decode_mem ((D.mem_markings _).mp ha)
  · exact fun a ha b hb => D.decode_inj ((D.mem_markings _).mp ha) ((D.mem_markings _).mp hb)
  · intro f hf
    obtain ⟨a,ha,he⟩ := D.exists_marking hf
    exact ⟨a,(D.mem_markings _).mpr ha,he⟩

/-- A face and a subset of the complementary boxes. Each box of the
face contributes one through unit and the others in P contribute directly. -/
def simple (G P : Finset (Box n)) : Marking n := (bits P + bits G, P)

/-- The through table of a simple marking has unit entries on G. -/
@[simp] theorem through_simple (G P : Finset (Box n)) :
    through (simple G P) = bits G := by simp [simple,through]

/-- When P avoids G, the union is a binary return witness. -/
theorem simple_valid {G P : Finset (Box n)} (hg : G ∈ D.faces) (hp : P ⊆ univ \ G) :
    D.Valid (simple G P) ∧ ¬ Repeated (simple G P).1 := by
  have ht : (simple G P).1 = bits (P ∪ G) := by
    funext e
    have hx : e ∈ P → e ∉ G := fun h => (mem_sdiff.mp (hp h)).2
    simp only [simple,Pi.add_apply,bits,mem_union]
    split_ifs <;> grind
  rw [Valid,ht,through_simple]
  refine ⟨⟨⟨fun e => by unfold bits; split <;> decide, by rwa [support_bits]⟩,
    attainable_bits _⟩, ?_⟩
  rintro ⟨e,he⟩
  unfold bits at he
  split at he <;> omega

/-- Without a repeated root the through support and the mask are disjoint,
and the through multiplicity is one at every occupied box. -/
theorem simple_of_not_repeated {a : Marking n} (ha : D.Valid a) (hr : ¬ Repeated a.1) :
    a.2 ⊆ univ \ support (through a) ∧ simple (support (through a)) a.2 = a := by
  have h (e : Box n) : a.1 e ≤ 1 := le_of_not_gt fun he => hr ⟨e,he⟩
  constructor
  · intro e he
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simpa [through,bits,he] using h e
  · refine Prod.ext (funext fun e => ?_) rfl
    have hh := h e
    have hn := ha.1.1 e
    change a.1 e - bits a.2 e ≥ 0 at hn
    change bits a.2 e + bits (support (through a)) e = a.1 e
    by_cases h : e ∈ support (through a)
    · rw [show bits (support (through a)) e = 1 from ite_eq_left h]
      rw [mem_support,through,Pi.sub_apply] at h
      have : 0 ≤ bits a.2 e := by unfold bits; split <;> decide
      omega
    · rw [show bits (support (through a)) e = 0 from ite_eq_right h]
      simp only [mem_support,through,Pi.sub_apply] at h
      omega

variable {K : Type} [CommRing K]

/-- The signed contribution of a marking with an arbitrary weight W
depending on its total margins and occupied through endpoints. -/
def signedTerm (W : Margins n → ℕ → K) (a : Marking n) : K :=
  (-1) ^ a.2.card * W (boundary a.1) (vertices (support (through a)))

open Classical in
/-- Cancellation of all repeated tables. The choice of edge is a
function of T, so interchanging the two labels gives the same pair. -/
theorem repeated_sum_zero (W : Margins n → ℕ → K) :
    ∑ a ∈ D.markings with Repeated a.1, signedTerm W a = 0 := by
  apply sum_involution (fun a _ => partner a)
  · intro a ha
    obtain ⟨hm,hr⟩ := mem_filter.mp ha
    have ht := (through_partner a ((D.mem_markings _).mp hm).1.1).2
    unfold signedTerm
    rw [ht,partner_table,show (partner a).2 = flip a.2 hr.choose by simp [partner,hr],
      flip_sign,neg_mul,add_neg_cancel]
  · exact fun _ ha _ => partner_ne (mem_filter.mp ha).2
  · intro a ha
    obtain ⟨hm,hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(D.mem_markings _).mpr (D.valid_partner ((D.mem_markings _).mp hm)),hr⟩
  · exact fun a _ => partner_partner a

open Classical in
/-- The bounded signed sum reduces to the faces of any triangulation
and the subsets of their complements. W may select a single total margin. -/
theorem sum_eq_faces (W : Margins n → ℕ → K) :
    ∑ a ∈ D.markings, signedTerm W a =
      ∑ G ∈ D.faces, ∑ P ∈ (univ \ G).powerset,
        (-1) ^ P.card * W (boundary (bits P + bits G)) (vertices G) := by
  rw [← sum_filter_add_sum_filter_not _ (fun a => Repeated a.1),D.repeated_sum_zero,zero_add]
  symm
  rw [sum_sigma']
  refine sum_bij (fun p _ => simple p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hg,hp⟩ := mem_sigma.mp hp
    obtain ⟨hv,hn⟩ := D.simple_valid hg (mem_powerset.mp hp)
    exact mem_filter.mpr ⟨(D.mem_markings _).mpr hv,hn⟩
  · rintro ⟨G,P⟩ _ ⟨H,Q⟩ _ he
    have hg := congrArg (fun a => support (through a)) he
    have hp := congrArg Prod.snd he
    simp only [through_simple,support_bits] at hg
    change P = Q at hp
    subst H Q
    rfl
  · intro a ha
    obtain ⟨hm,hr⟩ := mem_filter.mp ha
    have hv := (D.mem_markings _).mp hm
    obtain ⟨hp,he⟩ := D.simple_of_not_repeated hv hr
    exact ⟨⟨_,_⟩,mem_sigma.mpr ⟨hv.1.2,mem_powerset.mpr hp⟩,he⟩
  · rintro ⟨G,P⟩ _
    simp only [signedTerm,through_simple,support_bits]
    rfl

end Triangulation
end MacdonaldFlow.Hook
