import StanleyConj.Hook21FlowTriangulation

/-!
# Cancellation inside the bounded hook polytope

Notation is as in `Hook21FlowPolytope` and `Hook21FlowTriangulation`. Fix a triangulation D of
∇ₙ in Lean's sense.

* A marking (T,P) consists of an integral table T on E, the combined table, and a set P of
  boxes, the direct mask (`Marking`). Its through table is T − 1_P (`through`).
* The flow of (T,P) is the flow of 𝒫_{n,1,1} with direct table 1_P and through margins
  ∂(T − 1_P) (`decode`). Its total margins are ∂T.
* (T,P) is valid for D when its through table is on a face of D and ∂T is attainable
  (`Triangulation.Valid`).
* A box e is repeated in T when T(e) ≥ 2 (`Repeated`).

By `Triangulation.mickler2026_open_face_lattice_partition` each lattice point of 𝒫_{n,1,1} is
the flow of exactly one valid marking (`Triangulation.sum_markings`). If T has a repeated box,
choose one as a function of T alone and toggle its membership in P. The through table changes
by one at that box and stays positive there, so its support is unchanged, while |P| changes by
one. This is a sign-reversing involution on the valid markings with a repeated box
(`Triangulation.repeated_sum_zero`). The other valid markings are the markings
(1_P + 1_G, P) of a face G of D and a mask P disjoint from G (`Triangulation.sum_eq_faces`).

The cancellation holds for every weight W(∂T, h) of the total margins and of the number
h = #V(supp(T − 1_P)) of rows and columns met by the through table, so it holds separately in
each fibre of fixed total margins. It makes no assertion about the differentials of a free
resolution; `Hook21FlowMatching` treats those.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`). This finite argument
for the cleared form of `thm:triexpansion` is ours. The manuscript proves `thm:triexpansion` by
regrouping an absolutely convergent series. See
`notes/inprogress/macdonald_flow_polytope/hook_triangulation.md`, §3.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- A marking (T,P): an integral table T on E, the combined table, and a set P of boxes, the
direct mask. In a valid marking T is the sum of 1_P and the table of the through margins on a
face of D, so T does not depend on a choice of return table. -/
abbrev Marking (n : ℕ) := (Box n → ℤ) × Finset (Box n)

/-- The through table T − 1_P of a marking (T,P). -/
def through (a : Marking n) : Box n → ℤ := a.1 - bits a.2

/-- The flow of a marking (T,P): the forward flow with direct table 1_P and through margins
∂(T − 1_P). It does not depend on D. -/
def decode (a : Marking n) : Flow n 1 1 := assemble (bits a.2) (boundary (through a))

/-- For a marking (T,P), ∂1_P + ∂(T − 1_P) = ∂T. -/
theorem totals (a : Marking n) :
    boundary (bits a.2) + boundary (through a) = boundary a.1 := by
  rw [← boundary_add, through, add_sub_cancel]

/-- The sink and source margins of the flow of a marking (T,P) are ∂T. -/
theorem margins_decode (a : Marking n) : margins (decode a) = boundary a.1 := by
  rw [decode, margins_assemble, totals]

/-- The symmetric difference P △ {e}: remove e if e ∈ P and insert e otherwise. In a marking
it exchanges the direct edge at e for one more unit of the through table at e, or the
reverse. -/
def flip {ι : Type} [DecidableEq ι] (P : Finset ι) (e : ι) : Finset ι :=
  if e ∈ P then P.erase e else insert e P

/-- Toggling e twice gives back P. -/
theorem flip_twice {ι : Type} [DecidableEq ι] (P : Finset ι) (e : ι) :
    flip (flip P e) e = P := by
  by_cases h : e ∈ P <;> simp [flip,h]

/-- Toggling one box changes the sign: (−1)^{|P △ {e}|} = −(−1)^{|P|}. -/
theorem flip_sign {K : Type} [Ring K] (P : Finset (Box n)) (e : Box n) :
    (-1 : K) ^ (flip P e).card = -(-1 : K) ^ P.card := by
  unfold flip
  split
  · rename_i h
    conv_rhs => rw [← card_erase_add_one h, pow_succ]
    simp
  · rename_i h
    rw [card_insert_of_notMem h, pow_succ, mul_neg_one]

/-- The table T has a repeated box when T(e) ≥ 2 for some box e. -/
def Repeated (T : Box n → ℤ) : Prop := ∃ e, 1 < T e

open Classical in
/-- The partner of a marking (T,P). If T has a repeated box, toggle P at a repeated box chosen
as a function of T alone; otherwise the partner is the marking itself. Since the choice
depends only on T, a marking and its partner choose the same box. -/
def partner (a : Marking n) : Marking n :=
  (a.1, if h : Repeated a.1 then flip a.2 h.choose else a.2)

/-- A marking and its partner have the same combined table. -/
@[simp] theorem partner_table (a : Marking n) : (partner a).1 = a.1 := rfl

/-- Taking the partner twice gives back the marking. -/
theorem partner_partner (a : Marking n) : partner (partner a) = a := by
  by_cases h : Repeated a.1 <;> simp [partner,h,flip_twice]

/-- A marking whose combined table has a repeated box differs from its partner. -/
theorem partner_ne {a : Marking n} (h : Repeated a.1) : partner a ≠ a := by
  intro he
  have hf := congrArg Prod.snd he
  simp only [partner,dite_eq_left h] at hf
  have hm : h.choose ∈ flip a.2 h.choose ↔ h.choose ∉ a.2 := by
    by_cases hh : h.choose ∈ a.2 <;> simp [flip,hh]
  rw [hf] at hm
  exact iff_not_self hm

/-- If the through table of a marking is nonnegative, so is that of its partner, and the two
through tables have the same support. At the chosen box both through entries are
positive. -/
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

/-- A marking (T,P) is valid for D when its through table T − 1_P is on a face of D and the
total margins ∂T are attainable. -/
def Valid (a : Marking n) : Prop :=
  D.OnFace (through a) ∧ Attainable (boundary a.1)

/-- The flow of a valid marking is a lattice point of 𝒫_{n,1,1}. -/
theorem decode_mem {a : Marking n} (ha : D.Valid a) : decode a ∈ flows n 1 1 := by
  rw [decode,mem_flows_assemble,totals]
  exact ⟨boundary_inCone ha.1.1,ha.2⟩

/-- The partner of a valid marking is valid. Its through table has the same support, hence is
on the same face, and its total margins are unchanged. -/
theorem valid_partner {a : Marking n} (ha : D.Valid a) : D.Valid (partner a) := by
  obtain ⟨hl,he⟩ := through_partner a ha.1.1
  exact ⟨⟨hl,by rw [he]; exact ha.1.2⟩,ha.2⟩

/-- Every lattice point of 𝒫_{n,1,1} is the flow of a valid marking. Take its direct mask P
and T := 1_P + t, where t is the integral table of its through margins on a face of D. -/
theorem exists_marking {f : Flow n 1 1} (hf : f ∈ flows n 1 1) :
    ∃ a, D.Valid a ∧ decode a = f := by
  obtain ⟨P,m,rfl⟩ := exists_assemble hf
  obtain ⟨hm,ht⟩ := (mem_flows_assemble P m).mp hf
  obtain ⟨t,⟨ha,rfl⟩,_⟩ := D.mickler2026_open_face_lattice_partition hm
  refine ⟨(bits P + t,P),?_,?_⟩
  · simpa [Valid,through,boundary_add] using And.intro ha ht
  · simp [decode,through]

/-- Two valid markings with the same flow are equal. -/
theorem decode_inj {a b : Marking n} (ha : D.Valid a) (hb : D.Valid b)
    (he : decode a = decode b) : a = b := by
  have hh : (bits a.2,boundary (through a)) = (bits b.2,boundary (through b)) :=
    (coordinates n ℤ).injective he
  have hp := bits_injective (congrArg Prod.fst hh)
  have ht := D.unique ha.1 hb.1 (congrArg Prod.snd hh)
  unfold through at ht
  rw [hp] at ht
  exact Prod.ext (sub_left_inj.mp ht) hp

/-- The finite set of valid markings: the image of the lattice points of 𝒫_{n,1,1} under a
choice of valid marking for each. -/
def markings : Finset (Marking n) :=
  (flows n 1 1).attach.image fun f => (D.exists_marking f.property).choose

/-- A marking belongs to this finite set if and only if it is valid. -/
@[simp] theorem mem_markings (a : Marking n) : a ∈ D.markings ↔ D.Valid a := by
  rw [markings,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact (D.exists_marking f.property).choose_spec.1
  · intro ha
    have h := D.decode_mem ha
    exact ⟨⟨decode a,h⟩,mem_attach _ _,D.decode_inj
      (D.exists_marking h).choose_spec.1 ha (D.exists_marking h).choose_spec.2⟩

/-- For every function f on flows, the sum of f over the flows of the valid markings equals
the sum of f over the lattice points of 𝒫_{n,1,1}. -/
theorem sum_markings {K : Type} [AddCommMonoid K] (f : Flow n 1 1 → K) :
    ∑ a ∈ D.markings, f (decode a) = ∑ x ∈ flows n 1 1, f x := by
  refine sum_bij (fun a _ => decode a) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a ha => D.decode_mem ((D.mem_markings _).mp ha)
  · exact fun a ha b hb => D.decode_inj ((D.mem_markings _).mp ha) ((D.mem_markings _).mp hb)
  · intro f hf
    obtain ⟨a,ha,he⟩ := D.exists_marking hf
    exact ⟨a,(D.mem_markings _).mpr ha,he⟩

/-- The marking (1_P + 1_G, P) of two sets G and P of boxes. Its through table is 1_G. -/
def simple (G P : Finset (Box n)) : Marking n := (bits P + bits G, P)

/-- The through table of the marking (1_P + 1_G, P) is 1_G. -/
@[simp] theorem through_simple (G P : Finset (Box n)) :
    through (simple G P) = bits G := by simp [simple,through]

/-- If G is a face of D and P is disjoint from G, then the marking (1_P + 1_G, P) is valid and
its combined table has no repeated box. The combined table 1_{P ∪ G} has entries in {0,1}, so
∂1_{P ∪ G} is attainable. -/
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

/-- If a valid marking (T,P) has no repeated box, then P is disjoint from
G := supp(T − 1_P) and (T,P) = (1_P + 1_G, P). In particular the through table equals 1 at
every box of G. -/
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

/-- The signed term (−1)^{|P|} · W(∂T, #V(supp(T − 1_P))) of a marking (T,P), for a weight W
of the total margins and of the number of rows and columns met by the through table. -/
def signedTerm (W : Margins n → ℕ → K) (a : Marking n) : K :=
  (-1) ^ a.2.card * W (boundary a.1) (vertices (support (through a)))

open Classical in
/-- For every weight W, the signed terms of the valid markings with a repeated box sum to
zero. The partner map is a sign-reversing involution on these markings that preserves ∂T and
the support of the through table. -/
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
/-- For every weight W, the signed terms of the valid markings sum to
    Σ_{G ∈ D} Σ_{P ⊆ E∖G} (−1)^{|P|} · W(∂(1_P + 1_G), #V(G)).
The markings with a repeated box cancel, and the others are the markings (1_P + 1_G, P) with G
a face and P disjoint from G. A weight W supported on a single value of ∂T gives the identity
in one fibre of total margins. -/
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
