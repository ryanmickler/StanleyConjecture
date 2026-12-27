import StanleyConj.HookRibbonConnectedPaths

/-!
# Exchanges with a fixed output, and changes at a cut

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §2, Lemma 2 and §5. For lifting we need the
output fixed at *each step*. The conclusion of `reduced_connected` records only
exchanges. We use the same first-difference argument and `exists_exch` to record the
output along the chain. Projecting that chain to the cut gives steps that transpose two
names and change inversion count by one, or keep the cut order unchanged.
-/

namespace SymFun.HookRibbon.Words

open Relation

variable {m : ℕ} {U V : List (Fin m)} {L R : List (Fin m × Bool)}
  {u v d : Equiv.Perm (Fin (m + 1))}

/-- Exchange one set and one clear flag without changing the output. -/
def FixedExch (L R : List (Fin m × Bool)) : Prop := Exch L R ∧ out L = out R

/-- An exchange keeps the total number of set flags. -/
theorem Exch.flags_eq (h : Exch L R) : flags L = flags R := by
  obtain ⟨A, B, C, x, y, f, rfl, rfl⟩ := h
  cases f <;> simp <;> omega

/-- A fixed-output exchange stays in the same set of reduced realizations. -/
theorem Realizes.exchange (h : Realizes U u L) (he : FixedExch L R) : Realizes U u R := by
  unfold Realizes
  rw [← he.1.map_fst, ← he.2, ← he.1.flags_eq]
  exact h

/-- The first-difference algorithm keeps the output fixed at each step, even when
reducedness is measured from a given initial order. -/
theorem fixed_connected_from {π : Equiv.Perm (Fin (m + 1))}
    (hL : L.map Prod.fst = U) (hR : R.map Prod.fst = U) (ho : out L = out R)
    (hl : RedFrom π L) (hr : RedFrom π R) : ReflTransGen FixedExch L R := by
  induction U generalizing L R π with
  | nil =>
    simp only [List.map_eq_nil_iff] at hL hR
    rw [hL, hR]
  | cons i U ih =>
    have same : ∀ (f : Bool) {A B : List (Fin m × Bool)}, A.map Prod.fst = U →
        B.map Prod.fst = U → out ((i, f) :: A) = out ((i, f) :: B) →
        RedFrom π ((i, f) :: A) → RedFrom π ((i, f) :: B) →
        ReflTransGen FixedExch ((i, f) :: A) ((i, f) :: B) := by
      intro f A B ha hb he h₁ h₂
      rw [out_cons, out_cons] at he
      refine ReflTransGen.lift (fun X => (i, f) :: X) ?_ _ _
        (ih ha hb (mul_left_cancel he) h₁.tail h₂.tail)
      exact fun _ _ h => ⟨h.1.cons _, by rw [out_cons, out_cons, h.2]⟩
    have diff : ∀ {A B : List (Fin m × Bool)}, A.map Prod.fst = U →
        B.map Prod.fst = U → out ((i, false) :: A) = out ((i, true) :: B) →
        RedFrom π ((i, false) :: A) → RedFrom π ((i, true) :: B) →
        ReflTransGen FixedExch ((i, false) :: A) ((i, true) :: B) := by
      intro A B ha hb he h₁ h₂
      obtain ⟨C, hx, hc, hf⟩ := exists_exch he h₂
      have hm : C.map Prod.fst = U := by simpa [ha] using hx.map_fst.symm
      refine .head ⟨hx, hc.symm⟩ (same true hm hb (hc.trans he) ?_ h₂)
      unfold RedFrom
      rw [hc, hf]
      exact h₁
    obtain ⟨⟨x, f⟩, A, rfl, rfl, ha⟩ := List.map_eq_cons_iff.mp hL
    obtain ⟨⟨y, g⟩, B, rfl, hxy, hb⟩ := List.map_eq_cons_iff.mp hR
    change y = x at hxy
    subst y
    cases f <;> cases g
    · exact same false ha hb ho hl hr
    · exact diff ha hb ho hl hr
    · have rev := ReflTransGen.swap _ _ (diff hb ha ho.symm hr hl)
      exact ReflTransGen.mono (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) _ _ rev
    · exact same true ha hb ho hl hr

/-- The reduced realizations of a fixed output are connected by exchanges whose
endpoints both realize that output. -/
theorem Realizes.connected (hl : Realizes U u L) (hr : Realizes U u R) :
    ReflTransGen (fun A B => Realizes U u A ∧ Realizes U u B ∧ Exch A B) L R := by
  have h := fixed_connected_from (π := 1) hl.1 hr.1 (hl.2.1.trans hr.2.1.symm)
    (by simpa [RedFrom] using hl.2.2) (by simpa [RedFrom] using hr.2.2)
  clear hr
  suffices Realizes U u R ∧
      ReflTransGen (fun A B => Realizes U u A ∧ Realizes U u B ∧ Exch A B) L R from this.2
  induction h with
  | refl => exact ⟨hl, .refl⟩
  | tail _ he ih =>
    have hb := ih.1.exchange he
    exact ⟨hb, ih.2.tail ⟨ih.1, hb, he.1⟩⟩

/-- A single deletion clears one set flag without moving any other flag. -/
def Deletes (L R : List (Fin m × Bool)) : Prop :=
  ∃ A i B, L = A ++ (i, true) :: B ∧ R = A ++ (i, false) :: B

/-- A downward step of orders is a transposition lowering inversion count by one. -/
def Down (u v : Equiv.Perm (Fin (m + 1))) : Prop :=
  inv v + 1 = inv u ∧ ∃ a b, v = Equiv.swap a b * u

/-- Deleting one crossing between two reduced realizations gives a downward step.
The names it exchanges are the letters at the swapped positions just before that step. -/
theorem Deletes.down (h : Deletes L R) (hl : inv (out L) = flags L)
    (hr : inv (out R) = flags R) : Down (out L) (out R) := by
  obtain ⟨A, i, B, rfl, rfl⟩ := h
  constructor
  · rw [hl, hr]
    simp
    omega
  · refine ⟨out A i.castSucc, out A i.succ, ?_⟩
    simp only [out_append, out_cons, step, Bool.false_eq_true, ite_false, ite_true, one_mul]
    rw [← mul_assoc (out A) (adj i), adj, Equiv.mul_swap_eq_swap_mul, mul_assoc,
      Equiv.swap_mul_self_mul]

/-- If an exchange changes the prefix output but preserves the total output, it
straddles the cut. The two prefixes differ by one deletion in one direction. -/
theorem Exch.deletes_take (h : Exch L R) (ho : out L = out R) (k : ℕ)
    (hne : out (L.take k) ≠ out (R.take k)) :
    Deletes (L.take k) (R.take k) ∨ Deletes (R.take k) (L.take k) := by
  obtain ⟨A, B, C, x, y, f, rfl, rfl⟩ := h
  have hx : A.length < k := by
    by_contra! hk
    apply hne
    rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hk,
      List.take_append_of_le_length hk]
  have hy : k ≤ A.length + 1 + B.length := by
    by_contra! hk
    have hd : ∀ g : Bool, ((A ++ (x, g) :: B) ++ (y, !g) :: C).drop k =
        C.drop (k - (A.length + B.length + 1) - 1) := by
      intro g
      rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append]
      simp only [List.length_append, List.length_cons]
      rw [show k - (A.length + (B.length + 1)) =
          (k - (A.length + B.length + 1) - 1) + 1 by omega, List.drop_succ_cons]
    apply hne
    apply mul_right_cancel (b := out (C.drop (k - (A.length + B.length + 1) - 1)))
    conv_lhs => rhs; rw [← hd f]
    conv_rhs => rhs; rw [← hd (!f), Bool.not_not]
    rwa [← out_append, ← out_append, List.take_append_drop, List.take_append_drop]
  have ht : ∀ g : Bool, ((A ++ (x, g) :: B) ++ (y, !g) :: C).take k =
      A ++ (x, g) :: B.take (k - A.length - 1) := by
    intro g
    rw [List.take_append_of_le_length (by simp; omega), List.take_append,
      List.take_of_length_le hx.le, show k - A.length = k - A.length - 1 + 1 by omega,
      List.take_succ_cons, Nat.add_sub_cancel]
  cases f
  · exact .inr ⟨_, _, _, ht true, ht false⟩
  · exact .inl ⟨_, _, _, ht true, ht false⟩

/-- Adjacency of intermediate orders for one colour, in either direction. -/
def MiddleStep (U V : List (Fin m)) (d u v : Equiv.Perm (Fin (m + 1))) : Prop :=
  Middle U V d u ∧ Middle U V d v ∧ (Down u v ∨ Down v u)

/-- The intermediate orders on the shortest paths for one colour are connected.
Exchanges entirely in one part keep the order at the cut and can be omitted. -/
theorem Middle.connected (hu : Middle U V d u) (hv : Middle U V d v) :
    ReflTransGen (MiddleStep U V d) u v := by
  obtain ⟨A, ha, rfl⟩ := middle_iff_cut.mp hu
  obtain ⟨B, hb, rfl⟩ := middle_iff_cut.mp hv
  have red : ∀ L, Realizes (U ++ V.reverse) d L →
      inv (out (L.take U.length)) = flags (L.take U.length) := by
    intro L hl
    have hr : RedFrom 1 (L.take U.length ++ L.drop U.length) := by
      simpa [RedFrom] using hl.2.2
    simpa [RedFrom] using hr.append.1
  refine ReflTransGen.lift' (fun L => out (L.take U.length)) ?_ _ _ (ha.connected hb)
  rintro L R ⟨hl, hr, hx⟩
  by_cases he : out (L.take U.length) = out (R.take U.length)
  · change ReflTransGen _ (out (L.take U.length)) (out (R.take U.length))
    rw [he]
  refine .single ⟨middle_iff_cut.mpr ⟨L, hl, rfl⟩, middle_iff_cut.mpr ⟨R, hr, rfl⟩, ?_⟩
  exact (hx.deletes_take (hl.2.1.trans hr.2.1.symm) _ he).imp
    (fun h => h.down (red _ hl) (red _ hr)) (fun h => h.down (red _ hr) (red _ hl))

end SymFun.HookRibbon.Words
