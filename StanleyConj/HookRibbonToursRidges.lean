import StanleyConj.HookRibbonTours

/-!
# The two circuits at a ridge

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §3, Theorem 2 (unpublished).

After changing a contact to a crossing the traversal from the start omits
the interval between its two visits. The second circuit consists of precisely
that interval. The proof only needs a closed tour with unique visits to site
inputs. It does not need a cyclicity assumption about a ridge. For two repairs
we use the geometric input that opposite inputs are on a common joined path.
-/

namespace SymFun.HookRibbon.Circular.Tours.Machine

open Finset

variable {E Z : Type*} [DecidableEq E] (M : Machine E Z)
variable {F G R : Finset E} {x y : E} {b c : Bool}

/-- The component of the start in the traversal with contacts `R`. -/
def Seen (R : Finset E) (x : E) (b : Bool) : Prop :=
  ∃ t, M.visit R t = some (x,b)

/-- Starting just after the crossing at input `(x,b)` one reaches input `(y,c)`.
This only describes crossings at missing sites, so it is used with `x ∉ R`. -/
def LeadsTo (R : Finset E) (x : E) (b : Bool) (y : E) (c : Bool) : Prop :=
  ∃ m : ℕ, M.input ((M.step R)^[m] (M.exit x (!b))) = some (y,c)

/-- The two times `i < j` at which a complete traversal visits `x`,
with input `b` first. -/
structure Visits (F : Finset E) (x : E) (b : Bool) (N i j : ℕ) : Prop where
  closed : M.run F N = M.start
  unique : ∀ y c, ∃! t : ℕ, t < N ∧ M.visit F t = some (y,c)
  lt : i < j
  bound : j < N
  first : M.visit F i = some (x,b)
  second : M.visit F j = some (x,!b)

variable {M} {N i j : ℕ}

/-- Every site of a complete traversal has exactly two visits. -/
theorem Complete.visits (hc : M.Complete F) (x : E) :
    ∃ b N i j, M.Visits F x b N i j := by
  obtain ⟨N, hN, hall⟩ := hc
  obtain ⟨i, ⟨hi, vi⟩, -⟩ := hall x false
  obtain ⟨j, ⟨hj, vj⟩, -⟩ := hall x true
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact ⟨false, N, i, j, hN, hall, lt, hj, vi, vj⟩
  · simp [vi] at vj
  · exact ⟨true, N, j, i, hN, hall, gt, hi, vj, vi⟩

/-- Inside one traversal no input occurs at two times. -/
theorem Visits.time_eq (v : M.Visits F x b N i j) {s t : ℕ} (hs : s < N) (ht : t < N)
    (vs : M.visit F s = some (y,c)) (vt : M.visit F t = some (y,c)) : s = t :=
  (v.unique y c).unique ⟨hs,vs⟩ ⟨ht,vt⟩

/-- Either of the recorded times is forced at an occurrence of the given site. -/
theorem Visits.eq_or_eq (v : M.Visits F x b N i j) {t : ℕ} (ht : t < N)
    (w : M.visit F t = some (x,c)) : t = i ∨ t = j := by
  by_cases h : c = b
  · subst c
    exact .inl (v.time_eq ht (v.lt.trans v.bound) w v.first)
  · have e : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact .inr (v.time_eq ht v.bound w v.second)

/-- The sign at the contact is the first of the two input bits. -/
theorem Visits.negative_iff (v : M.Visits F x b N i j) : M.Negative F x ↔ b = true := by
  apply M.negative_iff_of_first v.first
  intro t ht c w
  have := v.lt
  have := v.eq_or_eq (ht.trans (v.lt.trans v.bound)) w
  omega

/-- Changing the contact at `x` has no effect on any other step. -/
theorem Visits.unchanged (v : M.Visits F x b N i j) {t : ℕ} (ht : t < N)
    (hi : t ≠ i) (hj : t ≠ j) :
    M.step (F.erase x) (M.run F t) = M.run F (t+1) := by
  rw [run_succ]
  unfold step
  cases he : M.input (M.run F t) with
  | none => rfl
  | some p =>
    obtain ⟨y,c⟩ := p
    have h : y ≠ x := by
      rintro rfl
      exact (v.eq_or_eq ht he).elim hi hj
    simp [bit, h]

/-- The crossing after deletion goes from the first input to the successor
of the second one. -/
theorem Visits.jump (v : M.Visits F x b N i j) (hx : x ∈ F) :
    M.step (F.erase x) (M.run F i) = M.run F (j+1) := by
  have vi := v.first
  have vj := v.second
  unfold visit at vi vj
  rw [run_succ]
  simp [step, vi, vj, bit, hx]

/-- After deletion the traversal from the start retains exactly the original
prefix through the first visit. -/
theorem Visits.prefix_eq (v : M.Visits F x b N i j) {t : ℕ} (ht : t ≤ i) :
    M.run (F.erase x) t = M.run F t := by
  have := v.lt
  have := v.bound
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih (by omega), v.unchanged (by omega) (by omega) (by omega)]

/-- The circuit from the start stays outside the time interval `(i,j]`. -/
theorem Visits.outside (v : M.Visits F x b N i j) (hx : x ∈ F) (k : ℕ) :
    ∃ t < N, (t ≤ i ∨ j < t) ∧ M.run (F.erase x) k = M.run F t := by
  have := v.lt
  have := v.bound
  induction k with
  | zero => exact ⟨0, by omega, .inl (Nat.zero_le _), rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, hout, e⟩ := ih
    rw [run_succ, e]
    have wrap : ∀ u ≤ N, (u ≤ i ∨ j < u) →
        ∃ t < N, (t ≤ i ∨ j < t) ∧ M.run F u = M.run F t := by
      intro u hu h
      rcases hu.eq_or_lt with rfl | lt
      · exact ⟨0, by omega, .inl (Nat.zero_le _), v.closed⟩
      · exact ⟨u, lt, h, rfl⟩
    by_cases h : t = i
    · subst t
      rw [v.jump hx]
      exact wrap _ (by omega) (by omega)
    · rw [v.unchanged ht h (by omega)]
      exact wrap _ (by omega) (by omega)

/-- The circuit starting just after the second crossing stays in `(i,j]`. -/
theorem Visits.inside (v : M.Visits F x b N i j) (hx : x ∈ F) (k : ℕ) :
    ∃ t, i < t ∧ t ≤ j ∧
      (M.step (F.erase x))^[k] (M.exit x (!(!b))) = M.run F t := by
  have vi := v.first
  have vj := v.second
  unfold visit at vi vj
  have := v.lt
  have := v.bound
  have base : M.exit x (!(!b)) = M.run F (i+1) := by
    rw [run_succ]
    simp [step, vi, bit, hx]
  induction k with
  | zero => exact ⟨i+1, by omega, by omega, base⟩
  | succ k ih =>
    obtain ⟨t, ht, hle, e⟩ := ih
    rw [Function.iterate_succ_apply', e]
    rcases hle.eq_or_lt with rfl | lt
    · refine ⟨i+1, by omega, by omega, ?_⟩
      rw [← base]
      simp [step, vj, bit]
    · exact ⟨t+1, by omega, by omega, v.unchanged (by omega) (by omega) (by omega)⟩

/-- A crossing in the first circuit leads only to inputs in that circuit. -/
theorem Seen.leadsTo (h : M.Seen R x b) (hx : x ∉ R) (l : M.LeadsTo R x b y c) :
    M.Seen R y c := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k, hk⟩ := l
  unfold visit at ht
  refine ⟨k + (t+1), ?_⟩
  unfold visit run
  rw [Function.iterate_add_apply]
  change M.input ((M.step R)^[k] (M.run R (t+1))) = _
  rw [run_succ]
  simpa [step, ht, bit, hx] using hk

/-- The first input, and only that input of the deleted contact, belongs to
the circuit of the start. -/
theorem Visits.seen_iff (v : M.Visits F x b N i j) (hx : x ∈ F) :
    M.Seen (F.erase x) x c ↔ b = c := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht, hout, e⟩ := v.outside hx k
    rw [visit, e] at hk
    rcases v.eq_or_eq ht hk with rfl | rfl
    · exact (congrArg Prod.snd (Option.some.inj (v.first.symm.trans hk)))
    · have := v.lt
      omega
  · rintro rfl
    exact ⟨i, by rw [visit, v.prefix_eq le_rfl]; exact v.first⟩

/-- At a deleted contact membership in the start circuit is constant along
a path in the ridge, in either direction. -/
theorem Visits.seen_iff_of_leadsTo (v : M.Visits F x b N i j) (hx : x ∈ F)
    {a : Bool} (l : M.LeadsTo (F.erase x) x a y c) :
    M.Seen (F.erase x) x a ↔ M.Seen (F.erase x) y c := by
  refine ⟨fun h => h.leadsTo (notMem_erase _ _) l, ?_⟩
  rw [v.seen_iff hx]
  rintro ⟨k, hk⟩
  by_contra ne
  have h : a = !b := by cases b <;> cases a <;> simp_all
  subst a
  obtain ⟨m, hm⟩ := l
  obtain ⟨s, hs, ho, e⟩ := v.outside hx k
  obtain ⟨t, ht, hj, e'⟩ := v.inside hx m
  rw [visit, e] at hk
  rw [e'] at hm
  have := v.bound
  have := v.time_eq hs (show t < N by omega) hk hm
  omega

/-- The two possible repairs share a path at opposite inputs. The first
or second crossing may occur earlier along that path. This is the path
condition of the one-label case and the triangle table of §3. -/
def OppositePath (M : Machine E Z) (R : Finset E) (x y : E) : Prop :=
  ∃ c : Bool, M.LeadsTo R x c y (!c) ∨ M.LeadsTo R y (!c) x c

/-- **Opposite signs**, Theorem 2. If opposite inputs of two repairs lie on
a common path in the ridge, exactly one of the contacts is negative. -/
theorem opposite_signs (hf : M.Complete F) (hg : M.Complete G)
    (hx : x ∈ F) (hy : y ∈ G) (e : F.erase x = G.erase y)
    (path : M.OppositePath (F.erase x) x y) :
    M.Negative F x ↔ ¬ M.Negative G y := by
  obtain ⟨b, N, i, j, v⟩ := hf.visits x
  obtain ⟨d, N', i', j', w⟩ := hg.visits y
  obtain ⟨c, l⟩ := path
  have eq : M.Seen (F.erase x) x c ↔ M.Seen (G.erase y) y (!c) := by
    rcases l with h | h
    · rw [← e]
      exact v.seen_iff_of_leadsTo hx h
    · rw [e] at h ⊢
      exact (w.seen_iff_of_leadsTo hy h).symm
  rw [v.seen_iff hx, w.seen_iff hy] at eq
  rw [v.negative_iff, w.negative_iff]
  cases b <;> cases d <;> cases c <;> simp_all

end SymFun.HookRibbon.Circular.Tours.Machine
