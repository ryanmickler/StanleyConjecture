import StanleyConj.Hook21BddGenerators

/-!
# Attainment of the two costs on integral hook demands

This implements the construction in our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §4. We first handle a zero cover gap by a greedy edge
cover on the full path. Its surplus demands can be paired without
using the missing corner, since otherwise both endpoint demands could
be increased. In the general case we remove all available pivots and
apply the zero-gap construction to the remaining demands.
-/

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {n m : ℕ}

/-- Every list of adjacent edges gives a represented vector of its
incidences with first cost equal to the number of edges. -/
private theorem represents_list (s : List (Vertex (m + 1) × Vertex (m + 1)))
    (hs : ∀ e ∈ s, Represents m (pairVec e.1 e.2) 1 ∧ height (pairVec e.1 e.2) = 1) :
    ∃ w, Represents m w s.length ∧ height w ≤ s.length ∧ ∀ i, coord w i = Path.incidence s i := by
  induction s with
  | nil => exact ⟨0, by simpa using represents_zero m,
      by simp [height_nonpos (m := m) (p := 0) (by rintro (i | j) <;> exact le_rfl)],
      by rintro (i | i) <;> rfl⟩
  | cons e s ih =>
    obtain ⟨w, hw, hb, he⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    obtain ⟨hr, hh⟩ := hs e (by simp)
    refine ⟨pairVec e.1 e.2 + w, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (s.length : ℤ)]
      exact hr.add hw
    · apply (height_add _ _).trans
      rw [hh, List.length_cons, Nat.cast_succ]
      omega
    · intro i
      rw [coord_add, he, pairVec, coord_add, coord_unit, coord_unit]
      rfl

/-- Greedy covering produces a represented full vector above the
prescribed demands, with first cost exactly their independent maximum. -/
theorem covering_vector (p : Demands (m + 1)) :
    ∃ w, Represents m w (height p) ∧ height w ≤ height p ∧ p ≤ w := by
  have hl : 2 ≤ (full m).length := by
    obtain ⟨l, he⟩ := order_head (m := m) (n := m+1) id id
    rw [full, he]
    simp
  have hchain : (full m).IsChain
      (fun i j => Represents m (pairVec i j) 1 ∧ height (pairVec i j) = 1) := by
    obtain ⟨ha, hb⟩ := (order_chain_iff _ id id).mp (full_represents m)
    exact (order_chain_iff _ id id).mpr
      ⟨fun i => ⟨ha i, (edge_heights m).1 i⟩, fun i => ⟨hb i, (edge_heights m).2 i⟩⟩
  obtain ⟨s, hs, he, hc⟩ := Path.greedy (full m) (full_nodup m) hchain hl (coord p)
  obtain ⟨w, hw, hb, h⟩ := represents_list s hs
  rw [he] at hw hb
  have hle (i) : coord p i ≤ coord w i := by rw [h]; exact hc i (mem_full i)
  exact ⟨w, hw, hb, fun i => hle (.inl i), fun i => hle (.inr i)⟩

/-- A nonnegative list of integer demands with positive sum has a
strictly positive entry. -/
private theorem entry_pos {x : Fin n → ℤ} (h : 0 < ∑ i, x i) : ∃ i, 0 < x i := by
  by_contra! he
  exact h.not_ge (sum_nonpos fun i _ => he i)

/-- A balanced nonnegative surplus can be removed by square labels at
zero first cost, provided the two forbidden endpoints do not both have
positive surplus. -/
theorem match_surplus (p : Demands (m + 1)) (hb : Balanced p) (hp : 0 ≤ p)
    (hc : ¬(0 < p.1 (Fin.last m) ∧ 0 < p.2 0)) : Represents m (-p) 0 := by
  have h₁ : ∀ i, 0 ≤ p.1 i := hp.1
  have h₂ : ∀ j, 0 ≤ p.2 j := hp.2
  by_cases h : 0 < total p
  · obtain ⟨i, hi⟩ := entry_pos (x := p.1) h
    obtain ⟨j, hj⟩ := entry_pos (x := p.2) (by rw [← show (∑ i, p.1 i) = ∑ j, p.2 j from hb]; exact h)
    have hij : (i,j) ≠ corner m := by
      intro he
      simp only [corner, Prod.mk.injEq] at he
      exact hc ⟨he.1 ▸ hi, he.2 ▸ hj⟩
    let v : Demands (m+1) := pairVec (.inl i) (.inr j)
    have hv : 0 ≤ v := by
      constructor <;> intro k <;> simp [v, pairVec, unit, Pi.single_apply] <;> split <;> omega
    have hvp : v ≤ p := by
      constructor
      · intro k
        simp only [v, pairVec, unit, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero,
          Pi.single_apply]
        split
        next he => subst k; omega
        next => exact h₁ k
      · intro k
        simp only [v, pairVec, unit, Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add,
          Pi.single_apply]
        split
        next he => subst k; omega
        next => exact h₂ k
    have hv' : Balanced (p - v) := (balanced_sub p (balanced_edge i j)).mpr hb
    have hc' : ¬(0 < (p - v).1 (Fin.last m) ∧ 0 < (p - v).2 0) := by
      have hle : p - v ≤ p := ⟨fun k => sub_le_self _ (hv.1 k), fun k => sub_le_self _ (hv.2 k)⟩
      exact fun ⟨ha, hb⟩ => hc ⟨ha.trans_le (hle.1 _), hb.trans_le (hle.2 _)⟩
    have htotal : total (p - v) = total p - 1 := by
      simp [total, v, pairVec, unit, sum_sub_distrib, Pi.single_apply]
    have hr := match_surplus (p - v) hv' ⟨fun k => sub_nonneg.mpr (hvp.1 k),
      fun k => sub_nonneg.mpr (hvp.2 k)⟩ hc'
    have hs : Represents m (-v) 0 := by
      simpa only [vector, cost, if_neg hij, squareVec] using
        (represents_single (m := m) (.inl (i,j)))
    simpa only [show -(p - v) + -v = -p by abel, add_zero] using hr.add hs
  · have h0 : total p = 0 := le_antisymm (le_of_not_gt h) (sum_nonneg fun i _ => h₁ i)
    have ha : ∀ i ∈ univ, p.1 i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => h₁ i).mp h0
    have hb' : ∀ i ∈ univ, p.2 i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => h₂ i).mp (Eq.trans (Eq.symm hb) h0)
    have hz : p = 0 := Prod.ext (funext fun i => ha i (mem_univ _))
      (funext fun i => hb' i (mem_univ _))
    rw [hz, neg_zero]
    exact represents_zero _
termination_by (total p).toNat
decreasing_by
  rw [htotal]
  omega

/-- The independent maximum is monotone in all coordinates. -/
theorem height_mono {p q : Demands (m + 1)} (hp : p ≤ q) : height p ≤ height q := by
  have hz : height (p - q) = 0 := by
    apply height_nonpos
    rintro (i | j)
    · exact sub_nonpos.mpr (hp.1 i)
    · exact sub_nonpos.mpr (hp.2 j)
  have h := height_add (p - q) q
  rwa [sub_add_cancel, hz, zero_add] at h

/-- At the largest possible common total with zero gap, the greedy cover
cannot have strict excess at both endpoints. Increasing both by one
would contradict the independent maximum bound. -/
theorem no_corner {p w : Demands (m + 2)} (hb : Balanced p) (hp : p ≤ w)
    (ht : total p + (interior m p).data.e = height w) :
    ¬(0 < (w - p).1 (Fin.last _) ∧ 0 < (w - p).2 0) := by
  rintro ⟨hr, hl⟩
  have hle : p - cornerShift (m+1) ≤ w := by
    constructor
    · intro k
      by_cases hk : k = Fin.last (m+1)
      · subst k
        simp [cornerShift, ends] at hr ⊢
        omega
      · simpa [cornerShift, ends, Pi.single_eq_of_ne hk] using hp.1 k
    · intro k
      by_cases hk : k = 0
      · subst k
        simp [cornerShift, ends] at hl ⊢
        omega
      · simpa [cornerShift, ends, Pi.single_eq_of_ne hk] using hp.2 k
  have hq := (balanced_sub p (balanced_corner _)).mpr hb
  have h := (height_bounds hq).2.trans (height_mono hle)
  rw [total_corner, cornerShift, interior_ends] at h
  omega

/-- When the gap is zero, every balanced demand with the prescribed
total attains both lower bounds by edges and ordinary squares. -/
theorem attain_zero_gap {p : Demands (m + 2)} (hb : Balanced p)
    (ht : total p = target (interior m p)) (hg : (interior m p).data.g = 0) :
    Represents (m + 1) p (interior m p).data.T := by
  unfold target at ht
  have he : height p = (interior m p).data.T := by
    rw [height_eq hb]
    exact Path.endpoint_initial _ _ (by omega) le_rfl le_rfl
  obtain ⟨w, hw, hu, hp⟩ := covering_vector p
  have hl := height_mono hp
  have hc := no_corner hb hp (by omega)
  have hr := match_surplus (w-p) ((balanced_sub w hb).mpr hw.feasible.1)
    ⟨fun k => sub_nonneg.mpr (hp.1 k), fun k => sub_nonneg.mpr (hp.2 k)⟩ hc
  simpa only [show w + -(w-p) = p by abel, add_zero, he] using hw.add hr

/-- A block of `j` copies of the pivot contributes `m j` to the first cost. -/
theorem represents_pivots (m j : ℕ) : Represents m (uniform (m+1) j) (m * (j : ℤ)) := by
  induction j with
  | zero => simpa only [Nat.cast_zero, uniform_zero, mul_zero] using represents_zero m
  | succ j ih =>
    rw [Nat.cast_succ, uniform_add, mul_add, mul_one]
    apply ih.add
    simpa [vector, cost] using represents_single (.inl (corner m))

/-- At a positive gap, subtracting that many pivots reaches the endpoint
of the exact-cover interval. The new path has zero gap, zero excess,
and first cost reduced by the price of those pivots. -/
theorem reduce_gap (r : Path) (hg : r.data.g ≠ 0) :
    (Path.shift r.data.g r).data.g = 0 ∧
    (Path.shift r.data.g r).data.e = 0 ∧ r.data.e = 0 ∧
    (Path.shift r.data.g r).data.T = r.data.T - r.pairs * r.data.g := by
  have hj : r.data.g = r.data.hi - r.data.lo := by unfold Path.Data.g at *; omega
  have hl : r.data.lo ≤ r.data.hi := by unfold Path.Data.g at hg; omega
  obtain ⟨ha, hb, _, hv⟩ := Path.shift_data r r.data.g
  have hm := (Path.shift r.data.g r).identities.2.2.2.1 (by omega)
  have hn := r.identities.2.2.2.1 hl
  refine ⟨?_, (Path.shifted_excess_zero _ _).mpr hj.le, ?_, ?_⟩
  · rw [Path.Data.g, ha, hb]; omega
  · simpa only [Path.shift_zero] using (Path.shifted_excess_zero r 0).mpr (by omega)
  · omega

/-- The two lower bounds are attained by the same integral combination
of physical labels for every balanced lift at the prescribed total. -/
theorem attain {p : Demands (m + 2)} (hb : Balanced p)
    (ht : total p = target (interior m p)) : Represents (m + 1) p (interior m p).data.T := by
  by_cases hg : (interior m p).data.g = 0
  · exact attain_zero_gap hb ht hg
  let j := (interior m p).data.g
  have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (le_max_right _ _)
  obtain ⟨ha, he, he', hr⟩ := reduce_gap _ hg
  rw [pairs_interior] at hr
  let q := p - uniform (m+2) j
  have hq : Balanced q := (balanced_sub p (balanced_uniform _ j)).mpr hb
  have hi : interior m q = Path.shift j (interior m p) := interior_shift p j
  have htotal : total q = target (interior m q) := by
    rw [target, hi, he, ha, hr]
    unfold target at ht
    rw [he'] at ht
    rw [total_sub_uniform, ht]
    dsimp [j]
    ring
  have hs := attain_zero_gap hq htotal (by rw [hi]; exact ha)
  have hp := represents_pivots (m + 1) j.toNat
  rw [hi, hr] at hs
  rw [hj] at hp
  simpa only [q, sub_add_cancel, j] using hs.add hp

end UnionCorr.Zeta.HookFan.Lattice
