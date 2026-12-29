import StanleyConj.HiveGridRestore
import StanleyConj.HiveBuchProp1
import StanleyConj.HiveFarkas

/-!
# Maximizing corners in a rational hive fiber

This is the corner argument in §§1 and 3 of `notes/hive_library/incidence.md`.
Two axis-aligned rectangles bound each interior height by boundary values.
Maximize total height and break ties lexicographically, then perturb the
corner in both directions to prove that the flat equations determine it.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {f g : Vtx → ℚ}

/-- The finite coordinate set for variations. -/
abbrev Interior (n : ℕ) := {v : Vtx // v ∈ TriGrid.Inner n}

instance : Finite (Interior n) := by
  let e : Interior n → ↥(triFinset n) := fun v =>
    ⟨v.val, mem_triFinset.mpr ⟨v.property.1.le,v.property.2.1.le,v.property.2.2.le⟩⟩
  exact Finite.of_injective e (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(triFinset n) => z.val) h))

instance : Fintype (Interior n) := Fintype.ofFinite _

/-- The finite set of all grid rhombi, with both orientations. -/
abbrev Tile (n : ℕ) := {r : Vtx × ZMod 6 // RhombIn n r.1 r.2}

instance : Finite (Tile n) := by
  let e : Tile n → ↥(triFinset n) × ZMod 6 := fun r =>
    (⟨r.val.1, mem_triFinset.mpr r.property.1⟩,r.val.2)
  exact Finite.of_injective e (fun _ _ h => Subtype.ext
    (Prod.ext (congrArg (fun r => r.1.val) h) (Prod.mk.inj h).2))

instance : Fintype (Tile n) := Fintype.ofFinite _

/-- The slack at an indexed rhombus. -/
def atTile (g : Vtx → ℚ) (r : Tile n) := slack g r.val.1 r.val.2

/-- A property of the slack on marked rhombi holds on all oriented flat rhombi. -/
theorem on_flat {P : ℚ → Prop}
    (h : ∀ p t, Mark n f p t → P (slack g (base p t) (dirZMod t)))
    (p : Vtx) (k : ZMod 6) (hr : Flat n f p k) : P (slack g p k) := by
  have a (w : Vtx) (hw : Flat n f w 0) : P (slack g w 0) := h w 0 hw
  have b (w : Vtx) (hw : Flat n f w 1) : P (slack g w 1) := h w 1 hw
  have c (w : Vtx) (hw : Flat n f w 2) : P (slack g w 2) := by
    have he : base (w.1,w.2-1) 2 = w := by simp [base]
    rw [← he] at hw ⊢
    exact h _ 2 hw
  have hr' : Flat n f (p + u k) (k+3) := ⟨hr.1.swap, (slack_swap f p k).trans hr.2⟩
  rcases direction_cases k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a _ hr
  · exact b _ hr
  · exact c _ hr
  · rw [← slack_swap]; exact a _ hr'
  · rw [← slack_swap]; exact b _ hr'
  · rw [← slack_swap]; exact c _ hr'

/-- Extend the interior coordinates by zero. -/
def variation (x : Interior n → ℚ) (v : Vtx) : ℚ :=
  if h : v ∈ TriGrid.Inner n then x ⟨v,h⟩ else 0

/-- Restrict a variation to interior coordinates and extend it back. -/
theorem variation_restrict (hg : ∀ v, v ∉ TriGrid.Inner n → g v = 0) :
    variation (fun i : Interior n => g i.val) = g := by
  funext v
  unfold variation
  split <;> simp [*]

/-- A basis function at an interior vertex. -/
def delta (i : Interior n) (v : Vtx) : ℚ := if i.val = v then 1 else 0

/-- Evaluate the coordinate expansion at a vertex. -/
theorem eval_sum (x : Interior n → ℚ) (v : Vtx) :
    ∑ i, delta i v * x i = variation x v := by
  by_cases h : v ∈ TriGrid.Inner n
  · have e (i : Interior n) : i.val = v ↔ i = ⟨v,h⟩ := ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
    simp [delta, variation, h, e]
  · have e (i : Interior n) : i.val ≠ v := by rintro rfl; exact h i.property
    simp [delta, variation, h, e]

/-- The row of slack coefficients evaluates to the slack of the variation. -/
theorem slack_sum (x : Interior n → ℚ) (r : Tile n) :
    ∑ i, atTile (delta i) r * x i = atTile (variation x) r := by
  simp only [atTile,slack,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,eval_sum]

/-- The coordinates feasible over a base height function. -/
def Feasible (n : ℕ) (g : Vtx → ℚ) (x : Interior n → ℚ) : Prop :=
  ∀ r : Tile n, -atTile g r ≤ ∑ i, atTile (delta i) r * x i

/-- The finite inequality system agrees with all grid inequalities. -/
theorem feasible_iff (x : Interior n → ℚ) : Feasible n g x ↔ IsHive n (g + variation x) := by
  simp only [Feasible, slack_sum]
  simp only [atTile, IsHive, slack_add]
  constructor
  · intro h p k hr; rw [add_comm]; exact neg_le_iff_add_nonneg.mp (h ⟨(p,k),hr⟩)
  · intro h r; apply neg_le_iff_add_nonneg.mpr; rw [add_comm]; exact h _ _ r.property

/-- Upper and lower bounds for coordinates follow by comparing rectangles
with three vertices on the prescribed boundary. -/
theorem bounded (n : ℕ) (g : Vtx → ℚ) :
    ∃ L U : ℚ, ∀ x, Feasible n g x → ∀ e, L ≤ x e ∧ x e ≤ U := by
  let lo (v : Interior n) := g (v.val.1,v.val.1) + g (0,v.val.2) - g (0,v.val.1) - g v.val
  let hi (v : Interior n) := g (0,v.val.2) + g (v.val.1,n) - g (0,n) - g v.val
  obtain ⟨L,hL⟩ := (Set.finite_range lo).bddBelow
  obtain ⟨U,hU⟩ := (Set.finite_range hi).bddAbove
  refine ⟨L,U,fun x hx e => ⟨(hL (Set.mem_range_self e)).trans ?_,
    le_trans ?_ (hU (Set.mem_range_self e))⟩⟩
  all_goals
    obtain ⟨⟨j,i⟩,he⟩ := e
    have he' := he
    simp [TriGrid.Inner] at he'
    have hh := (feasible_iff x).mp hx
  · have H := hive_parallelogram_u2_u0 hh (p := (0,j)) (a := j.toNat) (b := (i-j).toNat)
      (by simp [Tri]; omega) (by simp [Tri]; omega) (by simp [Tri]; omega) (by simp [Tri]; omega)
    simp only [zero_add, show (j.toNat : ℤ) = j by omega,
      show j + ((i-j).toNat : ℤ) = i by omega, Pi.add_apply] at H
    simp [variation, he, show (j,j) ∉ TriGrid.Inner n by simp [TriGrid.Inner],
      show ∀ k, (0,k) ∉ TriGrid.Inner n by simp [TriGrid.Inner]] at H
    dsimp [lo]
    linarith
  · have H := hive_parallelogram_u2_u0 hh (p := (0,i)) (a := j.toNat) (b := (n-i).toNat)
      (by simp [Tri]; omega) (by simp [Tri]; omega) (by simp [Tri]; omega) (by simp [Tri]; omega)
    simp only [zero_add, show (j.toNat : ℤ) = j by omega,
      show i + (((n : ℤ)-i).toNat : ℤ) = n by omega, Pi.add_apply] at H
    simp [variation, he, show (j,(n : ℤ)) ∉ TriGrid.Inner n by simp [TriGrid.Inner],
      show ∀ k, (0,k) ∉ TriGrid.Inner n by simp [TriGrid.Inner]] at H
    dsimp [hi]
    linarith

/-- Linear coefficients of the total variation. -/
def total (i : Interior n) := ∑ v ∈ triFinset n, delta i v

/-- Adding the variation changes total height by the stated objective. -/
theorem sum_total (g : Vtx → ℚ) (x : Interior n → ℚ) :
    ∑ v ∈ triFinset n, (g + variation x) v =
      (∑ v ∈ triFinset n, g v) + ∑ i, total i * x i := by
  simp only [Pi.add_apply,sum_add_distrib,total,sum_mul]
  rw [sum_comm (s := univ)]
  simp only [eval_sum]

/-- Every rational hive fiber contains a corner maximizing total height.
The boundary is fixed by equality at all noninterior vertices. -/
theorem corner (hg : IsHive n g) :
    ∃ f : Vtx → ℚ, IsHive n f ∧ (∀ v, v ∉ TriGrid.Inner n → f v = g v) ∧
      (∀ h, IsHive n h → (∀ v, v ∉ TriGrid.Inner n → h v = f v) →
        ∑ v ∈ triFinset n, h v ≤ ∑ v ∈ triFinset n, f v) ∧
      (∀ a b, IsHive n a → IsHive n b →
        (∀ v, v ∉ TriGrid.Inner n → a v = f v) →
        (∀ v, v ∉ TriGrid.Inner n → b v = f v) →
        (∀ v, 2 * f v = a v + b v) → a = f) := by
  let coord (h : Vtx → ℚ) (i : Interior n) := h i.val - g i.val
  have hc (h : Vtx → ℚ) (hh : ∀ v, v ∉ TriGrid.Inner n → h v = g v) :
      g + variation (coord h) = h := by
    have e : variation (coord h) = h - g :=
      variation_restrict (g := h - g) (fun v hv => sub_eq_zero.mpr (hh v hv))
    rw [e]; abel
  have hne : ∃ x, Feasible n g x :=
    ⟨coord g, (feasible_iff _).mpr (by rw [hc g (by simp)]; exact hg)⟩
  obtain ⟨x,hx,hmax,he⟩ := lex_max_corner_exists (fun r i => atTile (delta i) r)
    (fun r : Tile n => -atTile g r) (total (n := n)) hne (bounded n g)
  let f := g + variation x
  have hb : ∀ v, v ∉ TriGrid.Inner n → f v = g v := fun v hv => by simp [f,variation,hv]
  have H (h : Vtx → ℚ) (hh : IsHive n h) (hb' : ∀ v, v ∉ TriGrid.Inner n → h v = f v) :
      g + variation (coord h) = h ∧ Feasible n g (coord h) := by
    have heq := hc h fun v hv => (hb' v hv).trans (hb v hv)
    exact ⟨heq, (feasible_iff _).mpr (by rwa [heq])⟩
  refine ⟨f,(feasible_iff _).mp hx,hb,?_,?_⟩
  · intro h hh hb'
    obtain ⟨heq,hc'⟩ := H h hh hb'
    change _ ≤ ∑ v ∈ triFinset n, (g + variation x) v
    rw [← heq,sum_total,sum_total]
    exact add_le_add_right (hmax _ hc') _
  · intro a b ha hb' h1 h2 hm
    obtain ⟨ea,ca⟩ := H a ha h1
    obtain ⟨_,cb⟩ := H b hb' h2
    have heq : coord a = x := (he _ _ ca cb (by
      intro i
      have h := hm i.val
      simp [f,variation,i.property] at h
      dsimp [coord]
      linarith)).1
    rw [← ea,heq]

/-- A bound for the relative change of a positive slack gives a step size. -/
private theorem step_bound {a b M : ℚ} (h : 0 < a) (hb : |b| / a ≤ M) :
    1 / (|M|+1) * |b| ≤ a := by
  have c := (div_le_iff₀ h).mp (hb.trans (show M ≤ |M|+1 by linarith [le_abs_self M]))
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact c.trans_eq (mul_comm _ _)

/-- A rational variation has a common positive step in both directions
on all strictly slack rhombi. The estimate also treats an empty grid. -/
theorem step (f g : Vtx → ℚ) (n : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ p k, RhombIn n p k → 0 < slack f p k →
      ε * |slack g p k| ≤ slack f p k := by
  let cost (r : Tile n) := |atTile g r| / atTile f r
  obtain ⟨M,hM⟩ := (Set.finite_range cost).bddAbove
  refine ⟨1 / (|M|+1), by positivity, fun p k hr h => ?_⟩
  apply step_bound h
  exact hM (Set.mem_range_self (f := cost) ⟨(p,k),hr⟩)

/-- At a corner, flat equations determine the heights. A kernel
variation would give two hives with the chosen corner as midpoint. -/
theorem determines_of_corner (hf : IsHive n f)
    (he : ∀ a b, IsHive n a → IsHive n b →
      (∀ v, v ∉ TriGrid.Inner n → a v = f v) →
      (∀ v, v ∉ TriGrid.Inner n → b v = f v) →
      (∀ v, 2 * f v = a v + b v) → a = f) : Determines n f := by
  intro g hg hs
  obtain ⟨ε,hε,h⟩ := step f g n
  have ht (p : Vtx) (k : ZMod 6) (hr : RhombIn n p k) :
      |ε * slack g p k| ≤ slack f p k := by
    rw [abs_mul, abs_of_pos hε]
    rcases (hf p k hr).eq_or_lt with hz|hl
    · rw [on_flat (P := fun s => s = 0) hs p k ⟨hr,hz.symm⟩]
      simpa using hz.le
    · exact h p k hr hl
  have ha : IsHive n (f + ε • g) := by
    intro p k hr
    rw [slack_add,slack_smul]
    linarith [(abs_le.mp (ht p k hr)).1]
  have hb : IsHive n (f + (-ε) • g) := by
    intro p k hr
    rw [slack_add,slack_smul,neg_mul]
    linarith [(abs_le.mp (ht p k hr)).2]
  have ha' := he _ _ ha hb (fun v hv => by simp [hg v hv]) (fun v hv => by simp [hg v hv])
    (fun v => by simp; ring)
  funext v
  have hv := congrFun ha' v
  simpa [hε.ne'] using hv

/-- Regularity depends only on the prescribed boundary heights. -/
theorem regular_congr (hr : IsRegularBdry n g)
    (hb : ∀ v, v ∉ TriGrid.Inner n → f v = g v) : IsRegularBdry n f := by
  have a (i : ℤ) : f (0,i) = g (0,i) := hb _ (by simp [TriGrid.Inner])
  have b (i : ℤ) : f (i,n) = g (i,n) := hb _ (by simp [TriGrid.Inner])
  have c (i : ℤ) : f (i,i) = g (i,i) := hb _ (by simp [TriGrid.Inner])
  simpa only [IsRegularBdry,a,b,c] using hr

/-- A feasible regular boundary admits a hive with a determining small
pattern. The maximization excludes the increasable sets in Buch's criterion. -/
theorem small_corner (hg : IsHive n g) (hr : IsRegularBdry n g) :
    ∃ f, IsHive n f ∧ (∀ v, v ∉ TriGrid.Inner n → f v = g v) ∧
      SmallFlatspaces n f ∧ Determines n f := by
  obtain ⟨f,hf,hb,hm,he⟩ := corner hg
  refine ⟨f,hf,hb,smallFlatspaces_of_no_increasable hf (regular_congr hr hb) ?_,
    determines_of_corner hf he⟩
  intro U hu
  obtain ⟨ε,_,hh,hb',hlt⟩ := exists_larger_of_increasable hf hu
  exact hlt.not_ge (hm _ hh hb')

end Hive.Grid
