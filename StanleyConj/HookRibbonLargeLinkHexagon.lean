import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/-!
# The two-disk hexagon

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6,
"Two disks", and *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `8709e14`, §5 (unpublished).

Label the three inputs at each disk in cyclic order for the **same**
orientation on the sphere. The output of the unswitched diameter has
the same name as its input. Every repair occurs, so a return within a
disk would give a fixed point in some completed tour. Thus all exterior
connections cross the annulus. We take reversal of boundary order in
that case as a geometric hypothesis. The remaining calculation uses
only three possible reflections and six cuts.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon

/-- An input of one of the two disks. -/
abbrev Input := Bool × Fin 3

/-- A repair chooses one directed edge of each cyclic triangle. -/
abbrev Choice := Fin 3 × Fin 3

/-- The head of the directed edge with tail `i`. -/
def next (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, by omega⟩

/-- A switch exchanges the two outputs of the edge and fixes the third. -/
def switch (i x : Fin 3) : Fin 3 :=
  if x = i then next i else if x = next i then i else x

/-- The directed edge chosen on the specified side. -/
def edge (p : Choice) (d : Bool) : Fin 3 := if d then p.2 else p.1

/-- Follow a repaired diameter and then the fixed exterior connection. -/
def step (r : Input → Input) (p : Choice) (x : Input) : Input :=
  r (x.1, switch (edge p x.1) x.2)

/-- There is one circuit through the six traversals. -/
def Circuit (r : Input → Input) (p : Choice) : Prop :=
  ∀ u v, ∃ m : ℕ, (step r p)^[m] u = v

/-- Every repair of either disk occurs in some completion with a single
circuit. This is the part of the hexagon hypothesis used below. -/
def AllRepairs (r : Input → Input) : Prop :=
  ∀ d i, ∃ p, edge p d = i ∧ Circuit r p

/-- Every pair of input and output names is realized by one of the three
switches, including the case of equal names. -/
private theorem switch_onto : ∀ x y : Fin 3, ∃ i, switch i x = y := by decide +kernel

/-- A return within one disk would close one traversal by itself when
the corresponding repair is made. -/
theorem between {r : Input → Input} (h : AllRepairs r) (u : Input) :
    (r u).1 ≠ u.1 := by
  rintro e
  obtain ⟨d, y⟩ := u
  obtain ⟨x, hx⟩ : ∃ x, r (d,y) = (d,x) := ⟨(r (d,y)).2, Prod.ext e rfl⟩
  obtain ⟨i, hi⟩ := switch_onto x y
  obtain ⟨p, hp, hc⟩ := h d i
  have fix : step r p (d,x) = (d,x) := by simp [step, hp, hi, hx]
  obtain ⟨m, hm⟩ := hc (d,x) (!d,x)
  rw [Function.iterate_fixed fix] at hm
  cases d <;> simp at hm

/-- With output names attached by the half turns, a reversal of cyclic
boundary order has the same reflection on the two triples of names. -/
def reflect (k : Fin 3) (x : Input) : Input :=
  (!x.1, ⟨(k.val + 3 - x.2.val) % 3, by omega⟩)

/-- The exterior connections reverse the cyclic boundary order if all
of them run between the disks. -/
def Annular (r : Input → Input) : Prop :=
  (∀ u, (r u).1 ≠ u.1) → ∃ k, r = reflect k

/-- The first six inputs after the exterior cut. -/
def visits (r : Input → Input) (root : Input) (p : Choice) : List Input :=
  (List.range 6).map fun i => (step r p)^[i] root

/-- Both contacts are positive when the tail precedes the head on
each disk in the rooted traversal. -/
def Positive (r : Input → Input) (root : Input) (p : Choice) : Prop :=
  ∀ d, (visits r root p).idxOf (d,edge p d) <
    (visits r root p).idxOf (d,next (edge p d))

/-- Requiring every input in the list excludes pairs that yield
multiple circuits. -/
def accepts (r : Input → Input) (root : Input) (p : Choice) : Bool :=
  let order := visits r root p
  [false,true].all fun d =>
    (List.finRange 3).all (fun i => order.contains (d,i)) &&
      decide (order.idxOf (d,edge p d) < order.idxOf (d,next (edge p d)))

/-- For each reflection and cut only one pair of repairs can pass the
two comparisons and the circuit test. -/
private theorem reflected :
    ∀ (k : Fin 3) (root : Input) (p q : Choice),
      accepts (reflect k) root p = true → accepts (reflect k) root q = true →
      p = q := by decide +kernel

/-- On a hexagon with the annulus hypothesis there is at most one pair
with both signs positive. Other completions are used only to ensure that
every repair of each triangle occurs. -/
theorem unique {r : Input → Input} {root : Input} {p q : Choice}
    (ha : Annular r) (hr : AllRepairs r)
    (hp : ∀ u, u ∈ visits r root p) (hq : ∀ u, u ∈ visits r root q)
    (pp : Positive r root p) (pq : Positive r root q) : p = q := by
  have ok (a : Choice) (h : ∀ u, u ∈ visits r root a) (pa : Positive r root a) :
      accepts r root a = true :=
    List.all_eq_true.mpr fun d _ => Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr fun i _ => List.contains_iff_mem.mpr (h (d,i)), decide_eq_true (pa d)⟩
  obtain ⟨k, rfl⟩ := ha (between hr)
  exact reflected k root p q (ok p hp pp) (ok q hq pq)

end SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon
