import StanleyConj.HookRibbonPlanarReturn
import StanleyConj.HookRibbonLargeLinkReduction

/-!
# Planar full returns in the large-link reduction

This proves the exterior planarity input in §6 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`,
and §§2 and 5 of *A Boolean interval partition of the residual
circular complex*, unpublished `residual_tour.md` at `559f43b`.
The claims use all extended inputs. Restriction to active paths is
separate and is not asserted to preserve planarity in general.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv SymFun.HookRibbon.Circle

variable {p a b i j u v : ℕ} {s o : Bool} {F : Finset (Site p)} {z : Slot p}
  {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)} {ρ : Slot p → ℕ} {x : ℕ → ℕ}

/-- In the doubling of a noncrossing partition, two chords starting
at distinct Y endpoints and ending at their successor X endpoints
do not interleave. -/
theorem exterior_chords (nc : NC (range (p+1)) x)
    (hi : i ∈ range (p+1)) (hu : u ∈ range (p+1))
    (a : Predecessor (range (p+1)) x i j) (b : Predecessor (range (p+1)) x u v)
    (ne : j ≠ v) : uncrossed (2*j+1) (2*i) (2*v+1) (2*u) := by
  have eq := (previous_spec x hi).unique a hi (fun _ _ _ _ => Iff.rfl)
  have eq' := (previous_spec x hu).unique b hu (fun _ _ _ _ => Iff.rfl)
  have diff : i ≠ u := by
    rintro rfl
    exact ne (eq.symm.trans eq')
  have gap := nc.double.cut hi hu
  rw [eq,eq'] at gap
  unfold uncrossed insideArc
  omega

/-- The coordinates of the actual first hit certify the predecessor
relation in the opposite partition, including the extra Y endpoint. -/
theorem return_pred (hf : F ∈ pairedFacets p a b)
    (rule : CircuitRule p a b d) (route : BlankRoute p a b o d)
    (read : ReadsSlots d F σ) (hc : (if s then b else a) < p)
    (he : (if s then a else b) < p)
    (hit : Hits (extendedInputs p (if s then b else a)) (selected z s) σ ρ)
    (hj : j < p ∨ j = p+(if s then b else a)) :
    ∃ i ∈ range (p+1), Xcoord p (ρ (atPair z (d s j))) = 2*i ∧
      Predecessor (range (p+1))
        (opposite p o (gridBlocks (if s then a else b) (lineSupport F (!s)))) i (p-j) := by
  have mem : p-j ∈ range (p+1) := mem_range.mpr (by omega)
  have pred := exterior_pred (fun _ h => grid_pred (other_support hf s) h) (mirror_mem mem) o
  rw [mirror_twice mem] at pred
  have eq := full_return hf rule route read hc he hit hj
  dsimp only at eq
  rw [eq]
  have index (u : ℕ) : mirror p u ∈ range (p+1) := by
    rw [mem_range]
    unfold mirror
    split <;> omega
  refine ⟨_,index _,?_,pred⟩
  exact (grid_coords (a := if s then b else a) (lineSupport F s) (index _)
    (fun h => hc.not_ge h.2)).2.1

/-- A single circuit with the prescribed physical and extra connections
satisfies the full planar rule whenever both extra inputs are present. -/
theorem planar_of_route (ha : a < p) (hb : b < p) (rule : CircuitRule p a b d)
    (route : BlankRoute p a b o d) : PlanarRule p a b d := by
  intro F hf s z c
  have hc : c < p := by unfold c; split <;> assumption
  have he : (if s then a else b) < p := by split <;> assumption
  obtain ⟨σ,read,cy⟩ := rule.2 F hf
  obtain ⟨ρ,hit⟩ := full_hits hc cy s z
  refine ⟨σ,ρ,read,cy,hit,?_⟩
  intro j _ hj l _ hl ne
  obtain ⟨i,hi,ei,pi⟩ := return_pred hf rule route read hc he hit hj
  obtain ⟨u,hu,eu,pu⟩ := return_pred hf rule route read hc he hit hl
  have diff : p-j ≠ p-l := by omega
  rw [ei,eu]
  exact exterior_chords ((grid_nc (other_support hf s)).opposite o) hi hu pi pu diff

/-- **Ordinary PlanarRule** for all ranks, the first input of
`ordinary_shortest_of_tests`. -/
theorem ordinary_planarRule (a b : ℕ) : PlanarRule (a+b+1) a b (connect a b) :=
  planar_of_route (by omega) (by omega) (circuitRule a b) (ordinary_blank_route a b)

/-- **Residual PlanarRule** for positive ranks, the first input of
`residual_shortest_of_tests`. -/
theorem residual_planarRule (ha : 0 < a) (hb : 0 < b) :
    PlanarRule (a+b) a b (residualConnect a b) :=
  planar_of_route (by omega) (by omega) (Residual.circuitRule ha hb) (residual_blank_route ha hb)

end SymFun.HookRibbon.Circular.Tours.LargeLink
