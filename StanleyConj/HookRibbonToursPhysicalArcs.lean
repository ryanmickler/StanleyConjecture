import StanleyConj.HookRibbonToursForest
import StanleyConj.HookRibbonToursCircuits

/-!
# Orienting both physical labels

In Lemma 2 of `residual_tour.md`, §2 at `3424741`, each physical
input of a joined word is identified with the local X vertex.
After reflecting the second line the two sets of inputs are disjoint.
The output of an arc is an input of the opposite side.
-/

namespace SymFun.HookRibbon.Circular.Tours

variable {p : ℕ} {S : Finset (LSite p)} {s : Bool}

/-- Local X vertices on the two sides give distinct physical positions,
including after reversal of the second side. -/
theorem physicalX_injective :
    Function.Injective (fun w : Blank p => physicalX p w.1 w.2.val) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  cases s <;> cases t <;> simp [physicalX, Fin.ext_iff] at e ⊢ <;> omega

/-- Every label edge joins a local X to a local Y and determines a
physical transition to the other side. Either endpoint order is allowed. -/
theorem physical_arc (s : Bool) {e : ℕ × ℕ} (he : e ∈ label S) :
    ∃ i j : Fin p, arcAt p (label S) i.val j.val ∧
      physicalSource p (s,e) = physicalX p s i.val ∧
      (physicalEdge p (s,e) = (physicalX p s i.val, physicalX p (!s) j.val) ∨
       physicalEdge p (s,e) = (physicalX p (!s) j.val, physicalX p s i.val)) := by
  obtain ⟨x,y⟩ := e
  obtain ⟨hlt,hy,hpar,_⟩ := (label_matching S).arc _ he
  simp only at hlt hy hpar
  by_cases hx : x % 2 = 0
  · let i : Fin p := ⟨x/2,by omega⟩
    let j : Fin p := ⟨p-1-y/2,by omega⟩
    have hi : 2*i.val = x := by dsimp [i]; omega
    have hj : 2*p-1-2*j.val = y := by dsimp [j]; omega
    refine ⟨i,j,Or.inl (by rwa [hi,hj]),?_,?_⟩
    · simp [physicalSource,hx,i]
    · cases s <;> simp [physicalEdge,physicalX] <;> omega
  · let i : Fin p := ⟨y/2,by omega⟩
    let j : Fin p := ⟨p-1-x/2,by omega⟩
    have hi : 2*i.val = y := by dsimp [i]; omega
    have hj : 2*p-1-2*j.val = x := by dsimp [j]; omega
    refine ⟨i,j,Or.inr (by rwa [hi,hj]),?_,?_⟩
    · simp [physicalSource,hx,i]
    · cases s <;> simp [physicalEdge,physicalX] <;> omega

/-- The sources of one label are distinct. The stack chooses each
marked position and each unmarked position at most once, and the
two kinds of position cannot coincide. -/
theorem sources_nodup (s : Bool) (S : Finset (LSite p)) :
    ((label S).map (fun e => physicalSource p (s,e))).Nodup := by
  have h := label_matching S
  refine List.Nodup.map_on ?_ (List.Nodup.of_map Prod.fst h.starts)
  intro e he d hd eq
  obtain ⟨a,b,c,h₁,h₂⟩ := h.arc e he
  obtain ⟨a',b',c',k₁,k₂⟩ := h.arc d hd
  have fst : e.1 = d.1 → e = d := List.inj_on_of_nodup_map h.starts he hd
  have snd : e.2 = d.2 → e = d := List.inj_on_of_nodup_map h.ends he hd
  have ne : e.1 ≠ d.2 := by intro heq; rw [heq,k₂] at h₁; contradiction
  have ne' : e.2 ≠ d.1 := by intro heq; rw [heq,k₁] at h₂; contradiction
  by_contra bad
  have := mt fst bad
  have := mt snd bad
  cases s <;> simp only [physicalSource,physicalX,Bool.false_eq_true,ite_false,ite_true] at eq <;>
    split_ifs at eq <;> omega

/-- A strictly decreasing height along physical paths certifies
compatibility. The reflected labels have disjoint sets of sources. -/
theorem compatible_of_height (L R : Finset (LSite p)) (height : ℕ → ℕ)
    (hd : ∀ (s : Bool) (i j : Fin p),
      arcAt p (if s then label R else label L) i.val j.val →
      height (physicalX p (!s) j.val) < height (physicalX p s i.val)) :
    compatible p (label L) (label R) = true := by
  let D := (label L).map (Prod.mk false) ++ (label R).map (Prod.mk true)
  suffices acyclic (D.map (physicalEdge p)) = true by
    simpa [compatible,D,List.map_map,Function.comp_def,physicalEdge] using this
  apply acyclic_of_descending _ (physicalSource p) height
  · rw [show D = _ ++ _ from rfl,List.map_append,List.map_map,List.map_map]
    refine List.Nodup.append (sources_nodup false L) (sources_nodup true R) ?_
    intro z hz hz'
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp hz'
    obtain ⟨i,_,_,hi,_⟩ := physical_arc false he
    obtain ⟨j,_,_,hj,_⟩ := physical_arc true hf
    have ne : (true,j) = (false,i) :=
      physicalX_injective (hj.symm.trans (eq.trans hi))
    simp at ne
  · rintro ⟨s,e⟩ he
    have h : e ∈ label (if s then R else L) := by
      cases s <;> simpa [D] using he
    obtain ⟨i,j,ha,hsrc,hedge⟩ := physical_arc s h
    refine ⟨physicalX p (!s) j.val, by rw [hsrc]; exact hedge, ?_⟩
    rw [hsrc]
    exact hd s i j (by simpa only [apply_ite label] using ha)

end SymFun.HookRibbon.Circular.Tours
