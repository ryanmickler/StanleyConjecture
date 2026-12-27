import StanleyConj.MacdonaldSchubertBranch
import StanleyConj.MacdonaldSchubertCoefficient

/-!
# Moving a selected slot through the second block

For a permutation-equivariant table, a descending string of normalized
Hecke operators gives the table `branch` of the last-slot recurrence.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- Equivariance is only required for swaps in the active alphabet. -/
def Covariant (D : Table n) (W : Finset (Fin n)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ A ⊆ W,
    embed (Equiv.swap x y).toEmbedding (D A) = D (A.map (Equiv.swap x y).toEmbedding)

/-- Equivariance restricts to a smaller alphabet. -/
theorem Covariant.mono {D : Table n} {W V : Finset (Fin n)}
    (h : Covariant D W) (hs : V ⊆ W) : Covariant D V :=
  fun x hx y hy A ha => h x (hs hx) y (hs hy) A (ha.trans hs)

/-- A swap outside a set fixes it pointwise. -/
theorem map_swap_out {A : Finset (Fin n)} {x y : Fin n} (hx : x ∉ A) (hy : y ∉ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  rwa [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hj hx) (ne_of_mem_of_not_mem hj hy)]

/-- A swap of two members permutes a set. -/
theorem map_swap_in {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_def]
  split_ifs <;> assumption

/-- Renaming transports every term of the last-slot table. -/
theorem Covariant.embed_branch {D : Table n} {W : Finset (Fin n)}
    (h : Covariant D W) {x y z : Fin n} (hx : x ∈ W) (hy : y ∈ W)
    {A B : Finset (Fin n)} (ha : A ⊆ W) (hb : B ⊆ W) (hz : z ∈ W) :
    embed (Equiv.swap x y).toEmbedding (branch D A B z) =
      branch D (A.map (Equiv.swap x y).toEmbedding)
        (B.map (Equiv.swap x y).toEmbedding) (Equiv.swap x y z) := by
  rw [branch, branch, map_add, map_mul, embed_crossing, h x hx y hy _ (insert_subset hz ha),
    map_insert, map_singleton, map_sum, sum_map]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, map_mul, map_sub, embed_pair, embed_scalar, embed_crossing,
    h x hx y hy _ (insert_subset (hb hi) ha), map_insert, map_singleton, map_erase]
  rfl

/-- After choosing the final slot, the remaining prefix table is equivariant. -/
theorem Covariant.branch {D : Table n} {W : Finset (Fin n)} {z : Fin n}
    (h : Covariant D (insert z W)) (hz : z ∉ W) :
    Covariant (fun A => Schubert.branch D A (W \ A) z) W := by
  intro x hx y hy A ha
  rw [h.embed_branch (mem_insert_of_mem hx) (mem_insert_of_mem hy)
    (ha.trans (subset_insert _ _)) (sdiff_subset.trans (subset_insert _ _)) (mem_insert_self ..),
    Finset.map_sdiff, map_swap_in hx hy,
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hz).symm
      (ne_of_mem_of_not_mem hy hz).symm]

/-- A single normalized Hecke step advances the distinguished slot.
The earlier corrections change by the three-letter identity. -/
theorem step_branch {D : Table n} {W A B : Finset (Fin n)} {x y : Fin n}
    (h : Covariant D W) (ha : A ⊆ W) (hb : B ⊆ W) (hx : x ∈ W) (hy : y ∈ W)
    (hxa : x ∉ A) (hya : y ∉ A) (hxb : x ∉ B) (hyb : y ∉ B) (hxy : x ≠ y) :
    step x y (branch D A B x) = branch D A (insert x B) y := by
  rw [step, h.embed_branch hx hy ha hb hx, map_swap_out hxa hya, map_swap_out hxb hyb,
    Equiv.swap_apply_left, branch, branch, branch, sum_insert hxb, erase_insert hxb]
  have hc (i : Fin n) (U : Finset (Fin n)) (hu : x ∉ U) :
      crossing {i} (insert x U) = pair i x * crossing {i} U := by
    simp only [crossing_eq, prod_singleton, prod_insert hu]
  rw [hc _ _ hxb, mul_add, mul_add, mul_sum, mul_sum, add_add_add_comm, ← sum_add_distrib]
  have he : ∀ i ∈ B, crossing {i} ((insert x B).erase i) * (pair i y - scalar n macT) *
      D (insert i A) =
      (pair x y - scalar n macT) *
        (crossing {i} (B.erase i) * (pair i x - scalar n macT) * D (insert i A)) +
      pair y x * (crossing {i} (B.erase i) * (pair i y - scalar n macT) * D (insert i A)) := by
    intro i hi
    have hix := ne_of_mem_of_not_mem hi hxb
    rw [erase_insert_of_ne hix.symm, hc _ _ (fun h' => hxb (mem_of_mem_erase h'))]
    linear_combination -crossing {i} (B.erase i) * D (insert i A) *
      pair_step hix (ne_of_mem_of_not_mem hi hyb) hxy
  rw [sum_congr rfl he]
  ring

/-- Initial segment of the alphabet. -/
def slots (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < m)

/-- Membership in an initial segment. -/
@[simp] theorem mem_slots {m : ℕ} {i : Fin n} : i ∈ slots n m ↔ i.val < m := by
  simp [slots]

/-- The new slot adjoined to an initial segment. -/
theorem slots_succ {m : ℕ} (hm : m < n) :
    slots n (m+1) = insert ⟨m,hm⟩ (slots n m) := by
  ext i
  simp only [mem_slots, mem_insert, Fin.ext_iff]
  omega

/-- Monotonicity of initial segments. -/
theorem slots_mono {j m : ℕ} (hj : j ≤ m) : slots n j ⊆ slots n m :=
  fun _ hi => mem_slots.mpr ((mem_slots.mp hi).trans_le hj)

/-- The descending string in the definition of the shuffle. -/
def move (n j m : ℕ) : Module.End QQt (Alphabet n) :=
  ((List.range' j (m-j)).reverse.map (positionHecke n)).prod

/-- Increasing the destination by one adds a leftmost operator. -/
theorem move_succ {j m : ℕ} (hj : j ≤ m) :
    move n j (m+1) = positionHecke n m * move n j m := by
  rw [move, move, show m+1-j = m-j+1 by omega, List.range'_concat]
  simp [Nat.add_sub_of_le hj]

/-- A normalized step from any valid non-final slot. -/
theorem step_poly_nat {m : ℕ} (hm : m+1 < n) (f : Alphabet n) :
    algebraMap _ (Localized n) (macT • positionHecke n m f) =
      step ⟨m, by omega⟩ ⟨m+1,hm⟩ (algebraMap _ (Localized n) f) := by
  cases n with
  | zero => omega
  | succ n => exact step_poly (⟨m,by omega⟩ : Fin n) f

/-- Moving the last selected letter of a prefix to the last slot gives
the `branch` table, including its scalar normalization. -/
theorem move_spec {D : Table n} {j m : ℕ} {f : Alphabet n} (hj : j ≤ m) (hm : m < n)
    (h : Covariant D (slots n (m+1))) (hf : algebraMap _ (Localized n) f = D (slots n (j+1))) :
    algebraMap _ (Localized n) (macT^(m-j) • move n j m f) =
      branch D (slots n j) (slots n m \ slots n j) ⟨m,hm⟩ := by
  induction m, hj using Nat.le_induction with
  | base =>
    rw [slots_succ hm] at hf
    simp [move, branch, crossing, hf]
  | succ m hj ih =>
    have hm' : m < n := by omega
    have hr := ih hm' (h.mono (slots_mono (by omega)))
    rw [move_succ hj, Module.End.mul_apply, show m+1-j = m-j+1 by omega, pow_succ',
      mul_smul, ← map_smul, step_poly_nat hm, hr, slots_succ hm']
    let x : Fin n := ⟨m,hm'⟩
    have hxa : x ∉ slots n j := by simp [x, not_lt.mpr hj]
    rw [show insert x (slots n m) \ slots n j = insert x (slots n m \ slots n j) by grind]
    apply step_branch h (slots_mono (by omega)) (sdiff_subset.trans (slots_mono (by omega)))
    all_goals simp [Fin.ext_iff] <;> omega

end SymFun.ColumnSplit.Schubert
