import StanleyConj.Gr36Minors
import StanleyConj.Gr36Pivots
import StanleyConj.S6Gr36Resolution

/-!
# A finite choice of coordinates for the Plücker resolution

We need only the raw polynomial columns, coordinate indices, matching
grades and full-size minors of the residue pivot blocks. The inverse
over the polynomial ring, graded splitting, exactness and minimality
are deductions. The actual finite data are still proof obligations.
-/

noncomputable section

open MvPolynomial Gr36.Cancellation

namespace Gr36.Resolution

variable {I J : Type}

/-- Select a list of coordinates from a free module. -/
def readRows (e : I ↪ J) : (J → R) →ₗ[R] (I → R) where
  toFun x i := x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Include a list of coordinates in a free module by extension by zero. -/
def writeRows (e : I ↪ J) : (I → R) →ₗ[R] (J → R) := by
  classical
  exact {
    toFun := fun x j => if h : ∃ i, e i = j then x h.choose else 0
    map_add' := by
      intro x y
      funext j
      simp only [Pi.add_apply]
      split <;> simp
    map_smul' := by
      intro c x
      funext j
      simp only [Pi.smul_apply, RingHom.id_apply]
      split <;> simp }

/-- Reading the written coordinates recovers the original vector. -/
theorem write_same (e : I ↪ J) (x : I → R) (i : I) : writeRows e x (e i) = x i := by
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  simp only [writeRows, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h, e.injective h.choose_spec]

/-- Other coordinates of the inclusion vanish. -/
theorem write_other (e : I ↪ J) (x : I → R) (j : J) (h : ∀ i, e i ≠ j) :
    writeRows e x j = 0 := by
  simp [writeRows, not_exists.mpr h]

/-- Inclusion respects the shifts induced on a sublist. -/
theorem write_graded (e : I ↪ J) (s : J → Grade) :
    Graded wt (s ∘ e) s (writeRows e) := by
  intro m x hx j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [write_same]
    exact hx i
  rw [write_other _ _ _ (not_exists.mp h)]
  exact isWeightedHomogeneous_zero ..

/-- A full-size witness modulo five makes a square residue map bijective. -/
theorem bijective_of_full_minor {n : ℕ} {d : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : Betti.HasMinor d n) : Function.Bijective d := by
  obtain ⟨c,hc⟩ := h.independent
  have hs := LinearMap.injective_iff_surjective.mp hc
  have hd : Function.Surjective d := fun y => by
    obtain ⟨x,hx⟩ := hs y
    exact ⟨c x,hx⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hd,hd⟩

/-- Numerical indices for cancellation. In each term the retained,
incoming and outgoing indices partition the original basis. The pivot
block uses row n and column n of the map from n+1 to n. Its shifts
agree pairwise, including all six labels. -/
structure Selection where
  A : Schreyer.Tower Col ℂ
  start : Starts A
  checks : A.Certificate 10
  s : ∀ n, Fin (A.rank n) → Grade
  graded : ∀ n, Graded wt (s (n+1)) (s n) (A.d n)
  count : ℕ → ℕ
  keep : ∀ n, Gen n ↪ Fin (A.rank n)
  row : ∀ n, Fin (count n) ↪ Fin (A.rank n)
  col : ∀ n, Fin (count n) ↪ Fin (A.rank (n+1))
  rk : ∀ n i j, row n i ≠ keep n j
  rc : ∀ n i j, row (n+1) i ≠ col n j
  kc : ∀ n i j, keep (n+1) i ≠ col n j
  full : ∀ n k, (∃ i, row (n+1) i = k) ∨ (∃ j, keep (n+1) j = k) ∨ (∃ a, col n a = k)
  matched : ∀ n, s n ∘ row n = s (n+1) ∘ col n
  minor : ∀ n, Betti.HasMinor
    (residue ((readRows (row n)).comp ((A.d n).comp (writeRows (col n))))) (count n)
  chars : Characters (fun n => s n ∘ keep n)

/-- The selection supplies every polynomial splitting needed for cancellation.
Normalization preserves the image of each selected column inclusion. -/
theorem Selection.certificate (D : Selection) : HasCertificate := by
  have h (n : ℕ) := exists_normalized
    (zero_weight_of_degree wt (fun _ => rfl))
    (writeRows (D.col n)) (D.A.d n) (readRows (D.row n))
    (show Graded wt (D.s n ∘ D.row n) (D.s (n+1)) (writeRows (D.col n)) by
      rw [D.matched n]
      exact write_graded _ _)
    (D.graded n) (fun _ _ hx i => hx (D.row n i)) (bijective_of_full_minor (D.minor n))
  choose u hu using h
  have into (n : ℕ) (x : Fin (D.count n) → R) :
      ∃ y, writeRows (D.col n) y = u n x := by
    change u n x ∈ LinearMap.range (writeRows (D.col n))
    rw [← (hu n).2.2]
    exact ⟨x,rfl⟩
  let B : Blocks R (fun n => Fin (D.A.rank n)) Gen (fun n => Fin (D.count n)) := {
    d := D.A.d
    q := fun n => readRows (D.row n)
    p := fun n => readRows (D.keep n)
    i := fun n => writeRows (D.keep n)
    u := u
    pivot := fun n => (hu n).2.1
    qi := fun n x => funext fun i => write_other _ x _ fun j => (D.rk n i j).symm
    pi := fun n x => funext (write_same _ x)
    qu := by
      intro n x
      obtain ⟨y,hy⟩ := into n x
      rw [← hy]
      exact funext fun i => write_other _ y _ fun j => (D.rc n i j).symm
    pu := by
      intro n x
      obtain ⟨y,hy⟩ := into n x
      rw [← hy]
      exact funext fun i => write_other _ y _ fun j => (D.kc n i j).symm
    split_zero := by
      intro x _ hx
      funext i
      rw [Pi.zero_apply, (D.start.unique i).trans (D.start.unique (D.keep 0 baseGen)).symm]
      exact congrFun hx baseGen
    split_succ := by
      intro n x hx hy
      suffices hm : x ∈ LinearMap.range (u n) by
        obtain ⟨y,hy⟩ := hm
        exact ⟨y,hy.symm⟩
      rw [(hu n).2.2]
      refine ⟨readRows (D.col n) x, ?_⟩
      funext k
      rcases D.full n k with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [write_other _ _ _ (fun j => (D.rc n i j).symm)]
        exact (congrFun hx i).symm
      · rw [write_other _ _ _ (fun j => (D.kc n i j).symm)]
        exact (congrFun hy i).symm
      · exact write_same _ _ _ }
  refine ⟨D.A, D.start, D.checks, D.count, B, fun _ => rfl, ?_, D.s,
    (fun n => D.s n ∘ D.keep n), (fun n => D.s n ∘ D.row n), ?_, D.chars⟩
  · intro x
    rw [← D.start.unique (D.keep 0 baseGen)]
    exact write_same _ x _
  · exact ⟨D.graded, fun n _ _ hx i => hx (D.row n i), fun n => (hu n).1,
      fun n _ _ hx i => hx (D.keep n i), fun n => write_graded _ _⟩

/-- The full graded torus statement of Gruson, Sam and Weyman,
*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*,
[arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
from the raw polynomial columns, index lists, residue minors and
retained characters. No polynomial inverse or rank upper bound is an input. -/
theorem grusonSamWeyman2013_sec_6_3_of_selection (D : Selection) :
    GrusonSamWeyman2013Sec63 :=
  grusonSamWeyman2013_sec_6_3_of_certificate D.certificate

end Gr36.Resolution
