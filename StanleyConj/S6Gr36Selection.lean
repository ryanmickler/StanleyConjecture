import StanleyConj.Gr36Minors
import StanleyConj.Gr36Pivots
import StanleyConj.S6Gr36Resolution

/-!
# Reducing the certificate for the Plücker resolution to finite data

This module defines finite data, `Gr36.Resolution.Selection`, from which the certificate of
`S6Gr36Resolution` is built, and proves that a selection gives the minimal resolution
`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`. The polynomial inverses of the pivot blocks, the
graded splittings, exactness and minimality are deduced in Lean. No selection has been
constructed in Lean. Constructing one is the remaining obligation of
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §4.

**A selection consists of**
* a tower of polynomial matrices over R that starts with the 35 quadrics and passes the tests of
  `Gr36Schreyer` up to length ten, with grades (degree and content) of the raw bases for which
  all matrices are homogeneous;
* three lists of indices for each n: the retained basis κ_n of F_n (`keep n`), with r_n
  entries, where r_n is the rank in `S6Gr36Resolution`; the pivot rows ρ_n of d_n in F_n
  (`row n`); and the pivot columns γ_n of d_n in F_{n+1} (`col n`). The lists in each F_m are
  disjoint, and every index of F_{n+1} lies in ρ_{n+1}, κ_{n+1} or γ_n;
* equal grades for the k-th pivot row and the k-th pivot column of each d_n;
* for each n, a square integer matrix with determinant nonzero modulo five that witnesses
  invertibility of the pivot block of d_n at the origin (`Gr36.Betti.HasMinor`);
* the listed characters for the grades of the retained basis.

**Main results.**
* `Gr36.Resolution.Selection.certificate`: a selection gives a certificate.
* `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`: a selection gives the minimal
  resolution statement.

The exact computation `checks/check_gr36_schreyer.py --dump` (`plucker_resolution.md`, §3)
writes candidate data of this kind: the raw columns, the lists `row`, `col` and `keep`, the
shifts, and the twenty nonzero block determinants modulo five. Its tower uses a different order
of generators from `Gr36.cone_free_resolution`, and Lean does not read its output.

**Sources.** `plucker_resolution.md`, §§3–4, and
`notes/inprogress/macdonald_flow_polytope/construction_record.md`, §9 "The Plücker resolution of
Gr(3,6)".
-/

noncomputable section

open MvPolynomial Gr36.Cancellation

namespace Gr36.Resolution

variable {I J : Type}

/-- Reading a list of coordinates: for an injection e : I ↪ J, the R-linear map R^J → R^I sending
x to (x_{e(i)})_i. -/
def readRows (e : I ↪ J) : (J → R) →ₗ[R] (I → R) where
  toFun x i := x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero along an injection e : I ↪ J: the R-linear map R^I → R^J that puts x_i at
e(i) and 0 at every other index. -/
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

/-- The extension of x by zero has entry x_i at e(i). -/
theorem write_same (e : I ↪ J) (x : I → R) (i : I) : writeRows e x (e i) = x i := by
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  simp only [writeRows, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h, e.injective h.choose_spec]

/-- The extension by zero vanishes at every index outside the image of e. -/
theorem write_other (e : I ↪ J) (x : I → R) (j : J) (h : ∀ i, e i ≠ j) :
    writeRows e x j = 0 := by
  simp [writeRows, not_exists.mpr h]

/-- Extension by zero is homogeneous of degree zero when the basis of R^I has the grades s ∘ e of
the indices it is sent to. -/
theorem write_graded (e : I ↪ J) (s : J → Grade) :
    Graded wt (s ∘ e) s (writeRows e) := by
  intro m x hx j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [write_same]
    exact hx i
  rw [write_other _ _ _ (not_exists.mp h)]
  exact isWeightedHomogeneous_zero ..

/-- A linear endomorphism d of ℂⁿ with an n × n integer minor whose determinant is nonzero modulo
five (`Gr36.Betti.HasMinor d n`) is bijective. -/
theorem bijective_of_full_minor {n : ℕ} {d : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : Betti.HasMinor d n) : Function.Bijective d := by
  obtain ⟨c,hc⟩ := h.independent
  have hs := LinearMap.injective_iff_surjective.mp hc
  have hd : Function.Surjective d := fun y => by
    obtain ⟨x,hx⟩ := hs y
    exact ⟨c x,hx⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hd,hd⟩

/-- Finite data for the minimal resolution. The tower A of polynomial matrices starts with the
35 quadrics (`start`) and passes the tests up to length ten (`checks`). The grades s_n of the
basis of F_n (`s n`) make each d_n homogeneous of degree zero (`graded`). For each n, κ_n
(`keep n`) embeds the retained basis, with r_n elements, in F_n. With c_n the number of pivot
pairs of d_n (`count n`), ρ_n (`row n`) lists c_n pivot rows of d_n in F_n, and γ_n (`col n`)
lists c_n pivot columns of d_n in F_{n+1}. The lists in each F_m are disjoint (`rk`, `rc`,
`kc`), every index of F_{n+1} lies in ρ_{n+1}, κ_{n+1} or γ_n (`full`), and the k-th pivot row
and the k-th pivot column have equal grades (`matched`). The pivot block of d_n at the origin,
read in the rows ρ_n and the columns γ_n, has a full integer minor with determinant nonzero
modulo five (`minor`), and the retained grades have the listed characters (`chars`). -/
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

/-- Every selection gives a certificate. The normalized pivot columns are
u_n = j_n ∘ (q_n ∘ d_n ∘ j_n)⁻¹, where j_n extends by zero along the pivot columns and q_n reads
the pivot rows (`Gr36.Cancellation.exists_normalized`). Since u_n has the same image as j_n, the
splitting conditions follow from the disjointness and covering of the index lists. -/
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

/-- A selection implies the minimal resolution of Gruson, Sam and Weyman, *Moduli of Abelian
varieties, Vinberg θ-groups, and free resolutions*,
[arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30), in
torus-character form (`grusonSamWeyman2013_sec_6_3_minimal_resolution`). The inputs are raw polynomial columns, index
lists, integer minors at the origin and the retained characters. No polynomial inverse and no
upper bound on ranks at the origin is an input. -/
theorem grusonSamWeyman2013_sec_6_3_of_selection (D : Selection) :
    grusonSamWeyman2013_sec_6_3_minimal_resolution :=
  grusonSamWeyman2013_sec_6_3_of_certificate D.certificate

end Gr36.Resolution
