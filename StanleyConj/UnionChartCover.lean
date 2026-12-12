import StanleyConj.UnionChartBasis
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The monomial-basis chart cover at field-valued points

Haiman, *t,q-Catalan numbers and the Hilbert scheme*, Proposition 2.1
([p. 207](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=7)),
uses the divisor-closed standard monomials of a plane ideal to cover the Hilbert
scheme by monomial-basis charts. Here the basis is selected by linear dependence
in lexicographic order on the exponents.
-/

open MvPolynomial

namespace UnionCorr

noncomputable section

variable {K : Type*} [Field K]

/-- The basis of the quotient given by its chart monomials. -/
def MonomialBasisOf.basis {μ : YoungDiagram} {I : Ideal (MvPolynomial (Fin 2) K)}
    (h : MonomialBasisOf μ I) : Module.Basis (Cell μ) K (MvPolynomial (Fin 2) K ⧸ I) :=
  Module.Basis.mk h.1 h.2.ge

/-- The vectors outside the span of all earlier vectors form a linearly independent family. -/
private theorem linearIndepOn_of_notMem_span_Iio {α M : Type*} [LinearOrder α]
    [AddCommGroup M] [Module K M] (v : α → M) :
    LinearIndepOn K v {a | v a ∉ Submodule.span K (v '' Set.Iio a)} := by
  classical
  apply linearIndepOn_iff_linearIndepOn_finset.mpr
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t hlt ih =>
    intro ht
    simp only [Finset.coe_insert] at ht ⊢
    have ha := ht (Set.mem_insert a (t : Set α))
    have hv : v a ∉ Submodule.span K (v '' (t : Set α)) :=
      fun hm => ha (Submodule.span_mono (Set.image_mono (fun x hx => hlt x hx)) hm)
    exact (ih (fun x hx => ht (Set.mem_insert_of_mem a hx))).insert hv

/-- For a well-founded index order, the vectors outside the span of their predecessors span the
entire family. -/
private theorem mem_span_standard_indices {α M : Type*} [LinearOrder α] [WellFoundedLT α]
    [AddCommGroup M] [Module K M] (v : α → M) (a : α) :
    v a ∈ Submodule.span K (v '' {b | v b ∉ Submodule.span K (v '' Set.Iio b)}) := by
  refine (wellFounded_lt (α := α)).induction
    (C := fun c => v c ∈ Submodule.span K (v '' {b | v b ∉ Submodule.span K (v '' Set.Iio b)})) a ?_
  intro a ih
  by_cases ha : v a ∈ Submodule.span K (v '' Set.Iio a)
  · exact (Submodule.span_le.mpr (by rintro _ ⟨b, hb, rfl⟩; exact ih b (Set.mem_Iio.mp hb))) ha
  · exact Submodule.subset_span ⟨a, ha, rfl⟩

/-- In the plane quotient, multiplying two cell monomials adds their exponent pairs. -/
private theorem mk_cellMono_mul (I : Ideal (MvPolynomial (Fin 2) K)) (a b : ℕ × ℕ) :
    Ideal.Quotient.mk I (cellMono a) * Ideal.Quotient.mk I (cellMono b) =
      Ideal.Quotient.mk I (cellMono (a + b)) := by
  rw [← map_mul]
  congr 1
  simp only [cellMono, Prod.fst_add, Prod.snd_add, pow_add]
  ac_rfl

/-- Translating two exponent pairs by the same pair preserves their strict lexicographic order. -/
private theorem toLex_add_lt_toLex_add {a b : ℕ × ℕ} (h : toLex a < toLex b) (c : ℕ × ℕ) :
    toLex (c + a) < toLex (c + b) := by
  rw [Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (Nat.add_lt_add_left h _)
  · exact Or.inr ⟨congrArg (c.1 + ·) h, Nat.add_lt_add_left h' _⟩

/-- Every finite plane quotient over a field lies in a Young-diagram chart.
The resulting monomial basis uses the same `cellMono` convention as the chart
family equivalence. -/
theorem exists_monomialBasisOf (I : Ideal (MvPolynomial (Fin 2) K))
    [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] : ∃ μ, MonomialBasisOf μ I := by
  classical
  let B := MvPolynomial (Fin 2) K ⧸ I
  let v : Lex (ℕ × ℕ) → B := fun c => Ideal.Quotient.mk I (cellMono (ofLex c))
  let D : Set (Lex (ℕ × ℕ)) := {c | v c ∉ Submodule.span K (v '' Set.Iio c)}
  have hind : LinearIndepOn K v D := linearIndepOn_of_notMem_span_Iio v
  have hfin : D.Finite := Set.finite_coe_iff.mp hind.linearIndependent.finite
  have hspan (c : Lex (ℕ × ℕ)) : v c ∈ Submodule.span K (v '' D) := mem_span_standard_indices v c
  let C : Set (ℕ × ℕ) := ofLex '' D
  have hC : C.Finite := hfin.image ofLex
  have hmem (c : ℕ × ℕ) : c ∈ C ↔ toLex c ∈ D := by
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro h
      exact ⟨toLex c, h, rfl⟩
  have hlower : IsLowerSet C := by
    intro c d hdc hc
    rw [hmem] at hc ⊢
    intro hd
    let u := (c.1 - d.1, c.2 - d.2)
    have hu : u + d = c := Prod.ext (Nat.sub_add_cancel hdc.1) (Nat.sub_add_cancel hdc.2)
    let m := Algebra.lmul K B (v (toLex u))
    have hm (b : Lex (ℕ × ℕ)) : m (v b) = v (toLex (u + ofLex b)) :=
      mk_cellMono_mul I u (ofLex b)
    have hmap : (Submodule.span K (v '' Set.Iio (toLex d))).map m ≤
        Submodule.span K (v '' Set.Iio (toLex c)) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [hm]
      refine ⟨_, ?_, rfl⟩
      rw [Set.mem_Iio, ← hu]
      exact toLex_add_lt_toLex_add hb u
    apply hc
    have hmv := hmap (Submodule.mem_map_of_mem hd)
    rwa [hm, ofLex_toLex, hu] at hmv
  let μ : YoungDiagram := ⟨hC.toFinset, by simpa only [Set.Finite.coe_toFinset] using hlower⟩
  let e : Cell μ ≃ D :=
    { toFun := fun c => ⟨toLex c.1, (hmem _).mp (hC.mem_toFinset.mp c.2)⟩
      invFun := fun c => ⟨ofLex c.1, hC.mem_toFinset.mpr ((hmem _).mpr c.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨μ, hind.linearIndependent.comp e e.injective, eq_top_iff.mpr ?_⟩
  have he : Set.range (fun c : Cell μ => Ideal.Quotient.mk I (cellMono c.1)) = v '' D := by
    ext b
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, (e c).2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨e.symm ⟨c, hc⟩, rfl⟩
  rw [he]
  intro b hb
  clear hb
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial d r =>
    have hm : (monomial d r : MvPolynomial (Fin 2) K) = MvPolynomial.C r * cellMono (d 1, d 0) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      rfl
    rw [hm, map_mul, show Ideal.Quotient.mk I (MvPolynomial.C r) = algebraMap K B r from rfl,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ r (hspan _)

end

end UnionCorr
