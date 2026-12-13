import StanleyConj.SmoothHornFlagOpen
import StanleyConj.SmoothHornPerturbation

/-!
# The Schubert flag test at multiplicity one

We use the invariant sections in Belkale, *Geometric proof of a conjecture
of Fulton*, arXiv:math/0511664v1, §3.5, for the two-block argument in
§2 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). The output partition
is complemented in the rectangle. We reverse both lists of output labels
so that exactly the entries outside the original diagram are tested.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flags

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {r w : ℕ} {μ ν lam : YoungDiagram}

/-- The partition fits in a rectangle with `r` rows and `w` columns. -/
def Fits (r w : ℕ) (ρ : YoungDiagram) : Prop :=
  ρ.length ≤ r ∧ ρ.rowLen 0 ≤ w

/-- A numbering gives the row and column labels independent of the ambient
coordinate type. The output equations test the complement of the output. -/
def boxes (u : ι ≃ Fin r) (v : κ ≃ Fin w) (μ ν lam : YoungDiagram) : Pattern ι κ
  | .left, i, j => ((u i).val, (v j).val) ∈ μ
  | .right, i, j => ((u i).val, (v j).val) ∈ ν
  | .out, i, j => ((u i).val, (v j).val) ∉ lam

/-- The two input lists are ordered normally. For the output we order
each list backwards to accommodate the rotated complement. -/
def flagIndex (s : Side) (i : Fin r) : Fin r :=
  match s with
  | .out => i.rev
  | _ => i

/-- The three partitions for Schubert multiplication to the point class,
in the convention of Fulton, arXiv:math/9908012v3, equations (21)–(23). -/
def schubertPart (μ ν lam : YoungDiagram) (w : ℕ) (s : Side) (i : Fin r) : ℕ :=
  match s with
  | .left => μ.rowLen i
  | .right => ν.rowLen i
  | .out => w - lam.rowLen i.rev

/-- The coordinate equations of Belkale's `Hom_I`, Definition 2.4.
The column list represents the covectors cutting out a quotient flag,
ordered starting with the annihilator of the last proper subspace. -/
def schubert (u : ι ≃ Fin r) (v : κ ≃ Fin w) (μ ν lam : YoungDiagram) : Pattern ι κ :=
  fun s i j => (flagIndex s (v j)).val <
    schubertPart μ ν lam w s (flagIndex s (u i))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Reversing both lists for the output turns the Schubert equations
into precisely the tests on the boxes outside the output diagram. -/
theorem schubert_eq (u : ι ≃ Fin r) (v : κ ≃ Fin w) :
    schubert u v μ ν lam = boxes u v μ ν lam := by
  funext s i j
  apply propext
  cases s <;> simp only [schubert, schubertPart, flagIndex, Fin.rev_rev,
    boxes, YoungDiagram.mem_iff_lt_rowLen, Fin.val_rev]
  omega

/-- **Cited theorem.** For a top-degree triple with positive Schubert
intersection number `d`, each triple of quotient flags defines an invariant
section in dimension `d`. Its nonvanishing at the first flags means the
incidence space of linear maps is zero. There are `d` pairs of flags with
diagonal nonzero evaluations.

**Source.** Prakash Belkale, *Geometric proof of a conjecture of Fulton*,
[Adv. Math. 216 (2007), 346–357](https://doi.org/10.1016/j.aim.2007.05.013),
[arXiv:math/0511664v1](https://arxiv.org/pdf/math/0511664v1), §2.3,
Definition 2.4 (2.2), p. 3, the fixed setting on pp. 3–4, (3.1)–(3.2)
on p. 5 and §3.5 on p. 6. Checked the definitions, dimension identity,
zero set and diagonal evaluations in the versioned PDF on 11 December
2026. Section 3.5 recalls the construction from the paper cited there as
[I]. We use that account. For the identification of the intersection
number with the Schur coefficient, see William Fulton, *Eigenvalues,
invariant factors, highest weights, and Schubert calculus*,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3),
(21)–(23), pp. 16–17 and Proposition 3, p. 22, checked in the versioned
PDF on the same date. The project reads this integer in ℚ.

Here `n = r + w`. Use the three weights `schubertPart`, so the size
hypothesis gives total codimension `r * w`. In the chosen flag order
the row vectors of `A` span the successive subspaces of the source.
The first `k` covectors of `B` cut out the subspace of dimension `w - k`
in the target. Thus (2.2) requires the first `λₐ` covectors to vanish on
the image of basis vector number `a`. Earlier vectors already satisfy this
condition by decreasing row lengths. The map on row vectors is right
multiplication by `M`. This is exactly `Transverse (schubert ...)` for
the zero space of maps. Use bases in the section space and the evaluation
lines. Values on singular lists may be extended by zero. -/
theorem belkale_0511664v1_sec_3_5_sections (u : ι ≃ Fin r) (v : κ ≃ Fin w)
    (hr : 0 < r) (hw : 0 < w) (hm : Fits r w μ) (hn : Fits r w ν)
    (hl : Fits r w lam) (hs : lam.size = μ.size + ν.size) (hc : 0 < lrCoeff μ ν lam) :
    ∃ d : ℕ, (d : ℚ) = lrCoeff μ ν lam ∧
      ∃ (θ : Frames κ → Fin d → ℂ) (ev : Frames ι → (Fin d → ℂ) →ₗ[ℂ] ℂ),
        (∀ A B, Bases A → Bases B →
          (ev A (θ B) ≠ 0 ↔ Transverse (schubert u v μ ν lam) A B)) ∧
        ∃ (A : Fin d → Frames ι) (B : Fin d → Frames κ),
          (∀ i, Bases (A i) ∧ Bases (B i)) ∧
          ∀ i j, ev (A i) (θ (B j)) ≠ 0 ↔ i = j := by
  sorry

/-- A positive coefficient gives a transverse realization of the three
box conditions in any positive rectangle containing the diagrams. -/
theorem realized_of_positive (u : ι ≃ Fin r) (v : κ ≃ Fin w)
    (hr : 0 < r) (hw : 0 < w) (hm : Fits r w μ) (hn : Fits r w ν)
    (hl : Fits r w lam) (hs : lam.size = μ.size + ν.size) (hc : 0 < lrCoeff μ ν lam) :
    Realized (boxes u v μ ν lam) := by
  obtain ⟨d, hd, θ, ev, he, A, B, hb, he'⟩ :=
    belkale_0511664v1_sec_3_5_sections u v hr hw hm hn hl hs hc
  rw [← hd] at hc
  have h : 0 < d := by exact_mod_cast hc
  let i : Fin d := ⟨0, h⟩
  rw [← schubert_eq]
  exact ⟨A i, B i, (hb i).1, (hb i).2, (he _ _ (hb i).1 (hb i).2).mp
    ((he' i i).mpr rfl)⟩

/-- At multiplicity one every nonzero section spans. A first flag where
one such section is nonzero therefore works for every nonzero section. -/
theorem recombines_of_one (u : ι ≃ Fin r) (v : κ ≃ Fin w)
    (hr : 0 < r) (hw : 0 < w) (hm : Fits r w μ) (hn : Fits r w ν)
    (hl : Fits r w lam) (hs : lam.size = μ.size + ν.size) (hc : lrCoeff μ ν lam = 1) :
    Recombines (boxes u v μ ν lam) := by
  obtain ⟨d, hd, θ, ev, he, -⟩ :=
    belkale_0511664v1_sec_3_5_sections u v hr hw hm hn hl hs (by rw [hc]; exact zero_lt_one)
  rw [hc, Nat.cast_eq_one] at hd
  rw [← schubert_eq]
  intro A A' B B' ha ha' hb hb' h h'
  have ht := (he _ _ ha hb).mpr h
  have ht' := (he _ _ ha' hb').mpr h'
  have hne : θ B' ≠ 0 := fun hz => ht' (by rw [hz, map_zero])
  have hsp := (finrank_eq_one_iff_of_nonzero _ hne).mp
    (by rw [Module.finrank_pi, Fintype.card_fin, hd])
  obtain ⟨c, hcf⟩ := Submodule.mem_span_singleton.mp
    (show θ B ∈ Submodule.span ℂ {θ B'} from hsp.symm ▸ Submodule.mem_top)
  apply (he _ _ ha hb').mp
  intro hz
  exact ht (by rw [← hcf, map_smul, hz, smul_zero])

end UnionCorr.StanleySmooth.Horn.Flags
