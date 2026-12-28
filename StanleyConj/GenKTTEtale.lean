import StanleyConj.SmoothHornEtale
import StanleyConj.SmoothHornFixedColumns

/-!
# Tangent dimension after étale splitting of the union correspondence

For the separation argument in `notes/geometric_ktt/horn_separation.md`
§§2–3, consider a point of the union whose support has two disjoint groups.
We prove that the tangent dimension there is at most the sum of the tangent
dimensions at the points of the two smaller unions given by the groups. We
use the étale lift in `SmoothHornEtale` from §3, Lemma 5 of
`notes/stanley_8_5/smoothness_and_8_5.md`. The tangent spaces are those of the
reduced unions, and the two smaller unions need not be smooth.
-/

open MvPolynomial Module

namespace UnionCorr.StanleySmooth.Horn

open WGA

variable {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}

namespace Etale

open SmoothLag

/-- The matrix expressing the output monomial basis in the input blocks
has zero derivative in any direction with stationary inputs. Its entries
depend only on the two input tuples, even off the disjoint graph. -/
private theorem dMat_PT_zero (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p w : TVar μ ν lam → ℂ) (h₁ : comp1 w = 0) (h₂ : comp2 w = 0) :
    IdealMatch.dMat p w (PT e (X : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ)) = 0 := by
  let u (v : TVar μ ν lam → ℂ) := (jet p v).toRingHom ∘ (X : TVar μ ν lam → MvPolynomial _ ℂ)
  have hleft : first (u w) = first (u 0) := by
    funext i
    have hi : w (Sum.inl i) = 0 := congrFun h₁ i
    simp [first, u, jet_X, hi]
  have hright : second (u w) = second (u 0) := by
    funext i
    have hi : w (Sum.inr (Sum.inl i)) = 0 := congrFun h₂ i
    simp [second, u, jet_X, hi]
  have hb : blk (u w) = blk (u 0) := by
    funext d
    unfold first at hleft
    unfold second at hright
    rw [blk, blk, hleft, hright]
  have he : (PT e (X : TVar μ ν lam → MvPolynomial _ ℂ)).map (jet p w).toRingHom =
      (PT e (X : TVar μ ν lam → MvPolynomial _ ℂ)).map (jet p 0).toRingHom := by
    rw [map_PT, map_PT]
    change PT e (u w) = PT e (u 0)
    rw [PT, PT, hb]
  ext i j
  have h := congrArg TrivSqZeroExt.snd (congrFun (congrFun he i) j)
  simpa [IdealMatch.dMat, jet] using h

/-- On the disjoint graph, a tangent vector to the reduced union with
zero velocities in both inputs has zero output velocity. The invertible
basis change in the differentiated graph equations leaves both output
multiplication matrices stationary. -/
theorem comp3_eq_zero_of_mem_unionSet (hs : lam.size = μ.size + ν.size)
    {p w : TVar μ ν lam → ℂ} (hp : p ∈ unionSet μ ν lam)
    (hw : w ∈ tanAt (unionIdeal μ ν lam) p) (h₁ : comp1 w = 0) (h₂ : comp2 w = 0) :
    comp3 w = 0 := by
  have hm (d : Dir) : tanMat lam d (comp3 w) = 0 := by
    rw [tanMat_lam_eq_gauge (cellEquiv hs) hp hw, dMat_PT_zero _ p w h₁ h₂]
    simp [tanBlk, h₁, h₂, Matrix.fromBlocks_zero]
  exact Tangent.tan_inj _ (hm .x) (hm .y)

/-- At a disjoint graph point, a linear relation on both input velocities
induces the same relation on the output velocities. -/
private theorem output_relation {ι : Type} [Fintype ι] (hs : lam.size = μ.size + ν.size)
    {p : TVar μ ν lam → ℂ} (hp : p ∈ unionSet μ ν lam)
    (c : ι → ℂ) {v : ι → TVar μ ν lam → ℂ}
    (hv : ∀ i, v i ∈ tanAt (unionIdeal μ ν lam) p)
    (h₁ : ∀ j, ∑ i, c i • comp1 (v i) j = 0)
    (h₂ : ∀ j, ∑ i, c i • comp2 (v i) j = 0) :
    ∀ j, ∑ i, c i • comp3 (v i) j = 0 := by
  have hw : ∑ i, c i • v i ∈ tanAt (unionIdeal μ ν lam) p :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  have hl : comp1 (∑ i, c i • v i) = 0 := by
    funext j
    simp only [comp1, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    exact h₁ j
  have hr : comp2 (∑ i, c i • v i) = 0 := by
    funext j
    simp only [comp2, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    exact h₂ j
  intro j
  simpa only [comp3, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
    congrFun (comp3_eq_zero_of_mem_unionSet hs hp hw hl hr) j

end Etale

variable {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ} {y : TVar μ₂ ν₂ lam₂ → ℂ}

/-- Under the hypotheses of `etale_split`, the tangent dimension of the
reduced union at the separated point is at most the sum of the two
local tangent dimensions. Lift a basis through the three disjoint charts.
A relation among the lifted pairs gives a relation among the original
basis vectors by the graph equations in each chart. -/
theorem etale_split_finrank_le
    (hs : lam.size = μ.size + ν.size)
    (hm : μ.size = μ₁.size + μ₂.size) (hn : ν.size = ν₁.size + ν₂.size)
    (hl : lam.size = lam₁.size + lam₂.size) (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ)
    (h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν)
    (h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam)
    (h₄ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal μ₂ (comp1 y)))
    (h₅ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal ν₂ (comp2 y)))
    (h₆ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal μ₁ (comp1 x)))
    (h₇ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal ν₁ (comp2 x))) :
    finrank ℂ (tanAt (unionIdeal μ ν lam) z) ≤
      finrank ℂ (tanAt (unionIdeal μ₁ ν₁ lam₁) x) +
      finrank ℂ (tanAt (unionIdeal μ₂ ν₂ lam₂) y) := by
  let V := tanAt (unionIdeal μ ν lam) z
  let A := tanAt (unionIdeal μ₁ ν₁ lam₁) x
  let B := tanAt (unionIdeal μ₂ ν₂ lam₂) y
  let b := finBasis ℂ V
  have lift (i : Fin (finrank ℂ V)) : ∃ t : A × B,
      Etale.triple (comp1 t.1.val) (comp1 t.2.val) (comp1 (b i).val) ∈ tanAt (unionIdeal μ₁ μ₂ μ)
        (Etale.triple (comp1 x) (comp1 y) (comp1 z)) ∧
      Etale.triple (comp2 t.1.val) (comp2 t.2.val) (comp2 (b i).val) ∈ tanAt (unionIdeal ν₁ ν₂ ν)
        (Etale.triple (comp2 x) (comp2 y) (comp2 z)) ∧
      Etale.triple (comp3 t.1.val) (comp3 t.2.val) (comp3 (b i).val) ∈ tanAt (unionIdeal lam₁ lam₂ lam)
        (Etale.triple (comp3 x) (comp3 y) (comp3 z)) := by
    obtain ⟨-, -, l, r, hl', hr', hμ, hν, hlam⟩ :=
      Etale.split_velocity hs hm hn hl hz h₁ h₂ h₃ h₄ h₅ h₆ h₇ (b i).property
    exact ⟨(⟨l, hl'⟩, ⟨r, hr'⟩), hμ, hν, hlam⟩
  choose t ht using lift
  have hind : LinearIndependent ℂ t := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have ha (j : TVar μ₁ ν₁ lam₁) : ∑ i, c i • (t i).1.val j = 0 := by
      simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Submodule.coe_sum,
        Submodule.coe_smul, Submodule.coe_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        using congrArg (fun u : A × B => u.1.val j) hc
    have hb (j : TVar μ₂ ν₂ lam₂) : ∑ i, c i • (t i).2.val j = 0 := by
      simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Submodule.coe_sum,
        Submodule.coe_smul, Submodule.coe_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        using congrArg (fun u : A × B => u.2.val j) hc
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    apply Subtype.ext
    funext j
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    rcases j with j | j | j
    · exact Etale.output_relation hm h₁ c (fun i => (ht i).1)
        (fun k => ha (.inl k)) (fun k => hb (.inl k)) j
    · exact Etale.output_relation hn h₂ c (fun i => (ht i).2.1)
        (fun k => ha (.inr (.inl k))) (fun k => hb (.inr (.inl k))) j
    · exact Etale.output_relation hl h₃ c (fun i => (ht i).2.2)
        (fun k => ha (.inr (.inr k))) (fun k => hb (.inr (.inr k))) j
  simpa only [Fintype.card_fin, finrank_prod] using hind.fintype_card_le_finrank

/-- The split at a point fixed by abscissa scaling bounds the tangent
dimension by the sum for its two smaller triples. The size data of the
split imply size matching for the parent. -/
theorem FixedSplit.finrank_le (s : FixedSplit z x y)
    (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam)) :
    finrank ℂ (tanAt (unionIdeal μ ν lam) z) ≤
      finrank ℂ (tanAt (unionIdeal μ₁ ν₁ lam₁) x) +
      finrank ℂ (tanAt (unionIdeal μ₂ ν₂ lam₂) y) := by
  have hs : lam.size = μ.size + ν.size := by
    rw [s.hl, s.hm, s.hn, s.hs₁, s.hs₂]
    omega
  exact etale_split_finrank_le hs s.hm s.hn s.hl hz s.h₁ s.h₂ s.h₃ s.h₄ s.h₅ s.h₆ s.h₇

end UnionCorr.StanleySmooth.Horn
