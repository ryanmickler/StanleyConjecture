import StanleyConj.HookRibbonNodalProduct

/-!
# The annihilator graph pulled back to the nodal parameters

Codex, `bdd_hook_germ.md` at `52e4bc7`, §3, first step of (9). We
compare the graph and its scheme-theoretic pullback at the given
origins, allowing every rank of the skew pair. The comparison uses
finite-order inversion. Identifying the pullback with the matrix model
is a separate step.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial

variable (ν lam : YoungDiagram) (a b : ℕ)

/-- The matrix coordinates, in the first summand of `Window.ACoord`. -/
abbrev PairIdx := Dir × Skew ν lam × Skew ν lam

/-- Coordinates on the affine space of matrix offsets and nodal parameters. -/
abbrev GraphIdx := PairIdx ν lam ⊕ Param a b

/-- The annihilator graph pulled back to the principal open of the hook chart
and closed scheme-theoretically in the space of matrix offsets and parameters. -/
def graphIdeal : Ideal (Pol (GraphIdx ν lam a b)) :=
  pullIdeal (blockNum (PairIdx ν lam) a b) (blockDen (PairIdx ν lam) a b)
    (Aideal ν (hookShape a b) lam)

/-- The graph satisfies all Hilbert chart equations, including when the
graph itself is empty. -/
theorem chart_le_graph (μ : YoungDiagram) :
    (chartIdeal μ).map (rename Sum.inr) ≤ Aideal ν μ lam := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, Aideal, mem_vanishingIdeal_iff]
  intro z hz
  change eval z (rename Sum.inr f) = 0
  rw [eval_rename]
  exact (chartIdeal_le_ker_aeval (z ∘ Sum.inr)).mpr hz.2.2.1 hf

/-- Simultaneous linear substitution on the chart and matrix coordinates. -/
def graphLinear := (hookLinear a b).withFreeVars (PairIdx ν lam)

/-- At every finite order polynomial substitution gives the image ideal
of the localized pullback in the truncated ring. -/
theorem graphJetAt (n : ℕ) :
    ∃ F, (graphLinear ν lam a b).JetAt (Aideal ν (hookShape a b) lam)
      (graphIdeal ν lam a b) n F :=
  fractions_jet _ _ (graphLinear ν lam a b) (blockDen_zero _ _ _)
    (blockNum_linear _ _ _) (blockNum_chart _ _ _) _ n

/-- The rings of all infinitesimal neighbourhoods of the two graph
points are isomorphic, via substitutions with the prescribed linear part. -/
theorem graphJetEquiv (n : ℕ) :
    ∃ (F : Pol (ACoord ν (hookShape a b) lam) →ₐ[ℂ] Pol (GraphIdx ν lam a b))
      (e : (Pol _ ⧸ (Aideal ν (hookShape a b) lam ⊔ degGe n)) ≃ₐ[ℂ]
        (Pol _ ⧸ (graphIdeal ν lam a b ⊔ degGe n))),
      (graphLinear ν lam a b).Matches F ∧
      ∀ f, e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (F f) := by
  obtain ⟨F,hF⟩ := graphJetAt ν lam a b n
  obtain ⟨e,he⟩ := (graphLinear ν lam a b).jetEquiv (chart_le_graph ν lam _) hF
  exact ⟨F,e,hF.1,he⟩

/-- The differential identifies the two tangent cone rings. It leaves
all matrix coordinates unchanged and substitutes the chart linear parts. -/
theorem graphConeEquiv :
    ∃ e : (Pol _ ⧸ tangentConeIdeal (Aideal ν (hookShape a b) lam)) ≃ₐ[ℂ]
        (Pol _ ⧸ tangentConeIdeal (graphIdeal ν lam a b)),
      ∀ f, e (Ideal.Quotient.mk _ f) =
        Ideal.Quotient.mk _ ((graphLinear ν lam a b).L f) :=
  (graphLinear ν lam a b).coneEquiv (chart_le_graph ν lam _) (graphJetAt ν lam a b)

end SymFun.HookRibbon.Nodal
