import StanleyConj.HookRibbonScaledNormal

/-!
# Physical diagrams and the saturated hook coefficient

The two endpoint orders realize the node ratios of (5) in
`notes/hook_family/scaled_dilation.md` at `da87d9f`. At dilation one
the two regular sections preserve the K-character. Consequently the
plane value of the matrix formula (2) is the Macdonald coefficient.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Characters Circular Finset Geo UnionCorr UnionCorr.StairTC UnionCorr.Window Nodal

/-- A hook chart with the endpoints ordered from right to left. The two
profiles are precisely the horizontal and vertical lengths of the spans
and gaps. A zero residual rank is allowed in this matrix calculation. -/
structure Diagram (a b : ℕ) where
  /-- First input. -/
  μ : YoungDiagram
  /-- Output. -/
  lam : YoungDiagram
  /-- The skew shape exists. -/
  le : μ ≤ lam
  /-- Every component of the skew shape is a ribbon. -/
  sq : NoSquare μ lam
  /-- Bottom right ends of the ribbons. -/
  src : Fin (a+b+1) ≃ SourceEnd μ lam
  /-- Top left ends of the ribbons. -/
  tgt : Fin (a+b+1) ≃ TargetEnd μ lam
  /-- Horizontal distances. -/
  x : Profile (a+b+1)
  /-- Vertical distances. -/
  y : Profile (a+b+1)
  /-- Width and height minus one, in each ribbon. -/
  diag : ∀ i, (src i).val.val.2 = (tgt i).val.val.2 + x (.span i) ∧
    (tgt i).val.val.1 = (src i).val.val.1 + y (.span i)
  /-- Numbers of empty columns and rows between consecutive ribbons. -/
  gap : ∀ (i j : Fin (a+b+1)), i.val+1 = j.val →
    (tgt i).val.val.2 = (src j).val.val.2 + 1 + x (.gap i) ∧
    (src j).val.val.1 = (tgt i).val.val.1 + 1 + y (.gap i)

namespace Diagram

variable {a b : ℕ} (T : Diagram a b)

/-- Hook arm before removing horizontal edges. -/
def arm := a + skewHEdges T.μ T.lam

/-- Hook leg before removing vertical edges. -/
def leg := b + skewVEdges T.μ T.lam

/-- The second input. -/
def hook := hookShape T.arm T.leg

/-- The decomposition into edges and sources recovers the size condition. -/
theorem size : T.lam.size = T.μ.size + T.hook.size := by
  have he := Fintype.card_congr (colE T.sq T.src)
  have hc : (T.lam.cells \ T.μ.cells).card + T.μ.cells.card = T.lam.cells.card :=
    card_sdiff_add_card_eq_card T.le
  simp only [Skew, Fintype.card_coe, Blk, Fintype.card_sum, Fintype.card_fin] at he
  rw [hook, size_hookShape]
  unfold arm leg YoungDiagram.size
  omega

/-- The number of ribbons fixes the two residual ranks. Every supported
triple with this hook therefore has a diagram in the indicated order. -/
theorem exists_of_edges {μ lam : YoungDiagram} {r l : ℕ}
    (hle : μ ≤ lam) (hsq : NoSquare μ lam)
    (hs : lam.size = μ.size + (hookShape r l).size)
    (hh : r = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam) :
    ∃ T : Diagram a b, T.μ = μ ∧ T.lam = lam ∧ T.arm = r ∧ T.leg = l := by
  obtain ⟨s,t,hd,hg⟩ := physical_endpoint_orders hle hs hh hv hsq
  let x : Profile (a+b+1)
    | .span i => (s i).val.val.2 - (t i).val.val.2
    | .gap i => if h : i.val+1 < a+b+1 then
        (t i).val.val.2 - ((s ⟨i.val+1,h⟩).val.val.2 + 1) else 0
    | _ => 0
  let y : Profile (a+b+1)
    | .span i => (t i).val.val.1 - (s i).val.val.1
    | .gap i => if h : i.val+1 < a+b+1 then
        (s ⟨i.val+1,h⟩).val.val.1 - ((t i).val.val.1 + 1) else 0
    | _ => 0
  refine ⟨⟨μ, lam, hle, hsq, s, t, x, y, ?_, ?_⟩, rfl, rfl, hh.symm, hv.symm⟩
  · intro i
    exact ⟨(Nat.add_sub_of_le (hd i).1).symm, (Nat.add_sub_of_le (hd i).2).symm⟩
  · intro i j e
    have h : i.val+1 < a+b+1 := e.symm ▸ j.isLt
    have ej : (⟨i.val+1,h⟩ : Fin (a+b+1)) = j := Fin.ext e
    have hle := hg i j (by omega)
    simp only [x, y, h, ↓reduceDIte, ej]
    omega

/-- The normal weights outside the circular matrix space, with multiplicity. -/
abbrev normals := normalList T.μ T.lam T.arm T.leg

/-- Sign condition for every external linear equation. -/
theorem signs (i : NormalIndex T.μ T.lam T.arm T.leg) : NormalSign (T.normals i) := by
  have hi : T.normals i ∈ (hookNormalWts T.arm T.leg T.μ T.lam).map addDeg :=
    Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt)
  obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp hi
  rw [← he]
  simpa [NormalSign, addDeg] using normalSign_hook T.le T.sq hw

/-- Exponent of the first plane parameter in the unsigned Claim K factor. -/
def C := armSum T.μ + armSum T.hook

/-- Exponent of the second plane parameter in the unsigned Claim K factor. -/
def B := legSum T.lam + T.lam.size

/-- Equation (2), evaluated on the chosen axes. For positive residual
ranks this is the saturated coefficient. At a zero rank this definition
still uses the matrix section, so the smooth coefficient is treated separately. -/
def sectionCoefficient {σ : Type} [Fintype σ] (D : Axes σ (a+b+1)) : Rat σ :=
  external D T.lam.size T.C T.B T.normals * matrixK a b (chamber D T.x T.y)

/-- The signed plane unit in the character formula is exactly the one
in Claim K, including the transpose on the two inputs. -/
theorem planeUnit :
    (-1 : QQt)^T.lam.size * laurent (unitDegree T.C T.B ∘ (plane (a+b+1)).dir) =
    macClaimKFactor T.μ T.hook T.lam := by
  rw [macClaimKFactor, macMono_eq, laurent, Fin.prod_univ_two]
  change _ * (indet (0 : Fin 2) ^ (T.C : ℤ) * indet (1 : Fin 2) ^ (T.B : ℤ)) = _
  rw [zpow_natCast, zpow_natCast]
  rfl

/-- The diagonal and consecutive gap equalities give the entire matrix
grading on the physical plane, including the two pivots. -/
theorem match_plane (i : YCoord (a+b+1)) :
    laurent (macAxes (addDeg ((rankBlockData (r := T.arm) (l := T.leg)
      (a := a) (b := b) rfl rfl T.sq T.src T.tgt).residual i))) =
      let c := chamber (plane (a+b+1)) T.x T.y
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values)
        (nodeYU c.values) (wY a b i) := by
  let R := rankBlockData (r := T.arm) (l := T.leg) (a := a) (b := b)
    rfl rfl T.sq T.src T.tgt
  let E : Wt (a+b+1) →+ (Fin 2 → ℤ) :=
    { toFun := fun w j => dilation 1 (circularTorus R w) j.castSucc
      map_zero' := by ext j; simp
      map_add' := by intro w v; ext j; simp }
  rw [macAxes_residual]
  refine chamber_wY E _ ?_ ?_ ?_ i
  · ext j
    fin_cases j <;> simp [E, dilation_beta, chamber, plane, Fin.castSucc, loopDegree]
  · intro k
    have h := T.diag k
    ext j
    fin_cases j <;> simp [E, dilation_tt, chamber, plane, Fin.castSucc, degree,
      geometry, R, rankBlockData] <;> omega
  · intro k hk
    have h := T.gap k ⟨k.val+1,hk⟩ rfl
    ext j
    fin_cases j <;> simp [E, dilation_tt, chamber, plane, Fin.castSucc, degree,
      geometry, R, rankBlockData] <;> omega

/-- At `u=1` and physical span and gap values, the coefficient of the
regular section equals the Macdonald coefficient for every residual rank. -/
theorem physical {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    T.sectionCoefficient (plane _) = macPair macQ macT P T.μ T.hook T.lam := by
  obtain ⟨A⟩ := TangentCoordinates.nonempty T.μ T.hook T.lam
  have h := restrictedCoefficient_eq_matrixK A.planeGrading
    (WGA.windowGermTCw _ _ _ T.le T.size) T.le T.size
    (a := a) (b := b) rfl rfl T.sq T.src T.tgt macAxes
    (chamber (plane _) T.x T.y) T.match_plane (pivotFibre_holds a b)
  have en : univ.val.map T.normals = (hookNormalWts T.arm T.leg T.μ T.lam).map addDeg :=
    Multiset.map_univ_coe _
  have eq (w : Weight) : linear w ∘ (plane (a+b+1)).dir = macAxes w := by
    funext j
    fin_cases j <;> rfl
  rw [← torusCoefficient_macAxes A.planeGrading hP, torusCoefficient_eq]
  erw [h,
    Characters.planeMap_refl, RingHom.id_apply, sectionCoefficient, external, T.planeUnit,
    mul_assoc]
  simp only [eq]
  have he := congrArg (fun m : Multiset Weight =>
    (m.map fun γ => 1 - laurent (macAxes γ)).prod) en
  rw [← he, Multiset.map_map]
  rfl

end Diagram
end SymFun.HookRibbon.Scaled
