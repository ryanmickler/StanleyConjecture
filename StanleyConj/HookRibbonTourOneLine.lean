import StanleyConj.HookRibbonTourLabelOrder

/-!
# Positive completions on a nonminimal line

This proves the nonshortest case of Theorem 7 in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §6,
and the same case for the residual ranks of `residual_tour.md`
at `559f43b`, §5. The argument also works if the prescribed set
is on the boundary. Only the two proposed completions need to
agree on the opposite line.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Tours.LargeLink Words Words.TourHecke Equiv Finset

/-- Ridge signs alone imply uniqueness of a positive completion
one site above a prescribed set. -/
theorem positive_ridge_unique {E Z : Type*} [DecidableEq E] {M : Machine E Z}
    {X : Finset (Finset E)} {F G P : Finset E} (opp : M.Opposite X)
    (hf : F ∈ X) (hg : G ∈ X) (cf : P.card + 1 = F.card) (cg : P.card + 1 = G.card)
    (pf : M.PositiveOver P F) (pg : M.PositiveOver P G) : F = G := by
  obtain ⟨x,hx,e⟩ := exists_erase_eq pf.1 cf
  obtain ⟨y,hy,f⟩ := exists_erase_eq pg.1 cg
  by_cases ne : x = y
  · subst y
    rw [← insert_erase hx,e,← f,insert_erase hy]
  · have he := opp _ hf _ hg _ hx _ hy ne (e.trans f.symm)
    exact (pf.2 x hx (by rw [← e]; simp) (he.mpr (pg.2 y hy (by rw [← f]; simp)))).elim

variable {n a b : ℕ} {P S T O : Finset (LSite (n+1))}
  {s : Bool} {w : Slot (n+1)} {d : Bool → ℕ → Bool × ℕ}
  {M : Machine (Site (n+1)) State}

/-- The word with every available comparison set to cross attains
its own blocks and output with the least possible number of crossings. -/
def Shortest (P : Finset (LSite (n+1))) : Prop :=
  requiresCrossings (n+1) (firstBlock (n+1) (wordPerm (lineWords P).1)) 1
    (wordPerm (lineWords P).1 * wordPerm (lineWords P).2)
    ((lineWords P).1.length + (lineWords P).2.length)

/-- A ridge with opposite support O has exactly one fewer site
than each of its completions with the same O. -/
theorem withLine_card_step (s : Bool) (O : Finset (LSite (n+1))) (h : P.card + 1 = S.card) :
    (withLine s P O).card + 1 = (withLine s S O).card := by
  cases s <;> simp [withLine] <;> omega

/-- **The nonshortest case with the actual tour signs.** If the
available word on one line is nonminimal for its own data then
two positive completions adding two sites to that line and no
sites to the other must agree. The circuit and ridge rules are
the only inputs about the machine. -/
theorem nonminimal_unique_line (m : SlotMachine M d w) (rule : CircuitRule (n+1) a b d)
    (opp : M.Opposite (pairedFacets (n+1) a b))
    (bad : ¬ Shortest P) (gap : P.card + 2 = S.card)
    (hf : withLine s S O ∈ pairedFacets (n+1) a b)
    (hg : withLine s T O ∈ pairedFacets (n+1) a b)
    (pf : M.PositiveOver (withLine s P O) (withLine s S O))
    (pg : M.PositiveOver (withLine s P O) (withLine s T O)) : S = T := by
  classical
  let A := if s then b else a
  let B := if s then a else b
  let I := ({label S,label T} : Finset (List (ℕ × ℕ)))
  have hs : S ∈ supports (n+1) A B := by simpa only [line_withLine] using paired_line hf s
  have ht : T ∈ supports (n+1) A B := by simpa only [line_withLine] using paired_line hg s
  have ps : P ⊆ S := fun _ h => mem_withLine.mp (pf.1 (mem_withLine.mpr h))
  have pt : P ⊆ T := fun _ h => mem_withLine.mp (pg.1 (mem_withLine.mpr h))
  have ex : ∀ i ∈ I, ∃ U ∈ supports (n+1) A B, P ⊆ U ∧ label U = i ∧
      withLine s U O ∈ pairedFacets (n+1) a b := by
    intro i hi
    simp [I] at hi
    rcases hi with rfl|rfl
    · exact ⟨S,hs,ps,rfl,hf⟩
    · exact ⟨T,ht,pt,rfl,hg⟩
  choose! rep supp sub lab fac using ex
  have diff (i) (hi : i ∈ I) : P.card + 2 = (rep i).card :=
    gap.trans ((mem_supports.mp hs).1.trans (mem_supports.mp (supp i hi)).1.symm)
  have inj : Set.InjOn (fun i => label (rep i)) I := by
    intro i hi j hj e
    exact (lab i hi).symm.trans (e.trans (lab j hj))
  have : Nonempty (Fin (n+1+n+1) ↪ ℕ) := ⟨⟨Fin.val,Fin.val_injective⟩⟩
  choose! pr valid using fun i hi => order_for_label m rule (fac i hi)
  let choices (Q : Finset (LSite (n+1))) :=
    I.sigma fun i => positiveSupports A B Q (rep i) (pr i)
  have unique : (choices P).card ≤ 1 := by
    rw [show (choices P).card = ∑ i ∈ I, (positiveSupports A B P (rep i) (pr i)).card
      from card_sigma _ _]
    apply positiveSupports_nonminimal pr supp sub diff inj bad
    intro Q _ step _
    rw [← show (choices Q).card = ∑ i ∈ I, (positiveSupports A B Q (rep i) (pr i)).card
      from card_sigma _ _,card_le_one]
    rintro ⟨i,U⟩ hu ⟨j,V⟩ hv
    obtain ⟨hi,mu⟩ := mem_sigma.mp hu
    obtain ⟨hj,mv⟩ := mem_sigma.mp hv
    obtain ⟨su,pu,lu,ou⟩ := mem_filter.mp mu
    obtain ⟨sv,pv,lv,ov⟩ := mem_filter.mp mv
    obtain ⟨fu,qu⟩ := valid i hi U su lu
    obtain ⟨fv,qv⟩ := valid j hj V sv lv
    have size (W) (hw : W ∈ supports (n+1) A B) : Q.card + 1 = W.card := by
      rw [(mem_supports.mp hw).1.trans (mem_supports.mp hs).1.symm]
      omega
    have eq := positive_ridge_unique opp fu fv (withLine_card_step s O (size U su))
      (withLine_card_step s O (size V sv)) ((qu Q pu).mp ou) ((qv Q pv).mp ov)
    have e : U = V := by rw [← line_withLine s U O,eq,line_withLine]
    subst V
    have f : i = j := inj hi hj (lu.symm.trans lv)
    subst j
    rfl
  have mem (U) (hy : U ∈ supports (n+1) A B) (hi : label U ∈ I) (h : P ⊆ U)
      (o : M.PositiveOver (withLine s P O) (withLine s U O)) : ⟨label U,U⟩ ∈ choices P := by
    have e := (lab (label U) hi).symm
    exact mem_sigma.mpr ⟨hi,mem_filter.mpr ⟨hy,h,e,((valid _ hi U hy e).2 P h).mpr o⟩⟩
  have eq := card_le_one.mp unique _ (mem S hs (by simp [I]) ps pf) _
    (mem T ht (by simp [I]) pt pg)
  exact congrArg (fun x : Σ _ : List (ℕ × ℕ), Finset (LSite (n+1)) => x.2) eq

end SymFun.HookRibbon.Circular.Connected
