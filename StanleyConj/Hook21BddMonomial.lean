import StanleyConj.Hook21BddPhysical
import StanleyConj.Hook21BddRealization
import StanleyConj.Hook21BddSupportSpace

/-!
# Physical exponents of the lattice lifts

Section 6 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026) uses the
same Laurent monomial in the demand coordinates and the cone coordinates.
We identify its two exponents over the integers in the former coordinates
and over the rationals in the latter. All labels are kept distinct, even
when they specialize to equal characters.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open SymFun YoungDiagram Hook21Mac StanleySmooth.MacAux Finset

variable {μ lam : YoungDiagram} {m n k : ℕ}

/-- Exponent of one variable in the demand weight when the node
monomials have exponents `a` on rows and `b` on columns. -/
def exponent (a b : Fin n → ℤ) : Demands n →+ ℤ where
  toFun p := (∑ i, a i * -p.1 i) + ∑ i, b i * -p.2 i
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add, mul_add, sum_add_distrib]
    ring

/-- The two physical powers contributed by all node factors. -/
theorem weight_monomial (a b c d : Fin n → ℤ) (p : Demands n) :
    demandWeight (fun i => qtMono (a i) (b i)) (fun i => qtMono (c i) (d i)) p =
      qtMono (exponent a c p) (exponent b d p) := by
  have hprod (z : QQt) (hz : z ≠ 0) (f : Fin n → ℤ) (s : Finset (Fin n)) :
      (∏ i ∈ s, z ^ f i) = z ^ ∑ i ∈ s, f i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, zpow_add₀ hz, ih]
  have h (u v : Fin n → ℤ) (r : Fin n → ℤ) :
      (∏ i, qtMono (u i) (v i) ^ (-r i)) =
        qtMono (∑ i, u i * -r i) (∑ i, v i * -r i) := by
    simp only [qtMono, mul_zpow, ← zpow_mul, prod_mul_distrib,
      hprod macQ macQ_ne_zero, hprod macT macT_ne_zero]
  rw [demandWeight, h a b, h c d, qtMono_mul]
  rfl

variable (hn : (KTT.stripCols μ lam).card = m + 1)

local notation "c" => compCol μ lam hn
local notation "ξ" => zetaRowQ μ lam hn
local notation "C" => zetaColQ μ lam hn

/-- Row and column contribution to the power of `q` in a lift. -/
def qExponent : Demands (m+1) →+ ℤ :=
  exponent (fun i => (c i : ℤ) + 1) (fun i => -(c i : ℤ))

/-- Row and column contribution to the power of `t` in a lift. -/
def tExponent : Demands (m+1) →+ ℤ :=
  exponent (fun i => -(firstRow μ lam hn i + 1)) (fun i => lastRow μ lam hn i + 1)

/-- The integral Laurent monomial of a point with first cost `a`. -/
def monomial (p : Demands (m+1)) (a : ℤ) : QQt :=
  demandWeight ξ C p * (macQ / macT) ^ a

/-- In the physical variables each unit of first cost contributes
one to the power of `q` and minus one to the power of `t`. -/
theorem monomial_eq (p : Demands (m+1)) (a : ℤ) :
    monomial hn p a = qtMono (qExponent hn p + a) (tExponent hn p - a) := by
  have he : demandWeight ξ C p = qtMono (qExponent hn p) (tExponent hn p) :=
    weight_monomial _ _ _ _ _
  have hb : (macQ / macT) ^ a = qtMono a (-a) := by
    rw [qtMono, div_zpow, zpow_neg, div_eq_mul_inv]
  rw [monomial, he, hb, qtMono_mul, sub_eq_add_neg]

/-- Multiplication of Laurent monomials adds the demands and costs. -/
theorem monomial_add (p q : Demands (m+1)) (a b : ℤ) :
    monomial hn (p+q) (a+b) = monomial hn p a * monomial hn q b := by
  rw [monomial, monomial, monomial, weight_add (row_ne hn) (col_ne hn),
    zpow_add₀ (div_ne_zero macQ_ne_zero macT_ne_zero)]
  ring

/-- Each generator has the signed character of its physical label. -/
theorem monomial_vector (hL : LShaped μ lam k) (i : Index m) :
    monomial hn (vector i) (cost i) = (physicalLabel hn k i).character := by
  rcases i with ij | i | j
  · by_cases hi : ij = corner m
    · subst ij
      rw [monomial, vector, cost, if_pos rfl, if_pos rfl, zpow_natCast, mul_comm]
      change pivot (macQ / macT) ξ C = _
      rw [physical_pivot hn hL]
      simp [physicalLabel, Label.character, Label.h]
    · rw [physicalLabel, if_neg hi, monomial, cost, if_neg hi, zpow_zero, mul_one,
        vector, if_neg hi, ← Prod.eta ij, square_character hn hL.1]
      simp [demandWeight, squareVec, pairVec, unit, Pi.single_apply]
  · rw [monomial, vector, evenVec, pairVec, weight_add (row_ne hn) (col_ne hn),
      weight_unit, weight_unit, cost, zpow_one]
    simpa [physicalLabel, evenLabel, Label.character, Label.h, node, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using even_character hn i
  · rw [monomial, vector, oddVec, pairVec, weight_add (row_ne hn) (col_ne hn),
      weight_unit, weight_unit, cost, zpow_one]
    simpa [physicalLabel, node, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using odd_character hn hL.1 j

/-- No physical geometric denominator vanishes on an L-shaped triple. -/
theorem character_ne (hL : LShaped μ lam k) (i : Index m) :
    1 - (physicalLabel hn k i).character ≠ 0 := by
  rcases i with ij | i | j
  · by_cases hi : ij = corner m
    · subst ij
      rw [← monomial_vector hn hL, monomial, vector, cost, if_pos rfl, if_pos rfl,
        zpow_natCast, mul_comm]
      exact physical_pivot_ne hn hL
    · rw [physicalLabel, if_neg hi, ← Prod.eta ij, square_character hn hL.1]
      exact physical_poles hn hL.1 _ _
  · have hi := ff_lt_ee hn i
    have h := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0)
      (j := lam.colLen (c i) - μ.colLen (c i)) (Or.inr (by omega))
    simpa [physicalLabel, evenLabel, Label.character, Label.h, ne_eq, sub_eq_zero,
      eq_comm (a := (1 : QQt)), inv_eq_one] using h
  · have hi := compCol_strictMono μ lam hn (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    exact one_sub_macQ_pow_mul_macT_pow_ne_zero (i := c j.succ - c j.castSucc)
      (j := μ.colLen (c j.castSucc) - lam.colLen (c j.succ)) (Or.inl (by omega))

/-- Signed exponent in a physical label. -/
def signed (d : Label → ℕ) (z : Label) : ℤ :=
  if z.negative then -(d z : ℤ) else d z

/-- The two physical exponents of a single generator follow from
the injectivity of Laurent monomials in the two parameters. -/
theorem signed_vector (hL : LShaped μ lam k) (i : Index m) :
    qExponent hn (vector i) + cost i = signed Label.a (physicalLabel hn k i) ∧
    tExponent hn (vector i) - cost i = signed Label.b (physicalLabel hn k i) := by
  apply qtMono_inj
  rw [← monomial_eq, monomial_vector hn hL]
  generalize physicalLabel hn k i = z
  cases h : z.negative <;> simp [Label.character, signed, qtMono, h, Label.h, mul_comm]

/-- The rational expression in the cone sign theorem is the price
given by the signed exponent of each generator. -/
theorem price_signed {x : Index m → ℚ} {F : Finset (Index m)}
    (hs : Subdivision.active x ⊆ F) (z : Index m → Label) (d : Label → ℕ) :
    price (fun i => signed d (z i)) x = liftExponent z F x d := by
  rw [price, Fintype.linearCombination_apply, liftExponent]
  rw [← sum_subset (subset_univ F) (fun i _ hi => by
    rw [Subdivision.active_subset.mp hs i hi, zero_smul])]
  apply sum_congr rfl
  intro i _
  cases h : (z i).negative <;> simp [signed, h]

/-- The exponents of an integral lift are the rational sums of
signed physical exponents used by `ConeSum`. -/
theorem lift_exponents (hL : LShaped μ lam k)
    {x : Index m → ℚ} {p : Demands (m+1)} {t : ℤ} {F : Finset (Index m)}
    (hx : 0 ≤ x) (hs : Subdivision.active x ⊆ F) (hr : Realizes x p t) :
    ((qExponent hn p + t : ℤ) : ℚ) = liftExponent (physicalLabel hn k) F x Label.a ∧
    ((tExponent hn p - t : ℤ) : ℚ) = liftExponent (physicalLabel hn k) F x Label.b := by
  rw [← price_signed hs, ← price_signed hs, Int.cast_add, Int.cast_sub, ← hr.first,
    ← hr.evaluate hx (qExponent hn), ← hr.evaluate hx (tExponent hn)]
  simp only [price, Fintype.linearCombination_apply, smul_eq_mul, ← sum_add_distrib,
    ← sum_sub_distrib]
  constructor
  · exact sum_congr rfl fun i _ => by rw [← mul_add, ← Int.cast_add, (signed_vector hn hL i).1]
  · exact sum_congr rfl fun i _ => by rw [← mul_sub, ← Int.cast_sub, (signed_vector hn hL i).2]

end UnionCorr.Zeta.HookFan.Lattice
