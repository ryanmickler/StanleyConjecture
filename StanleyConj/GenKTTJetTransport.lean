import StanleyConj.GenKTTJetEquiv
import StanleyConj.GenKTTJetStable
import StanleyConj.GenKTTJetGrading

/-!
# Transport of the union scheme along the collision on finite jets

Section 2 of `notes/geometric_ktt/horn_separation.md` and Section 3 of
`notes/geometric_ktt/gktt_weights.md`. We compare the reduced union correspondence at two points of
the collision path through the jet algebras of the ambient chart and the images of the union ideal
in them. A `JetTransport` consists of isomorphisms of the ambient jet algebras at all orders. They
are compatible under truncation, identify the images of the union ideal and preserve horizontal
weight.

The exponential of a separating field gives a `JetTransport` between any two parameters.
`RowUnion.jetTransport` applies this to the monomial point and the disjoint point. It is the
statement at all finite orders that replaces the isomorphism of analytic germs in the written
argument. Lean does not construct an isomorphism of analytic germs.
-/

noncomputable section
namespace UnionCorr.KTT
open StanleySmooth StanleySmooth.Horn MvPolynomial

variable {T A B : Triple} {z : T.V → ℂ}

/-- The jet algebra of order `m` at the chart point `p`: polynomials on the ambient chart of `T`
modulo the `m`-th power of the ideal of `p`. -/
abbrev Triple.Jets (T : Triple) (p : T.V → ℂ) (m : ℕ) :=
  MvPolynomial T.V ℂ ⧸ WGA.ptIdeal p ^ m

/-- The image of the reduced union ideal of `T` in the jet algebra of order `m` at `p`. -/
def Triple.jetIdeal (T : Triple) (p : T.V → ℂ) (m : ℕ) : Ideal (T.Jets p m) :=
  (unionIdeal T.1 T.2.1 T.2.2).map (Ideal.Quotient.mk (WGA.ptIdeal p ^ m))

/-- Isomorphisms from the ambient jet algebras at `q` to those at `p`, at all orders, that identify
the images of the union ideal and preserve horizontal weight. The direction from `q` to `p` is that
of pullback of functions along a map taking `p` to `q`. -/
structure JetTransport (T : Triple) (p q : T.V → ℂ) where
  /-- The isomorphism from the jets of order `m` at `q` to the jets of order `m` at `p`. -/
  pull (m : ℕ) : T.Jets q m ≃ₐ[ℂ] T.Jets p m
  /-- For `m ≤ n`, the isomorphisms of orders `n` and `m` commute with the truncation maps from
  order `n` to order `m`. -/
  truncate {m n : ℕ} (hmn : m ≤ n) (x : T.Jets q n) :
    Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := WGA.ptIdeal p) hmn)
      (pull n x) = pull m
      (Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right (I := WGA.ptIdeal q) hmn) x)
  /-- A jet at `q` lies in the image of the union ideal if and only if the corresponding jet at `p`
  does. Hence the two ideals correspond, not only their radicals. -/
  equations (m : ℕ) (x : T.Jets q m) : pull m x ∈ T.jetIdeal p m ↔ x ∈ T.jetIdeal q m
  /-- The isomorphism takes the jet of a polynomial of horizontal weight `c` to the jet of a
  polynomial of horizontal weight `c`. -/
  horizontal (m : ℕ) {f : MvPolynomial T.V ℂ} {c : ℤ}
    (hf : f.IsWeightedHomogeneous T.horizontal c) :
    ∃ g : MvPolynomial T.V ℂ, g.IsWeightedHomogeneous T.horizontal c ∧
      Ideal.Quotient.mk _ g = pull m (Ideal.Quotient.mk _ f)

/-- **Transport along the collision path.** Let `H` be a separating field for the collision path of
the horizontally fixed point `z`. For any parameters `a` and `b` there is a `JetTransport` from the
jets at parameter `b` to the jets at parameter `a`. It is given by the exponential of `H` for time
`b - a`. The exponential and its inverse both preserve the images of the union ideal, because
differentiation along `H` maps the union ideal into itself. -/
theorem SeparatingField.transport {H : T.V → MvPolynomial T.V ℂ}
    (h : SeparatingField T z H) (hz : XFixedTriple z) (a b : ℂ) :
    Nonempty (JetTransport T (T.collision z a) (T.collision z b)) := by
  choose L hL hR using h.jetEquiv hz a b
  refine ⟨L, ?_, ?_, ?_⟩
  · intro m n hmn x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    change _ = L m (Ideal.Quotient.mk _ f)
    rw [hL, hL]
    exact jetExp_factor _ _ _ _ _ _ hmn _ _
  · intro m x
    constructor
    · intro hx
      obtain ⟨f,hf,he⟩ := (Ideal.mem_map_iff_of_surjective _
        Ideal.Quotient.mk_surjective).mp hx
      rw [← (L m).symm_apply_apply x, ← he, hR]
      exact jetExp_mem_map _ _ _ _ _ _ h.stable hf
    intro hx
    obtain ⟨f,hf,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hx
    rw [hL]
    exact jetExp_mem_map _ _ _ _ _ _ h.stable hf
  intro m f c hf
  rw [hL]
  exact jetExp_horizontal h.weight _ _ hf

/-- **Transport between the monomial point and the disjoint point.** Let `T` be the row union of `A`
and `B`, which have matching sizes and monomial points on their unions. If e(T) = e(A) + e(B), where
e is `Triple.tangentDim`, then there are a horizontally fixed point `z`, which is the disjoint union
of `A` moved up by one unit and `B` at the origin, and a `JetTransport` from the jets at `z` to the
jets at the monomial point of `T`. Either child can be empty. -/
theorem RowUnion.jetTransport (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ z : T.V → ℂ, XFixedTriple z ∧ JoinPoint T A B A.displaced 0 z ∧
      Nonempty (JetTransport T 0 z) := by
  obtain ⟨z,_,_,hz,J,_,hH⟩ := h.separatingField ha hb he
  refine ⟨z,hz,J,?_⟩
  simpa only [collision_zero hz, collision_one] using hH.transport hz 0 1

end UnionCorr.KTT
