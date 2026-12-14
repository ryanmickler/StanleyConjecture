import StanleyConj.Hook21FlowJack

/-!
# The subdivision-algebra relations of the hook Mészáros variables

Notation is as in `Hook21FlowMeszaros` and `Hook21FlowJack`. A box (i,j) has row i and column j.
In the Jack case tᵢⱼ := zᵢ + xⱼ (`jackNode`) is a matrix of tropical rank one and
x^J_e := −β/tₑ (`jackVariable`). In the lattice case Mᵢⱼ := ZᵢXⱼ (`node`) is a matrix of rank
one and xₑ := η Mₑ/(1 − Mₑ) (`meszaros`).

## Main results

* `mickler2026_laplace_four_term_iff`: for nonzero a, b, c, d,
  1/(abc) + 1/(abd) = 1/(cda) + 1/(cdb) holds if and only if d + c = a + b. Take a rectangle
  with corners (i,j), (k,l), (i,l), (k,j) and a = tᵢⱼ, b = tₖₗ, c = tᵢₗ, d = tₖⱼ. The left side
  is the Laplace transform of the triangulation of the cone over the rectangle along the
  diagonal {pᵢⱼ, pₖₗ}, and the right side is the transform of the triangulation along
  {pᵢₗ, pₖⱼ}. The condition d + c = a + b is the tropical rank-one condition on the rectangle.
* `mickler2026_jack_triangle_relation` and `mickler2026_jack_four_term_relation`: let t_b = 0
  for a box b = (p,q). For e = (p,j), e′ = (i,q) and f = (i,j), the Jack variables satisfy the
  triangle relation x_e x_{e′} = x_f (x_e + x_{e′}). Every rectangle at whose corners t is
  nonzero satisfies the four-term relation
  x_{ij} x_{kl} (x_{il} + x_{kj}) = x_{il} x_{kj} (x_{ij} + x_{kl}).
* `mickler2026_lattice_triangle_relation` and `mickler2026_lattice_four_term_relation`: let
  M_b = 1. The lattice variables satisfy the deformed triangle relation
  x_e x_{e′} = x_f (x_e + x_{e′} + η). Every rectangle at whose corners 1 − M is nonzero
  satisfies the deformed four-term relation
  x_{ij} x_{kl} (x_{il} + x_{kj} + η) = x_{il} x_{kj} (x_{ij} + x_{kl} + η).

The draft states the four-term relations for the rectangles that avoid b; the hypotheses here
exclude the rectangles through b, at which t or 1 − M vanishes.

The deformed triangle relation is the relation x_{ij} x_{jk} = x_{ik} (x_{ij} + x_{jk} + β) of the
subdivision algebra of Mészáros, *Root polytopes, triangulations, and the subdivision algebra*
I and II, Trans. Amer. Math. Soc. 363 (2011), arXiv:0904.2194 and arXiv:0904.3339, with η in
place of β and the box b as the middle index. This identification and the form of Mészáros's
relation are taken from §`sec:literature` of the draft; they were not checked against
Mészáros's papers. The Jack relations are the case η = 0. They are homogeneous, so they hold for
every scalar multiple of the variables 1/tₑ, in particular for x^J_e = −β/tₑ.

**Source.** Mickler, *One decomposition and two kernels*, unpublished draft
`hidden_structure_2/two_kernels.tex`, commit `7c8c884` of 10 August 2026: `eq:fourterm`,
`eq:mez` and `eq:mezb` in §`sec:fourterm`, stated there for xₑ = 1/tₑ; `eq:mezbeta` and
`eq:mezeta` in §`sec:disckernel`; and the comparison with the subdivision algebra in
§`sec:literature`. The draft takes b = (0,1), with t_b = 0. The Lean statements and their
proofs, which are direct calculations, are ours.
-/

noncomputable section

namespace MacdonaldFlow.Hook

variable {n : ℕ} {K : Type} [Field K]

/-- Mickler's `eq:fourterm`. For nonzero a, b, c and d,

  1/(abc) + 1/(abd) = 1/(cda) + 1/(cdb)  if and only if  d + c = a + b.

For the rectangle with corners (i,j), (k,l), (i,l), (k,j) and a = tᵢⱼ, b = tₖₗ, c = tᵢₗ,
d = tₖⱼ, the left side of the equation is the Laplace transform of the triangulation of the
cone over the rectangle along the diagonal {pᵢⱼ, pₖₗ}, and the right side is the transform of
the triangulation along {pᵢₗ, pₖⱼ}. The condition d + c = a + b is the tropical rank-one
condition tₖⱼ + tᵢₗ = tᵢⱼ + tₖₗ. -/
theorem mickler2026_laplace_four_term_iff {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    1 / (a * b * c) + 1 / (a * b * d) = 1 / (c * d * a) + 1 / (c * d * b) ↔ d + c = a + b := by
  have key : 1 / (a * b * c) + 1 / (a * b * d) - (1 / (c * d * a) + 1 / (c * d * b)) =
      (d + c - (a + b)) / (a * b * c * d) := by
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff]
  simp [ha, hb, hc, hd, sub_eq_zero]

/-- The Jack hooks satisfy the rectangle relation tᵢⱼ + tₖₗ = tᵢₗ + tₖⱼ: the matrix t has
tropical rank one. -/
theorem jackNode_rectangle (x z : Fin n → K) (i j k l : Fin n) :
    jackNode x z (i, j) + jackNode x z (k, l) = jackNode x z (i, l) + jackNode x z (k, j) := by
  simp only [jackNode]
  ring

/-- Mickler's `eq:mezb` for the Jack variables. Let b = (p,q) with t_b = 0, and let e = (p,j),
e′ = (i,q) and f = (i,j) be the other corners of a rectangle with b as a corner. If tₑ, t_{e′}
and t_f are nonzero, then x^J_e x^J_{e′} = x^J_f (x^J_e + x^J_{e′}), the triangle relation of
the subdivision algebra at η = 0. -/
theorem mickler2026_jack_triangle_relation (β : K) (x z : Fin n → K) {p q i j : Fin n}
    (hb : jackNode x z (p, q) = 0) (he : jackNode x z (p, j) ≠ 0)
    (he' : jackNode x z (i, q) ≠ 0) (hf : jackNode x z (i, j) ≠ 0) :
    jackVariable β (jackNode x z) (p, j) * jackVariable β (jackNode x z) (i, q) =
      jackVariable β (jackNode x z) (i, j) *
        (jackVariable β (jackNode x z) (p, j) + jackVariable β (jackNode x z) (i, q)) := by
  have hz : z p = -x q := eq_neg_of_add_eq_zero_left hb
  simp only [jackVariable, jackNode, hz] at he he' hf ⊢
  field_simp
  ring

/-- Mickler's `eq:mez` for the Jack variables. For every rectangle with corners (i,j), (k,l),
(i,l), (k,j) at which the hooks are nonzero,
x^J_{ij} x^J_{kl} (x^J_{il} + x^J_{kj}) = x^J_{il} x^J_{kj} (x^J_{ij} + x^J_{kl}). -/
theorem mickler2026_jack_four_term_relation (β : K) (x z : Fin n → K) {i j k l : Fin n}
    (h1 : jackNode x z (i, j) ≠ 0) (h2 : jackNode x z (k, l) ≠ 0)
    (h3 : jackNode x z (i, l) ≠ 0) (h4 : jackNode x z (k, j) ≠ 0) :
    jackVariable β (jackNode x z) (i, j) * jackVariable β (jackNode x z) (k, l) *
        (jackVariable β (jackNode x z) (i, l) + jackVariable β (jackNode x z) (k, j)) =
      jackVariable β (jackNode x z) (i, l) * jackVariable β (jackNode x z) (k, j) *
        (jackVariable β (jackNode x z) (i, j) + jackVariable β (jackNode x z) (k, l)) := by
  simp only [jackVariable, jackNode] at h1 h2 h3 h4 ⊢
  field_simp
  ring

/-- Mickler's `eq:mezbeta`. Let b = (p,q) with M_b = 1, and let e = (p,j), e′ = (i,q) and
f = (i,j) be the other corners of a rectangle with b as a corner. If 1 − Mₑ, 1 − M_{e′} and
1 − M_f are nonzero, then the lattice variables satisfy the deformed triangle relation
xₑ x_{e′} = x_f (xₑ + x_{e′} + η). This is the relation of Mészáros's subdivision algebra with
parameter η. The proof uses M_f = Mₑ M_{e′}, which holds because M has rank one. -/
theorem mickler2026_lattice_triangle_relation (η : K) (X Z : Fin n → K) {p q i j : Fin n}
    (hb : node X Z (p, q) = 1) (he : 1 - node X Z (p, j) ≠ 0)
    (he' : 1 - node X Z (i, q) ≠ 0) (hf : 1 - node X Z (i, j) ≠ 0) :
    meszaros η (node X Z) (p, j) * meszaros η (node X Z) (i, q) =
      meszaros η (node X Z) (i, j) *
        (meszaros η (node X Z) (p, j) + meszaros η (node X Z) (i, q) + η) := by
  have hm : node X Z (i, j) = node X Z (p, j) * node X Z (i, q) := by
    simp only [node] at hb ⊢
    linear_combination -(Z i * X j) * hb
  simp only [meszaros]
  rw [hm] at hf ⊢
  generalize node X Z (p, j) = a at he hf ⊢
  generalize node X Z (i, q) = c at he' hf ⊢
  field_simp
  ring

/-- Mickler's `eq:mezeta`. For every rectangle with corners (i,j), (k,l), (i,l), (k,j) at which
1 − M is nonzero, the lattice variables satisfy the deformed four-term relation
x_{ij} x_{kl} (x_{il} + x_{kj} + η) = x_{il} x_{kj} (x_{ij} + x_{kl} + η). The proof uses
M_{ij} M_{kl} = M_{il} M_{kj}, which holds because M has rank one. -/
theorem mickler2026_lattice_four_term_relation (η : K) (X Z : Fin n → K) {i j k l : Fin n}
    (h1 : 1 - node X Z (i, j) ≠ 0) (h2 : 1 - node X Z (k, l) ≠ 0)
    (h3 : 1 - node X Z (i, l) ≠ 0) (h4 : 1 - node X Z (k, j) ≠ 0) :
    meszaros η (node X Z) (i, j) * meszaros η (node X Z) (k, l) *
        (meszaros η (node X Z) (i, l) + meszaros η (node X Z) (k, j) + η) =
      meszaros η (node X Z) (i, l) * meszaros η (node X Z) (k, j) *
        (meszaros η (node X Z) (i, j) + meszaros η (node X Z) (k, l) + η) := by
  simp only [meszaros, node] at h1 h2 h3 h4 ⊢
  have h4' : 1 - X j * Z k ≠ 0 := by rwa [mul_comm]
  have h3' : 1 - X l * Z i ≠ 0 := by rwa [mul_comm]
  have h2' : 1 - X l * Z k ≠ 0 := by rwa [mul_comm]
  have h1' : 1 - X j * Z i ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

end MacdonaldFlow.Hook
