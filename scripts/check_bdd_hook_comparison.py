"""Check both examples in notes/hook_family/examples.md over the integers.

Run sage -python -B scripts/check_bdd_hook_comparison.py.
Sage computes the integral Macdonald pairings in the power-sum basis.
Partition arguments give row lengths.
"""
from sage.all import Partition, PolynomialRing, QQ, SymmetricFunctions, ZZ

R = PolynomialRing(QQ, "q,t")
q, t = R.gens()
K = R.fraction_field()
S = PolynomialRing(ZZ, "alpha,gamma")
alpha, gamma = S.gens()
sym = SymmetricFunctions(K)
power = sym.p()
integral = sym.macdonald(q=K(q), t=K(t)).J()


def normalize(f, n):
    """Translate both parameters, checking integrality and exact division."""
    numerator = S(f(1+alpha*gamma, 1+gamma))
    quotient, remainder = numerator.quo_rem(gamma**(2*n))
    assert not remainder
    return quotient


def example(mu, nu, lam):
    """Compute the pairing and recover its first correction from the Jack term."""
    shapes = [Partition(row) for row in (mu, nu, lam)]
    n = sum(lam)
    assert sum(mu)+sum(nu) == n
    A = n+sum(rho.arm_length(i, j) for rho in shapes for i, j in rho.cells())
    B = n+sum(rho.leg_length(i, j) for rho in shapes for i, j in rho.cells())
    left, right, target = (power(integral[rho]) for rho in shapes)
    f = R((left*right).scalar_qt(target, q=K(q), t=K(t)))
    assert f == q**A*t**B*f(1/q, 1/t)
    normalized = normalize(f, n)
    jack = normalized.coefficient({gamma: 0})
    linear = normalized.coefficient({gamma: 1})
    predicted = (A*alpha+B-2*n)*jack + alpha*(1-alpha)*jack.derivative(alpha)
    assert 2*linear == predicted
    print("Rows", (mu, nu, lam), "N, A, B", (n, A, B), "linear coefficient verified")
    return f, normalized


def check():
    """Check the six factors, the coefficient table and the quadratic ambiguity."""
    f, b = example((1,), (2,), (2, 1))
    assert f == (1-q)**2*(1-t)**2*(1-q**2)*(1-q*t**2)
    assert b == (2*alpha**3*(alpha+2) + alpha**3*(alpha**2+6*alpha+2)*gamma
                 + alpha**4*(3+2*alpha)*gamma**2 + alpha**5*gamma**3)
    f, b = example((2, 1), (2, 1), (3, 2, 1))
    d = q**2*t**2*(q-1)**6*(t-1)**6*(q-t)**2
    assert d(q, q) == 0 and d == q**12*t**12*d(1/q, 1/t)
    correction = normalize(f+d, 6)-b
    assert correction == gamma**2*alpha**6*(alpha-1)**2*(1+alpha*gamma)**2*(1+gamma)**2
    assert correction.monomial_coefficient(alpha**7*gamma**2) == -2
    print("Six hooks, all four coefficients and quadratic change verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require assertions")
    check()
