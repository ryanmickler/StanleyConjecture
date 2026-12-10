# Exact check over QQ of DetColon n (StanleyConj/UnionYnClassDEP.lean):
#   (F_{k+2} : det B) = F_k,   F_k = sum_e p^(k-2e) det^e  (truncated subtraction),
# p = ideal of the (n-1)-minors of the generic n x n matrix B.
# Only the inclusion (F_{k+2} : det) <= F_k is the hypothesis; the other holds always.
import sys
def check(n, kmax):
    R = PolynomialRing(QQ, n*n, 'b')
    B = matrix(R, n, n, R.gens())
    d = B.det()
    p = R.ideal(B.minors(n-1))
    def F(k):
        I = R.ideal(0)
        e = 0
        while True:
            c = max(k - 2*e, 0)
            I = I + (p**c) * R.ideal(d**e)
            if 2*e >= k: break
            e += 1
        return I
    for k in range(0, kmax+1):
        Q = F(k+2).quotient(R.ideal(d))
        ok = (Q == F(k))
        print("n=%d k=%d: (F_{k+2}:det) == F_k : %s" % (n, k, ok)); sys.stdout.flush()
check(2, 4)
check(3, 3)
