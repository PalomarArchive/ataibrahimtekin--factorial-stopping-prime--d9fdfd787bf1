# Exact-integer confirmation of p*(n) at n = 10^3, ..., 10^6 (Table "pstar"):
#   A_n(p*)^3 <= n!  and  A_n(p*-1)^3 > n!.
import sys, gmpy2
from gmpy2 import mpz
from sympy import primerange

def e(n, p):
    s = 0; q = p
    while q <= n:
        s += n // q; q *= p
    return s

def prodtree(xs):
    xs = list(xs)
    if not xs: return mpz(1)
    while len(xs) > 1:
        xs = [xs[i] * xs[i + 1] if i + 1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]
    return xs[0]

def A(n, ex, b):
    return prodtree(mpz(p) if p <= b else mpz(p) ** ep for p, ep in ex if ep % 2)

claimed = {10**3: 17, 10**4: 59, 10**5: 73, 10**6: 211}
for n, ps in claimed.items():
    ex = [(p, e(n, p)) for p in primerange(2, n + 1)]
    f = gmpy2.fac(n)
    assert prodtree(mpz(p) ** ep for p, ep in ex) == f
    d = dict(ex)
    assert d[ps] % 2 == 1 and d[ps] >= 3
    ok1 = A(n, ex, ps) ** 3 <= f
    ok2 = A(n, ex, ps - 1) ** 3 > f
    print(n, ps, "A(p*)^3<=n!:", ok1, " A(p*-1)^3>n!:", ok2, flush=True)
    assert ok1 and ok2
