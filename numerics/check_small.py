# Exact-integer checks of every small-n statement in the paper.
#  (1) Theorem (Existence): the three finite computations.
#  (2) Appendix table (n <= 24): p*(n) from the definition and G_n by enumeration of ALL pairs (a,u).
#  (3) For n <= NB: G_n by enumeration of all pairs (a,u) with a u^2 = n!, a <= u.
#  (4) For n <= NS: minimum over all sets S of candidates (Lemma "normal pairs"), compared with
#      the product of the candidates up to p*(n).
import sys
from math import factorial, gcd, prod
from itertools import combinations
from sympy import primerange

NB = int(sys.argv[1]) if len(sys.argv) > 1 else 50
NS = int(sys.argv[2]) if len(sys.argv) > 2 else 400

def e(n, p):
    s = 0; q = p
    while q <= n:
        s += n // q; q *= p
    return s

def expo(n):
    return {p: e(n, p) for p in primerange(2, n + 1)}

def A(ex, b):
    r = 1
    for p, ep in ex.items():
        if ep % 2:
            r *= p if p <= b else p ** ep
    return r

def pstar(n, ex, f):
    if A(ex, 0) ** 3 <= f:
        return 0
    for p in ex:
        if A(ex, p) ** 3 <= f:
            return p
    return None

def G_all_pairs(n, ex, f):
    """min gcd(a,u) and min P+(gcd(a,u)) over all (a,u) with a u^2 = n!, a <= u."""
    ps = list(ex)
    best = [None, None]
    def rec(i, u):
        if i == len(ps):
            a = f // (u * u)
            if a <= u:
                g = gcd(a, u)
                if best[0] is None or g < best[0]:
                    best[0] = g
                P = max([p for p in ps if g % p == 0], default=0)
                if best[1] is None or P < best[1]:
                    best[1] = P
            return
        p = ps[i]
        for k in range(ex[p] // 2 + 1):
            rec(i + 1, u * p ** k)
    rec(0, 1)
    return best

def G_subsets(n, ex, f):
    """min of prod(S) over sets S of candidates with a_S^3 <= n! (exact)."""
    cand = [p for p, ep in ex.items() if ep % 2 and ep >= 3]
    A0 = A(ex, 0)
    best = None
    # enumerate subsets by increasing product using simple DFS with pruning
    def rec(i, a, g):
        nonlocal best
        if best is not None and g >= best:
            return
        if a ** 3 <= f:
            best = g
            return
        if i == len(cand):
            return
        p = cand[i]
        rec(i + 1, a // p ** (ex[p] - 1), g * p)   # share p
        rec(i + 1, a, g)                           # do not share p
    rec(0, A0, 1)
    return best, cand

# (1)
assert 64 ** 171 <= factorial(171) and not 64 ** 170 <= factorial(170)
for n in range(25, 171):
    pr = prod(primerange(2, n + 1))
    assert pr ** 3 <= factorial(n), n
bad = []
for n in range(1, 25):
    ex = expo(n)
    if not A(ex, n) ** 3 <= factorial(n):
        bad.append(n)
assert bad == [2, 3, 4, 5, 7, 8, 13], bad
print("(1) existence computations OK: 64^171<=171!, 64^170>170!, (n#)^3<=n! for 25..170, exceptions", bad)

# (2),(3)
tab = {}
for n in range(1, NB + 1):
    ex = expo(n); f = factorial(n)
    ps = pstar(n, ex, f)
    g, P = G_all_pairs(n, ex, f)
    assert (ps is None) == (g is None), n
    if ps is not None:
        assert P == ps, (n, P, ps)            # definition of p* agrees with formula (psA)
        gs, cand = G_subsets(n, ex, f)
        assert gs == g, (n, gs, g)            # Lemma normal pairs
    tab[n] = (ps, g)
print("(2) n<=24:", [(n, tab[n]) for n in range(1, 25)])
print("(3) all-pairs enumeration done for n <=", NB, ": p* (definition) = formula, G_n = subset minimum")

# (4)
viol = []
for n in range(1, NS + 1):
    ex = expo(n); f = factorial(n)
    ps = pstar(n, ex, f)
    if ps is None:
        continue
    gs, cand = G_subsets(n, ex, f)
    formula = prod(p for p in cand if p <= ps)
    if gs != formula:
        viol.append((n, ps, gs, formula))
print("(4) subset minimum vs product of candidates <= p*, n <=", NS, ": mismatches:", viol)
