# Range checks for every n in a range (floating point; exact integers whenever a margin is small).
#  (E) existence: A_n(n)^3 <= n! fails only for n in {2,3,4,5,7,8,13}                  (n <= N)
#  (S) structure, for n <= M with a feasible pair.  Let q_1<...<q_k = p*(n) be the candidates
#      up to p*(n) and Delta_n = log A_n(0) - (1/3) log n!.
#      (S1) "ordering":  min(W(q_1),...,W(q_{k-1})) > W(q) for every other candidate q
#            (this is what the proof of Theorem "structure" uses);
#      (S2) the k-1 largest values of W over all candidates have sum < Delta_n
#            (implied by S1; it is all that is needed for G_n = q_1...q_k);
#      (S3) if S2 fails: exhaustive exact search over all sets of candidates.
# Usage: python3 check_range.py N M
import sys, math, heapq
from math import lgamma, log
import gmpy2
from gmpy2 import mpz

N = int(sys.argv[1]); M = int(sys.argv[2])
TOL = 1e-5                   # absolute tolerance on differences of logarithms (rounding is < 1e-6)

spf = list(range(N + 1))
for i in range(2, int(N ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N + 1, i):
            if spf[j] == j: spf[j] = i
primes = [i for i in range(2, N + 1) if spf[i] == i]
LOG = {p: log(p) for p in primes}
ex = {}                      # exponent of p in n!
S_sqfree = 0.0               # log A_n(n)
S_full = 0.0                 # log A_n(0)

def exact_cube_le(n, shared):
    """exact test  a^3 <= n!  for a = A_n(0) / prod_{p in shared} p^(e_p-1)."""
    a = mpz(1)
    for p, ep in ex.items():
        if ep % 2:
            a *= mpz(p) if p in shared else mpz(p) ** ep
    return a ** 3 <= gmpy2.fac(n)

def exact_exist(n):
    a = mpz(1)
    for p, ep in ex.items():
        if ep % 2: a *= p
    return a ** 3 <= gmpy2.fac(n)

def subsets_min(n, cand):
    """exact minimum of prod(S) over sets S of candidates with a_S^3 <= n!."""
    f = gmpy2.fac(n)
    a0 = mpz(1)
    for p, ep in ex.items():
        if ep % 2: a0 *= mpz(p) ** ep
    best = [None]
    def rec(i, a, g):
        if best[0] is not None and g >= best[0]: return
        if a ** 3 <= f:
            best[0] = g; return
        if i == len(cand): return
        p = cand[i]
        rec(i + 1, a // mpz(p) ** (ex[p] - 1), g * p)
        rec(i + 1, a, g)
    rec(0, a0, 1)
    return best[0]

exceptions = []; exactE = 0
checked = 0; zero = 0; exactT = 0
failS1 = []; failS2 = []; failS3 = []
gapS1 = (1e99, None); gapS2 = (1e99, None)
minE = (1e99, None); minT = (1e99, None); zeros = []
for n in range(1, N + 1):
    if n % 100000 == 0:
        print("...", n, flush=True)
    m = n
    while m > 1:
        p = spf[m]; k = 0
        while m % p == 0:
            m //= p; k += 1
        old = ex.get(p, 0); new = old + k
        if old % 2:
            S_sqfree -= LOG[p]; S_full -= old * LOG[p]
        if new % 2:
            S_sqfree += LOG[p]; S_full += new * LOG[p]
        ex[p] = new
    if n % 100 == 0:         # remove accumulated rounding drift
        S_sqfree = math.fsum(LOG[p] for p, ep in ex.items() if ep % 2)
        S_full = math.fsum(ep * LOG[p] for p, ep in ex.items() if ep % 2)
    lf = lgamma(n + 1)
    # ---------- (E)
    d = lf - 3 * S_sqfree
    if n > 1 and abs(d) < minE[0]: minE = (abs(d), n)
    if abs(d) < TOL:
        exactE += 1; ok = exact_exist(n)
    else:
        ok = d > 0
    if not ok:
        exceptions.append(n)
    if n > M or not ok:
        continue
    # ---------- (S)
    checked += 1
    delta = S_full - lf / 3
    if n > 1 and abs(delta) < minT[0]: minT = (abs(delta), n)
    if abs(delta) < TOL:
        exactT += 1; pos = not exact_cube_le(n, set())
    else:
        pos = delta > 0
    if not pos:
        zero += 1; zeros.append(n); continue          # p*(n) = 0, G_n = 1, nothing to check
    s = 0.0; Ws = []; qs = []; i = 0
    while True:
        p = primes[i]; i += 1
        if p > n: raise RuntimeError(("no stop", n))
        ep = ex[p]
        if ep % 2 and ep >= 3:
            w = (ep - 1) * LOG[p]; s += w; Ws.append(w); qs.append(p)
            if abs(s - delta) < minT[0]: minT = (abs(s - delta), n)
            if abs(s - delta) < TOL:
                exactT += 1; reached = exact_cube_le(n, set(qs))
            else:
                reached = s >= delta
            if reached: break
    k = len(qs)
    if k == 1:
        continue                     # a single shared prime, the smallest candidate: nothing to check
    head = Ws[:-1]; wmin = min(head)
    # all other candidates q (q = q_k and later ones); stop when n g(q) < wmin since W(q) <= n g(q)
    others = [Ws[-1]]
    j = i
    while j < len(primes):
        q = primes[j]; j += 1
        if q > n or n * LOG[q] / (q - 1) < wmin - 1e-9: break
        eq = ex[q]
        if eq % 2 and eq >= 3:
            others.append((eq - 1) * LOG[q])
    g1 = wmin - max(others)
    if g1 < gapS1[0]: gapS1 = (g1, n)
    if g1 > TOL:
        continue                     # S1 holds, hence S2
    failS1.append(n)
    top = heapq.nlargest(k - 1, head + others)
    g2 = delta - math.fsum(top)
    if g2 < gapS2[0]: gapS2 = (g2, n)
    if g2 > TOL:
        continue                     # S2 holds
    failS2.append(n)
    cand = [p for p in primes if p <= n and ex[p] % 2 and ex[p] >= 3]
    gmin = subsets_min(n, cand)
    formula = 1
    for q in qs: formula *= q
    if gmin != formula:
        failS3.append((n, gmin, formula))

print("(E) n <=", N, ": exceptions", exceptions, "; decided with exact integers:", exactE)
print("(S) n <=", M, ": n with a feasible pair", checked, "; with p*(n)=0:", zero,
      "; threshold comparisons decided with exact integers:", exactT)
print("    S1 (ordering) fails for", len(failS1), "values of n:", failS1[:60], " smallest margin", gapS1)
print("    S2 (sum of k-1 largest W < Delta) fails for", len(failS2), "values:", failS2[:60], " smallest margin among S1-failures", gapS2)
print("    S3 exhaustive search disagrees with the formula for:", failS3)
print("    smallest |log n! - 3 log A_n(n)|:", minE, "; smallest threshold margin |partial sum - Delta|:", minT)
print("    n with p*(n)=0: count", len(zeros), "; all of them:", zeros)
for n0 in zeros[-3:]:
    # exact confirmation for the largest ones
    from sympy import primerange
    a = mpz(1)
    for p in primerange(2, n0 + 1):
        e = 0; q = p
        while q <= n0: e += n0 // q; q *= p
        if e % 2: a *= mpz(p) ** e
    print("    exact: A_n(0)^3 <= n! at n =", n0, ":", a ** 3 <= gmpy2.fac(n0))
