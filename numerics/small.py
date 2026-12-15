# Exact integer computation of p*(n) and G_n for small n.
from math import factorial, gcd, isqrt
from sympy import primerange, divisors
def e(n,p):
    s=0;q=p
    while q<=n: s+=n//q; q*=p
    return s
def A(n,b):
    r=1
    for p in primerange(2,n+1):
        ep=e(n,p)
        if ep%2: r*= p if p<=b else p**ep
    return r
def pstar(n):
    f=factorial(n)
    if A(n,0)**3<=f: return 0
    for p in primerange(2,n+1):
        if A(n,p)**3<=f: return p
    return None
def G_brute(n):
    f=factorial(n); best=None
    # a u^2 = f, a<=u : enumerate u^2 | f
    exps={p:e(n,p) for p in primerange(2,n+1)}
    ps=list(exps)
    def rec(i,u):
        nonlocal best
        if i==len(ps):
            a=f//(u*u)
            if a<=u:
                g=gcd(a,u)
                if best is None or g<best: best=g
            return
        p=ps[i]
        for k in range(exps[p]//2+1): rec(i+1,u*p**k)
    rec(0,1); return best
if __name__=="__main__":
    for n in range(1,31):
        ps=pstar(n)
        print(n, ps, G_brute(n) if n<=24 else '')
