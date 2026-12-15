# p*(n) for large n via high-precision logarithms, with decision margins.
# D(b) = 3*log A_n(b) - log n!  ; p*(n) = least b with D(b) <= 0.
import sys, numpy as np
def primes_upto(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def run(n):
    P=primes_upto(n).astype(np.int64)
    e=np.zeros(len(P),dtype=np.int64); q=P.copy()
    while True:
        m=q<=n
        if not m.any(): break
        e[m]+=n//q[m]
        q=np.where(m & (q<=n//P), q*P, n+1)
    L=np.log(P.astype(np.longdouble))
    ef=e.astype(np.longdouble)
    logfact=np.sum(ef*L)
    odd=(e%2==1)
    D=3*np.sum(ef[odd]*L[odd])-logfact   # D at b=0
    if D<=0: return 0,None,float(D),P,e   # p*(n)=0; D is the margin
    cand=np.nonzero(odd & (e>=3))[0]
    prev=D
    for i in cand:
        D-=3*(ef[i]-1)*L[i]
        if D<=0: return int(P[i]),float(prev),float(D),P,e
        prev=D
    return None,None,None,P,e
for k in range(3,9):
    n=10**k
    p,before,after,P,e=run(n)
    print(n,p,"ratio %.4f"%(p/n**(1/3)),"D before %.6g after %.6g"%(before,after), flush=True)
