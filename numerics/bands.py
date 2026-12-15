# p*(n)/n^(1/3) for random n in [10^k, 10^(k+1)] (Table 2 of the paper); fixed seed.
# For every sample the decision margins |3 log A_n(b) - log n!| at the stopping prime and at the
# preceding candidate are recorded; the smallest one per band is printed.
import numpy as np, random, json
exec(open('large.py').read().split("for k in range")[0])
random.seed(1)
out={}; margins={}
for k,cnt in [(3,400),(4,400),(5,300),(6,200),(7,60)]:
    r=[]; mg=[]
    for _ in range(cnt):
        n=random.randint(10**k,10**(k+1))
        p,before,after=run(n)[:3]
        r.append(p/n**(1/3))
        mg.append((abs(after) if before is None else min(abs(before),abs(after)),n))
    r=np.array(r); out[k]=r.tolist(); margins[k]=mg
    m=min(mg)
    print(k,cnt,"mean %.4f median %.4f min %.3f max %.3f sd %.3f"%(r.mean(),np.median(r),r.min(),r.max(),r.std()),
          " smallest margin %.4g at n=%d"%m,flush=True)
json.dump(out,open('bands.json','w'))
json.dump(margins,open('bands_margins.json','w'))
