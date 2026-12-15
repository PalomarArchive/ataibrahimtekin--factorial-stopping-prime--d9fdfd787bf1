# Heuristic size of the fluctuations of p*(n)/n^(1/3)  (Section "Numerical data").
# Model: the parities of e_p for p > b = C n^(1/3) are independent fair coins.  Then
#   sd( p*(n)/n^(1/3) )  ~  C * sqrt( sum_{p > b} (log p / p)^2 ).
# The same random n as in bands.py (seed 1) are used.
import numpy as np, random, json, math
C = math.exp(0.5772156649015329 + 2/3) / 2
def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
P = primes_upto(2 * 10**7).astype(np.float64)
w = (np.log(P) / P) ** 2
tail = np.cumsum(w[::-1])[::-1]            # tail[i] = sum_{j >= i} w_j  (primes up to 2e7)
rest = (math.log(2e7) + 1) / 2e7           # remaining primes, by the prime number theorem
def pred(n):
    b = C * n ** (1 / 3)
    i = np.searchsorted(P, b, side='right')
    return C * math.sqrt(tail[i] + rest)
obs = json.load(open('bands.json'))
random.seed(1)
for k, cnt in [(3, 400), (4, 400), (5, 300), (6, 200), (7, 60)]:
    ns = [random.randint(10**k, 10**(k + 1)) for _ in range(cnt)]
    r = np.array(obs[str(k)])
    rms = math.sqrt(np.mean([pred(n) ** 2 for n in ns]))
    print(k, "observed sd %.3f   heuristic %.3f   ratio %.2f" % (r.std(), rms, r.std() / rms))
for k in range(3, 9):
    n = 10**k
    print("n=1e%d  heuristic sd %.3f" % (k, pred(n)))
