Programs for the numerical statements of the paper
"Balanced square decompositions of n! and a stopping prime of order n^(1/3)".

Requirements: Python 3 with numpy, sympy, gmpy2.

small.py         p*(n) and G_n for small n with exact integers (Appendix A).
check_small.py   exact integers: the three finite computations of the existence theorem;
                 Appendix A; all pairs (a,u) for n <= 50; all sets of candidates for n <= 400.
                 Run: python3 check_small.py 50 400          -> results_check_small.txt
check_exact.py   exact integers: A_n(p*)^3 <= n! < A_n(p*-1)^3 at n = 10^3,...,10^6.
                                                             -> results_check_exact.txt
large.py         p*(10^k), k = 3..8, 80-bit logarithms (numpy longdouble on x86-64 Linux),
                 with decision margins (Table 1).
                                                             -> results_large.txt
bands.py         p*(n)/n^(1/3) for random n in [10^k, 10^(k+1)] (Table 2); fixed seed;
                 the decision margin of every sample is recorded.
                                         -> results_bands.txt, bands.json, bands_margins.json
heuristic.py     heuristic standard deviation, formula (11) of the paper.
                                                             -> results_heuristic.txt
check_range.py   all n <= 10^6: existence, the n with p*(n) = 0, and the ordering property
                 used in the proof of the structure theorem.
                 Run: python3 check_range.py 1000000 1000000 -> results_check_range.txt
