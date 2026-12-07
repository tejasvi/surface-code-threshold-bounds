"""D1 idealization check (no results read): effective flip rate of rng.random() < 0.02 on numpy's 2^-53 grid, the
coupling bound m * |p_eff - p| for a patch of 175^3 checks, and the Clopper-Pearson slack eps* - UCB(k) at k = 14."""
from fractions import Fraction
import math
from scipy.stats import beta
p = 0.02
P = Fraction(p)                      # exact binary64 value of 0.02
G = 2 ** 53
kcount = math.ceil(P * G)            # number of grid points k / 2^53 < p (p * 2^53 is not an integer)
assert Fraction(kcount - 1, G) < P <= Fraction(kcount, G)
peff = Fraction(kcount, G)
dp = float(peff - Fraction(1, 50))
S = 175
m = 3 * S ** 3                       # upper bound on the number of edges of the patch (t, X, Y edges)
print("p_eff - 0.02 = %.3e ; m = %d ; m*dp = %.3e" % (dp, m, m * dp))
a = 1e-9 / 25
for k in (13, 14, 15):
    u = beta.ppf(1 - a, k + 1, 3000000 - k)
    print("k=%d UCB=%.6e  eps*-UCB=%.3e" % (k, u, 1.85e-5 - u))
