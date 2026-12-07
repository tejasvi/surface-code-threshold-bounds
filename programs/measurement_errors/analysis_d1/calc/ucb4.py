from scipy.stats import beta
a = 1e-9 / 25
for k in (4, 14):
    print("k=%d UCB=%.8e" % (k, beta.ppf(1 - a, k + 1, 3000000 - k)))
