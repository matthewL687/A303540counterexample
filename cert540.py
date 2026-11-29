# Certificate: n = 210107364447 is not a^2 + b^2 + C(2c,c) + C(2d,d) for any nonnegative a,b,c,d.
# For every offset o = C(2c,c)+C(2d,d) <= n, we exhibit a prime p == 3 (mod 4) dividing n - o to an odd power,
# which proves n - o is not a sum of two squares (Fermat / sum of two squares theorem).
from math import comb
from sympy import isprime
n = 210107364447
import flint
cb = [comb(2*c, c) for c in range(40) if comb(2*c, c) <= n]
rows = []
for d in range(len(cb)):
    for c in range(d+1):
        o = cb[c] + cb[d]
        if o > n: continue
        m = n - o
        wit = None
        for p, e in flint.fmpz(m).factor():
            p = int(p)
            if p % 4 == 3 and e % 2 == 1: wit = (p, e); break
        assert wit is not None, (c, d)
        p, e = wit
        assert isprime(p) and m % p**e == 0 and (m // p**e) % p != 0   # exact odd exponent
        rows.append((c, d, o, m, p, e))
print(f"n = {n}, n mod 4 = {n % 4}")
print(f"{len(rows)} pairs (c <= d) checked; every n - C(2c,c) - C(2d,d) has a prime p = 3 mod 4 to an odd power:")
for c, d, o, m, p, e in rows: print(f"  c={c:2d} d={d:2d}  n-offset={m}  divisible exactly by {p}^{e}")

print("CERTIFICATE VERIFIED: n is a counterexample to OEIS A303540.")
