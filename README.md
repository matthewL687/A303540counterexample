# A counterexample to Zhi-Wei Sun's conjecture in OEIS A303540

[OEIS A303540](https://oeis.org/A303540) counts the ways to write n as

    n = a^2 + b^2 + C(2c,c) + C(2d,d)     (a, b, c, d nonnegative integers)

and Zhi-Wei Sun conjectured that a(n) > 0 for every n > 1.

**This is false:**

    a(210107364447) = 0.

Lin verified a(n) > 0 for 1 < n ≤ 10^11. A computer search found no other n with a(n) = 0 up to 2.2·10^11, so 210107364447 is the smallest counterexample.

## Why it works

Since C(42,21) = 538257874440 > n, only c, d ≤ 20 can occur. That leaves 230 pairs c ≤ d with C(2c,c) + C(2d,d) ≤ n.

For each such pair, m = n − C(2c,c) − C(2d,d) is divisible by some prime p ≡ 3 (mod 4) to an **odd** power. By the sum of two squares theorem, m is then not of the form a² + b². So no choice of a, b, c, d works.

## Files

| File | What it is |
|---|---|
| `certificate_A303540.txt` | For each of the 230 pairs (c, d): the value m and a prime p ≡ 3 (mod 4) dividing m exactly to an odd power e. |
| `cert540.py` | Generates and checks the certificate. |
| `A303540.lean` | A formal proof in Lean 4 with Mathlib. The final theorem is `A303540.conjecture_false`. |

## Checking it yourself

**Python** (needs `sympy` and `python-flint`):

```bash
pip install -r requirements.txt
python cert540.py
```

The last line should be `CERTIFICATE VERIFIED: n is a counterexample to OEIS A303540.`

**Lean 4**: put `A303540.lean` in any Lean project that depends on Mathlib, then run:

```bash
lake env lean A303540.lean
```

It should finish without errors. The main statement is

```lean
theorem conjecture_false :
    ¬ ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + (2 * c).choose c + (2 * d).choose d
```

### A note on `native_decide`

The proof contains no `sorry` or extra axioms. The kernel checks every step **except** the primality of witness primes p ≥ 10^6. Those primes are certified with `native_decide`, which computes `Nat.minFac p = p` in compiled code. That means the proof trusts the Lean compiler for those steps, as well as the kernel. Everything else, including the sum-of-two-squares argument and all the arithmetic, is checked by the kernel.

## Author

Matthew Li, November 2026.
