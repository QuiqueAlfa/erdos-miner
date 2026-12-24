# Reproducing Verification — Erdős Problem #39

## Requirements

- Python 3.10+ (standard library only; no external packages, no network access, no floating-point decisions).

## Command

Run from the root of the repository:

```bash
python -I -B problems/0039/checks/verify_parabola_barrier.py
```

## What Is Verified

1. **Exact Fourier–Motzkin rational elimination (Theorem 1):**
   - Verifies all algebraic identities for $L = w - v + 4r$, $M = w - v + 2r$, $v + L + M - 2b$, $w + 4r - 2$, and the scale-alignment margin $2I - k_t$.
   - Proves that the normalized base inequalities ($v \ge 1$, $d \ge 2$, $b \ge 1$, $b \le v$, $v \le d$, $7v + 2d < 12$) imply all four inequalities used in Steps 1–3, with explicit positive witness $(v, d, b) = (1, 2, 1)$.
2. **Exact Cost A verification (5-variable Fourier–Motzkin):**
   - Verifies $7v + 2d \le 9C - 7a + 7e$ under $C = v + u$, $u \ge a - e$, $d \le C$, and the strict margin $9C + 7e < 19a \Rightarrow 7v + 2d < 12a$.
   - Rejects mutating the coefficient of $e$ from $7$ to $6$.
3. **Exact Cost B verification ($p < 256$ and $p \ge 256$):**
   - Checks $(2p - 1)^{18} > p^{19}$ for all 53 odd primes $3 \le p \le 251$.
   - Verifies exact polynomial identity $(2p - 1)^4 - 8p^4 = 8p^4 - 32p^3 + 24p^2 - 8p + 1$ and its positivity for all $p \ge 256$ via shifted binomial expansion in $p - 256$ (coefficients `[33824438273, 530591736, 3121176, 8160, 8]`, all strictly positive).
   - Verifies exact rational identity $(19 - 12\ell)(9 + 27\ell/4) - 19(9 - 2\ell) = \ell(233/4 - 81\ell) > 0$ on $(0, 1/8]$.
4. **Exhaustive finite-field checks + deterministic sample:**
   - Exhaustively tests **all 2,723 nonempty subsets** of $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9, \mathbb{F}_{11}$ (**22,760 pairs** $(X, h)$) for both the Frobenius fiber bound $|X| \le 2^v p^{d-v}$ and the shift-rank inequality $\dim((hV + W)/W) \le v - \lceil \log_p m_h \rceil$.
   - Tests a labeled deterministic sample of 256 subsets of $\mathbb{F}_{25}$ (seed 39; 4,930 pairs).
5. **Adversarial mutation controls:**
   - Runs 6 positive controls and 8 negative mutation controls (each mutated inequality is rejected with an explicit rational or finite-field counterexample).

Expected exit code: `0` (takes < 1 second on 1 CPU core).
