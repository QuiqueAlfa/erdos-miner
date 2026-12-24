# Reproduction Guide — Erdős Problem #329 ($7/10$ Parabolic Ceiling)

All proofs in [`PROOF.md`](PROOF.md) are completely analytical and self-contained. The three standard-library Python scripts below independently verify every finite collision identity, carry-range check, weighted profile inequality, exact rational threshold for Theorem 2 ($7/10$), and adversarial mutation control in exact integer/`fractions.Fraction` arithmetic (no floating-point decisions).

## Requirements

- Python 3.10 or newer (tested on Python 3.13.1), **standard library only**.

## Running All Three Checkers

From `problems/0329/`:

```bash
python -I -B checks/verify_exact.py
python -I -B checks/verify_profiles_algebra.py
python -I -B checks/verify_070.py
```

### What Each Script Certifies

1. `checks/verify_exact.py` (~2.8 s): reconstructs **18,226 ordered integer collisions** across 855 configurations by three independent methods (direct sum check, integer carry equations, and modular hyperbola/quadratic root solver), confirms all carry indices lie in $\{-1,\dots,3\}$, checks $e_f=0$ exceptions, and rejects **12 adversarial mutations** (`status: PASS`).
2. `checks/verify_profiles_algebra.py` (~1.1 s): verifies **1,316 exact rational algebraic checks** and **750 profile cases** for $b_i(u)$, $d_i(u)$, $L_i + H_i \le \delta^2$, and the final base inequality (`status: PASS`).
3. `checks/verify_070.py` (~1.5 s): independently checks all exact rational inequalities of Theorem 2 ($J(\beta)=(3-\beta)^2/4$, monotonicity, thresholds $r > 43/50$, $\lambda > 49/50$, $\beta < 50/49$, drop cap $46/1000$ vs. lower bound $829{,}921/16{,}000{,}000$), brute-forces 192 configurations / 1,792 $x_0$-cases / 542 non-degenerate internal collisions confirming max 4 incidences per dropped mark, and rejects **10 adversarial mutations** (`PARTE A: OK`).
