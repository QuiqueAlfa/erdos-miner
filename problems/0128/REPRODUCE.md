# Reproduction Guide — Erdős Problem #128

The proofs of Theorems 1 and 2, the sharp $9/5$ five-mass inequality, and the Mycielski separation example in [`PROOF.md`](PROOF.md) are completely analytical and do not depend on computer output. The two standalone Python scripts below provide exact rational/integer checks of the algebraic identities, worst-case ratios, and weighted-graph falsification controls.

## Requirements

- Python 3.10 or newer (tested on Python 3.13.1), **standard library only**.

## 1. Exact Ten-Halves Identity & Linear Minimum Check (~0.1 s)

From `problems/0128/`:

```bash
python -I -B checks/verify_128.py
```

Verifies in exact `fractions.Fraction` arithmetic:
- All 381 integer 5-tuples summing to 100 in $[18, 22]^5$ satisfy both the ten-halves averaging identity $\frac{1}{10}\sum s_i t_i = \frac{1}{50} - \frac{1}{10}\sum (s_i - 2/5)^2$ and the linear minimum bound $\min \text{cost} \le \frac{1}{50} - 0.0092(\max w - \min w)$.
- Negative mutation control: moving partial fill mass from $i+2$ to $i-2$ changes the cost on an asymmetric tuple.
- Exact rational checks of every numerical inequality in Theorem 1, Step 3–4, and Theorem 2.

## 2. Exhaustive Five-Mass & Weighted-Graph Falsification Suite (~30 s)

From `problems/0128/`:

```bash
python -I -B checks/stress_128.py
```

Verifies in exact integer/`Fraction` arithmetic:
- **Part 1:** Arbitrary-relabeling counterexample on a 1,000-vertex $C_5$ blow-up ($B = M = 1/5000$, demonstrating why reassignment is necessary).
- **Part 2:** Exhaustive check of all $19^5 = 2{,}476{,}099$ integer 5-tuples in $[0,18]^5$ for $b^2 \le 2P$ (0 counterexamples; max ratio $b^2/(2P) = 9/10$ attained at $(1,1,1,1,1)$, matching the sharp $9/5$ lemma).
- **Part 3:** Exhaustive check of $1{,}873{,}890$ triangle-free weighted graphs with 1–3 extra vertices ($0 < M \le 10^{-4}$): 0 violations of $11 B' \le M'$ (max observed ratio $3/161$), plus cycle and triangle sanity controls.
