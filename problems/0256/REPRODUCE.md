# Reproducing Verification — Erdős Problem #256

All verification checks are completely self-contained and require only Python 3 (standard library only, no third-party packages) and Lean 4 (tested with Lean 4.36.0, no Mathlib).

## 1. Python Independent Verifier (`checks/verify_viac.py`)

```bash
python checks/verify_viac.py
```

(Pass `--json out.json` optionally to write the full structured JSON report.)

### What it verifies (`224/224` checks)
1. **Lemma 1 (exact `fractions.Fraction`):** $w_a + w_{N-a} = 1$, $\sum_{a=1}^{2n} w_a = n$, exact cardinality $|S| = n$, range $S \subset \{1,\dots,2n\}$, and degree bounds $\frac{n(n+1)}{2} \le D_S \le \frac{n(3n+1)}{2}$ for $n = 1,\dots,50$.
2. **Lemma 2 (quadrature + recurrence + telescoping tail):** Fourier cosine coefficients $c_k(\lambda)$ of $|1 - e^{i\phi}|^\lambda$ for $\lambda \in \{0.1, 0.25, 0.5, 0.8, 1.0, 1.5\}$, exact formula $c_0(\lambda) = \Gamma(1+\lambda)/\Gamma(1+\lambda/2)^2$, recurrence $(k+1+\lambda/2)c_{k+1} = (k-\lambda/2)c_k$, negativity $c_k(\lambda) < 0$ ($k \ge 1$), and $2\sum_{k=1}^\infty |c_k(\lambda)| = c_0(\lambda)$.
3. **Lemma 3 (alternating series & explicit constants):** strict monotonicity $u_{m+1} < u_m$, explicit bounds on $u_2, u_3, u_4, (e-2)u_2^2$, and $c_0(\lambda) \le 1 + \frac{\pi^2}{24}\lambda^2$ across $\lambda \in (0, 0.81]$.
4. **Lemma 4 (exact $2^n$ enumeration):** exact rational-weighted expectation $\mathbb{E}[|P_S(e^{i\theta})|^\lambda]$ over all $2^n$ paired subsets for $n \in \{2, 3, 4, 5, 6, 8, 10\}$ compared against $\exp(\frac{\pi^2}{24}(n+1/2)\lambda^2 + 1/2)$.
5. **Theorem Case 1 / Case 2 & asymptotics:** exact cutoff $h(40) < 0 < h(41)$, $C(n) > n \log 2$ for $2 \le n \le 40$, convergence $C(n)/\sqrt{n\log n} \to \pi/\sqrt{3}$, and empirical dense-circle sampling for $n \in \{50, 100, 200\}$.
6. **Negative controls:** confirms that uniform weights violate the Fejér lower bound $\ge -1/2$, and that $\lambda = 2.5 \notin (0, 2)$ breaks sign-definiteness ($c_2(2.5) > 0$).

Expected output: JSON line with `"ok": true, "checks_total": 224, "checks_failed": 0` and exit code `0`.

## 2. Pure Lean 4 Formalization (`lean/FejerPairing256.lean`)

```bash
lean lean/FejerPairing256.lean
```

### What it proves (`0 sorry`, standard axioms only)
- `fejer_pair_distinct` (`choice_bounds`, `choice_inj`): every paired subset lies in $\{1, \dots, 2n\}$ and has $n$ distinct elements.
- `fejer_pair_sum_bounds`: exact degree bounds $n(n+1) \le 2 D_S \le n(3n+1)$ for all $n \ge 1$ and all bitstrings `bits : Fin n → Bool`.
- `fejer_weight_identities`: integer Fejér weight pairing and total sum $\sum_{a=1}^{2n}(2n+1-a) = n(2n+1)$.
- `pow_two_ge_add_two`, `pow_two_mul_sub_ineq`, `sum_two_pow_bound_small`: algebraic monotonicity $m(2^m - 1) \le (m+1)(2^m - 2)$ for all $m \ge 2$ used in Lemma 3.

Expected output: `#print axioms` reports only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — or no axioms for purely constructive lemmas) and exits with code `0`.
