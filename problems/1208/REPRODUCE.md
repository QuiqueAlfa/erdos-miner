# Reproducing Verification — Erdős Problem #1208

All verification checks are completely self-contained and require only Python 3 (standard library only, no third-party packages) and Lean 4 (tested with Lean 4.36.0, no Mathlib).

## 1. Pure Lean 4 Formalization (`lean/Proof1208.lean`)

```bash
lean lean/Proof1208.lean
```

### What it proves (`0 sorry`, standard axioms only)
- `stereographic_unit_sphere`: exact identity for $\pi_N^{-1}(u) \in \mathbb{S}^3$.
- `stereographic_sphere_image`: exact equivalence between $\langle \pi_N^{-1}(u), p \rangle = \alpha$ and the Euclidean 2-sphere equation in $\mathbb{R}^3$, plus positivity of radius squared and denominator squared.
- `antipode_free_spheres_distinct`: pairwise distinctness of $S_{\mathbb{S}^3}(p, r)$ when $P_1$ is antipode-free.
- `g2_expectation_bound`: exact integer form of the Lemma 3.3 expectation bound $4mt^3 + 2mt^4 \le t n$ for $n \ge 6 m t^3$.
- `dyadic_tail_bound`: exact dyadic geometric series bound $3\sum_{j=0}^K 4^{K-j} < 4^{K+1}$.
- `exponent_beats_cfghuz`: exact cross-multiplied proof of $\frac{2}{6d-7} > \frac{1}{3d-3}$ for all $d \ge 3$ and the $d=3$ margin inequalities.
- `freiman_base_B_unique`: uniqueness of balanced base-$B$ integer representations used in Lemma 3.1.

Expected output: all 7 `#print axioms` entries report only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with exit code `0`.

## 2. Python Independent Verifier (`checks/verify_1208.py`)

```bash
python checks/verify_1208.py
```

### What it verifies (exact `fractions.Fraction`, zero floats)
- **Check A:** exact exponent comparisons for $d = 3, \dots, 100$, exact probabilistic-deletion cancellations, dyadic tail bound ($K \le 30$), and threshold $T_* \ge 2 C_0 n_1 \ell$.
- **Check B:** exact stereographic projection on rational points of $\mathbb{S}^3 \cap \mathbb{Q}^4$ (252 sphere-membership equivalences, 42 pairwise distinct image spheres, exact incidence identity $I = \sum 2 m_r$), plus 3 negative controls (antipodal collision, pole on sphere degenerating to a plane, off-axis point failing equidistance to $C$).
- **Check C:** exact Freiman 2-isomorphism on 4,096 quadruples ($B = 9$) + negative control ($B = 2$ producing a false distance collision).
- **Check D:** 5 explicit $m$-good 1-factorization colorings of $K_n$ verifying $|\mathcal{C}_3|$, $|\mathcal{C}_4|$, and Lemma 3.3 expectation + negative control (monochromatic $K_6$).

Expected output: JSON with `"status": "ok"` and exit code `0`.
