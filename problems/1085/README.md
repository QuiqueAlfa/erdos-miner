# Erdős Problem #1085 — Exact Linear Term and $O_p(n^{2/3})$ Reduction Error in Odd Dimensions $d = 2p + 1 \ge 7$

**Status:** Verified partial result (structural asymptotic refinement; does not resolve Erdős #1085 as a whole).

## Summary of Result

Let $f_d(n)$ denote the maximum number of unit-distance pairs among $n$ points in $\mathbb{R}^d$, and let
$$f_{S^2}(m) := \max\bigl\{ u(S) : S \subset \mathbb{S}^2(1/\sqrt{2}) \subset \mathbb{R}^3,\ |S| = m \bigr\}$$
be the maximum number of unit-distance (equivalently, orthogonal) pairs among $m$ points on the 2-sphere of radius $1/\sqrt{2}$.

**Theorem 1 ([`PROOF.md`](PROOF.md)).** For every odd integer $d = 2p + 1 \ge 7$ ($p \ge 3$), there exist constants $N(d) \in \mathbb{N}$ and $C(d) > 0$ such that, for **all** $n \ge N(d)$,
$$f_d(n) = \frac{p-1}{2p}\,n^2 + \frac{p-1}{p}\,n + f_{S^2}\!\left(\left\lfloor \frac{n}{p} \right\rfloor\right) + R_d(n), \qquad |R_d(n)| \le C(d)\,n^{2/3}.$$
Equivalently, in terms of the balanced $p$-partite Turán edge count $t_p(n) = \frac{p-1}{2p} n^2 + O_p(1)$,
$$f_d(n) = t_p(n) + \frac{p-1}{p}\,n + f_{S^2}\!\left(\left\lfloor \frac{n}{p} \right\rfloor\right) + O_p(n^{2/3}).$$

## Scope and Honest Positioning

- **What is new:** Using only classical peer-reviewed inputs — Swanepoel (*Discrete Comput. Geom.* 41, 2009, Thm. 1, Lemma 7(a), Prop. 14) and Clarkson–Edelsbrunner–Guibas–Sharir–Welzl (*Discrete Comput. Geom.* 5, 1990) / Szemerédi–Trotter (1983) for $f_{S^2}(m) = O(m^{4/3})$ — this note extracts the exact linear coefficient $\frac{p-1}{p} n$ (arising from the $p-1$ orthogonal circles of radius $1/\sqrt{2}$ in strong Lenz configurations) and sharpens the two-sided reduction error from $O(n)$ to $O_p(n^{2/3})$ for all $n \ge N(d)$ and all odd $d \ge 7$.
- **Relation to prior unrefereed notes:** An unrefereed GitHub note (`Photon817/odd-dimension-unit-distance`, Dec 2026) records an exact reduction with $O(n)$ error (`u_d(n) = t_p(n) + f(n/p) + O(n)`) and a one-sided lower bound exhibiting an $O(n^{2/3})$ optimization loss from a lower bound on $f_{S^2}$. Theorem 1 gives the explicit linear term $\frac{p-1}{p} n$ and the two-sided $O_p(n^{2/3})$ error in the exact reduction itself, independently of any numerical constants for $f_{S^2}$.
- **What is NOT claimed:** This is a modest, clean structural refinement. It does not touch $d = 2, 3, 4$, does not cover $d = 5$ (where Lenz radii remain free), does not improve Erdős's 1960 3D lower bound, and does not determine the asymptotic constant of $f_{S^2}(m) / m^{4/3}$.

## Reproducible Verification

| Artifact | Purpose | Result |
|---|---|---|
| [`PROOF.md`](PROOF.md) | Complete self-contained proof of Theorem 1 and Lemmas 1–4 | Independently audited (`ACCEPT`, 0 open issues) |
| [`checks/verify_1085.py`](checks/verify_1085.py) | Exact `fractions.Fraction` & discrete DP verifier (17 check groups, 96,855 exact cases, including negative mutation controls) | `17/17` groups pass, `0` failures (`~0.85 s` CPU) |
| [`checks/Verify1085.lean`](checks/Verify1085.lean) | Pure Lean 4.36 formalization (`import Init`, no Mathlib) of 32 theorems covering Cauchy–Schwarz, $H_q(N)$ bounds, completing the square, linear coefficient positivity, and the local quadratic/monotonicity inequalities | `0` errors, `0 sorry`, standard axioms only |

Run locally:
```bash
python checks/verify_1085.py
lean -j1 checks/Verify1085.lean
```

## AI Disclosure

Researched, written, independently verified (Python + pure Lean 4.36), and adversarially reviewed using AI-assisted workflows (`DeepSeek` research/verification/review orchestrated under Erdős Miner). All published statements, scripts, and Lean files were directly executed and verified before publication.
