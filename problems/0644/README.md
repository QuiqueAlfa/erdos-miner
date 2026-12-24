# Erdős Problem #644 — Explicit Upper Bounds on $f(k,r)$ for $r \in \{11, 12, 13, 14\}$

**Author / Direction:** QuiqueAlfa  
**Date:** 24 December 2026  
**Scope:** Verified partial result on [Erdős Problem #644](https://www.erdosproblems.com/644) (both original questions remain open).

## Main Result

Let $k \ge 1$ and let $\mathcal{H}$ be a finite nonempty family of $k$-element sets (*edges*). We say $\mathcal{H}$ has **property $(r,2)$** under the **at-most-$r$ convention** if every subfamily of **at most** $r$ edges admits two points $x, y$ (not necessarily distinct) meeting every edge in that subfamily. Let $\tau(\mathcal{H})$ be the minimum transversal size of $\mathcal{H}$, and let $f(k,r)$ be the maximum of $\tau(\mathcal{H})$ over all such families.

**Theorem 1.** For every integer $k \ge 1$:

| $r$ | Proven upper bound on $f(k,r)$ | Leading constant $c$ | Best prior accessible constant | Strict improvement for all $k \ge$ | Certificate |
|---:|---|---:|---:|---:|---|
| 11 | $f(k,11) \le \lceil 127k/200 \rceil + 6$ | `0.635` | `101/150 ≈ 0.6733` (monotonicity from $r=10$, Dec 24, 2026) | 148 | [`r11_127_200.txt`](certificates/r11_127_200.txt) |
| 12 | $f(k,12) \le \lceil 121k/200 \rceil + 9$ | `0.605` | `101/150 ≈ 0.6733` (monotonicity from $r=10$, Dec 24, 2026) | 130 | [`r12_121_200.txt`](certificates/r12_121_200.txt) |
| 13 | $f(k,13) \le \lceil 29k/50 \rceil + 11$ | `0.580` | `2/3 ≈ 0.6667` (general bound $p=q=3$) | 139 | [`r13_29_50.txt`](certificates/r13_29_50.txt) |
| 14 | $f(k,14) \le \lceil 111k/200 \rceil + 13$ | `0.555` | `2/3 ≈ 0.6667` (general bound $p=q=3$) | 124 | [`r14_111_200.txt`](certificates/r14_111_200.txt) |

By monotonicity ($f(k,r)$ is nonincreasing in $r$), the $r=14$ bound also improves upon the general elementary bound $\lceil k/3 \rceil + \lceil k/4 \rceil$ (leading constant $7/12 \approx 0.5833$, valid for $r \ge 16$) across $r \in \{15, 16, 17, 18\}$ for sufficiently large $k$.

**Convention note (exactly $r$ distinct edges):** If property $(r,2)$ is instead imposed only on subfamilies of **exactly** $r$ distinct edges, Theorem 1 holds verbatim whenever $|\mathcal{H}| \ge r$ (since every smaller subfamily extends to one of size $r$). When $|\mathcal{H}| < r$, that variant is vacuous and only gives $\tau(\mathcal{H}) \le r-1$ (sharp for $r-1$ pairwise disjoint edges), so the bound under that convention is $\max(\lceil c k \rceil + K,\; r-1)$.

**What is NOT solved here:** The two original questions of Erdős Problem #644 — whether $f(k,7) = (3/4 + o(1))k$ and whether $\lim_{k\to\infty} f(k,r)/k$ exists for every fixed $r \ge 3$ — remain **open**. Our static certificate scheme does not improve the December 2026 bounds for $r \in \{7, 8, 9, 10\}$.

## Proof Overview

See [`PROOF.md`](PROOF.md) for the complete self-contained proof.

1. Assuming a counterexample $\mathcal{H}$ with $\tau(\mathcal{H}) > t = \lceil ck \rceil + K$, every set of at most $t$ vertices is missed by some edge.
2. Three edges $A, B, C$ with $A \cap B \cap C = \varnothing$ are extracted so that their normalized pairwise intersection parameters $(\gamma, \alpha, \beta)$ lie in a 3-dimensional convex polytope $Q_c$ with 7 vertices, decomposed into 4 root tetrahedra (Lemma 3).
3. Each certificate specifies a finite list of cross-intersecting *plans* over $m = r - 3$ test labels and 4 binary midpoint-subdivision trees covering $Q_c$, together with exact rational vertex weights (denominator $10^7$) on every leaf tetrahedron.
4. By linearity of the cell sizes and load inequalities, feasibility at the 4 vertices of each leaf implies feasibility on the entire leaf, hence on all of $Q_c$. Rounding the resulting allocation produces $m = r-3$ sets $X_1, \dots, X_m$ of size at most $t$; choosing one edge $E_i$ disjoint from each $X_i$ yields at most $r$ edges $\{A, B, C, E_1, \dots, E_m\}$ with no 2-point transversal, contradicting property $(r,2)$ (Theorem 2).

## Quick Reproduction

Requires only **Python 3.10+** (standard library only, no third-party packages). From `problems/0644/`:

```bash
python -I -B checks/verify.py certificates/r11_127_200.txt certificates/r12_121_200.txt certificates/r13_29_50.txt certificates/r14_111_200.txt
for f in certificates/r*.txt; do python -I -B checks/independent_verify.py "$f" || exit 1; done
```

See [`REPRODUCE.md`](REPRODUCE.md) for full details, SHA-256 hashes, and expected outputs.

## Verification & AI Transparency

- **AI tools used:** Claude Opus 5.6 High designed the static polytope-covering proof and generated the four certificates; DeepSeek V4.1 Flash Max implemented the blind independent verifier (`checks/independent_verify.py`) solely from the mathematical specification; GPT-6.3 Astra High performed a read-only adversarial audit of the proof and certificates (including its own in-memory exact checker); Gemini Neon High directed final auditing and clean packaging.
- **Independent checks passed:**
  - `checks/verify.py` (exact `fractions.Fraction`): accepts all 4 certificates and rejects 6/6 adversarial mutations per certificate (24/24 total).
  - `checks/independent_verify.py` (blind exact integer/Fraction checker without `assert`): confirms all 4 certificates, exact polytope volume identity by integration, disjointness of the 4 root tetrahedra, exact barycentric feasibility on 3,200 deterministic rational points per certificate (seed `6442026`), and rejected 32/32 adversarial mutations plus accepted a hand-built positive control.
  - Adversarial audit (GPT-6.3 Astra High): verdict `CORRECT`, zero fatal mathematical objections; independently checked all 107 leaves, 428 vertices, 7,724 weights, and 4,300 conflict pairs. Three minor non-fatal remarks (explicit clarification of the $|\mathcal{H}| < r$ convention, stricter parser validation in `verify.py`, and a guard against `python -O`) were applied afterwards.
- **Limitations:** No Lean formalization and no independent human peer review have been performed yet.

## Literature & Novelty Note

Compared against accessible literature and repositories as of 24 December 2026:
- P. Erdős, D. G. Fon-Der-Flaass, A. V. Kostochka, Zs. Tuza (1992), *Small transversals in uniform hypergraphs*, Siberian Adv. Math. 2(1), 82–88 (exact values for $r = 3, 4, 5, 6$).
- D. G. Fon-Der-Flaass, A. V. Kostochka, D. R. Woodall (1999), *Transversals in uniform hypergraphs with property $(7,2)$*, Discrete Math. 207, 277–284 ($f(k,7) \le \lceil 7k/8 \rceil$).
- A. V. Kostochka (2002), *Transversals in uniform hypergraphs with property $(p,2)$*, Combinatorica 22(2), 275–285. **Paywall disclaimer:** we could not access the full text of Kostochka (2002); secondary sources attribute an asymptotic bound for large $r$ to it, so it is possible that explicit bounds for moderate $r \in \{11, 12, 13, 14\}$ appear there. Our novelty claim is strictly relative to accessible literature and December 2026 public repositories.
- K. Crick (Dec 2026), `erdos-644-unified-transversal-lean4` (explicitly notes that $r = 11, 12, 13$ constants `2/3, 25/39, 13/21` are compared, not proved).
- Javi Lopez (24 Dec 2026), `Javilop/erdos-644-local-transversals` (bounds for $r = 7, 8, 9, 10$, reaching `101/150 ≈ 0.6733` at $r=10$).
