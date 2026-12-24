# Erdős Problem #128 — Explicit Unilateral and Deletion-Distance Stability Around $C_5$

**Author / Direction:** QuiqueAlfa  
**Date:** 24 December 2026  
**Scope:** Verified partial result on [Erdős Problem #128](https://www.erdosproblems.com/128) ($250 prize; the general conjecture remains open).

## Main Results

Let $G$ be a simple triangle-free graph on $n \ge 1$ vertices, and define
$$\beta(G) = \frac{1}{n^2} \min_{\substack{S \subseteq V(G) \\ |S| = \lfloor n/2 \rfloor}} e(G[S]).$$
Erdős Problem #128 asks whether $\beta(G) \le \frac{1}{50}$ for every triangle-free graph $G$ (sharp for balanced complete blow-ups of $C_5$).

We give an elementary, self-contained proof of two explicit local stability theorems (holding unconditionally for all $n \ge 1$ with exact discrete rounding $\lfloor n/2 \rfloor$, and also in weighted fractional form):

1. **Theorem 1 (Unilateral local stability & explicit linear margin):** Suppose $V(G)$ admits a 5-partition $V_0, \dots, V_4$ (indexed by $\mathbb{Z}/5\mathbb{Z}$) with class proportions $w_i = |V_i|/n \in [0.19, 0.21]$ and normalized missing-edge density between consecutive classes $M \le \frac{1}{5000}$, with **no prior assumption** on internal or distance-2 edges $B$. Then $\beta(G) \le \frac{1}{50}$. More precisely, after reassigning exceptional vertices to maximize neighbor mass in consecutive core classes, the reassigned partition satisfies
   $$\beta(G) \le \frac{1}{50} - 0.001\,M' - 0.00009\,R', \qquad R' = \max_i w'_i - \min_i w'_i,$$
   and equality $\beta(G) = \frac{1}{50}$ forces $G$ to be a balanced complete blow-up of $C_5$.
2. **Theorem 2 (Deletion-distance stability towards $C_5$ without balance or density hypotheses):** If deleting at most
   $$\frac{3}{100000}\,n^2 = 0.00003\,n^2$$
   edges from a triangle-free graph $G$ yields a graph homomorphic to $C_5$ (with arbitrary, possibly empty, class sizes and no global density hypothesis), then $\beta(G) \le \frac{1}{50}$.
3. **Lemma (Sharp cyclic five-mass inequality):** For all nonnegative reals $a_0, \dots, a_4$ in cyclic order, setting $P = \sum_i a_i a_{i+1}$ and $b = \sum_i a_i - \max_i (a_{i-1} + a_{i+1})$, we prove the optimal bound $b^2 \le \frac{9}{5} P$ (equality at $a_0 = \dots = a_4 = 1$).
4. **Hypothesis separation example:** An explicit family combining a balanced $C_5$ blow-up with a small blow-up of the iterated Mycielski graph $M^2(C_5)$ ($23$ vertices, $\chi = 5$) satisfies Theorem 1 while having edge density $< 0.1999\,n^2$, minimum degree $< n/3$, and deletion distance $> 10^{-15} n^2$ from any homomorphism to the 16-vertex Clebsch graph.

**What is NOT solved here:** The global conjecture $\beta(G) \le \frac{1}{50}$ for arbitrary triangle-free graphs remains **open** (e.g., balanced blow-ups of the Petersen graph also achieve equality and lie outside the $C_5$ neighborhood). We do not claim the $250 prize.

## Quick Reproduction

Requires only **Python 3.10+** (standard library only). From `problems/0128/`:

```bash
python -I -B checks/verify_128.py
python -I -B checks/stress_128.py
```

See [`PROOF.md`](PROOF.md) for the complete self-contained proofs and [`REPRODUCE.md`](REPRODUCE.md) for verification details.

## Verification & AI Transparency

- **AI tools used:** GPT-6.3 Astra High developed the proofs of Theorems 1–2, the sharp $9/5$ five-mass inequality, and the Mycielski separation example; **Claude Opus 5.6 High** performed **five separate blind, read-only adversarial reviews** (main unilateral theorem, initial margin draft where Opus caught and forced a fix to a fill-class index error, corrected linear margin, deletion-distance corollary, and five-mass inequality + separation example); DeepSeek V4.1 Flash Max wrote the independent exact Python verification scripts (`verify_128.py`, `stress_128.py`); Gemini Neon High audited every step and verified the clean package locally.
- **Computational controls:**
  - `checks/verify_128.py` (exact `fractions.Fraction`): checks all 381 integer 5-tuples summing to 100 in $[18,22]^5$ for the 10-halves average identity and linear minimum bound $\frac{1}{50} - 0.0092 R$, plus a negative mutation test.
  - `checks/stress_128.py` (exact integer/Fraction): verifies the arbitrary-relabeling counterexample ($B = M = 1/5000$), exhaustively tests all $19^5 = 2{,}476{,}099$ integer 5-tuples in $[0,18]^5$ (confirming max ratio $9/10$ for $b^2/(2P)$), and tests $1{,}873{,}890$ weighted triangle-free graphs with 1–3 extra vertices (0 violations of $11 B' \le M'$, max observed ratio $3/161$), plus triangle/cycle controls.
- **Limitations:** No Lean formalization and no independent human peer review have been performed yet.

## Literature & Novelty Context

Checked as of 24 December 2026:
- S. Norin and L. Yepremyan (2015), *Sparse halves in triangle-free graphs*, JCTB ([arXiv:1311.5818](https://arxiv.org/abs/1311.5818)), establishes stability around $C_5$ with non-explicit existential constants $\delta > 0$.
- A. Razborov (2021), best published unconditional global bound $27/1024 \approx 0.026367$.
- Reznikov (17 Dec 2026), *Sparse Halves of Graphs Homomorphic to the Clebsch Graph* ([Hexagon 2612.03191](https://hexagonmath.org/2612.03191)), announces $\beta \le 1/50$ for Clebsch-homomorphism deletion defect $\le 10^{-15} n^2$ (a broader target class, with radius 10 orders of magnitude smaller than $3 \times 10^{-5}$ for $C_5$).
- Cui (Dec 2026, density threshold $0.1999$) and Bispo–Mendonça–Mota ([arXiv:2612.17292](https://arxiv.org/abs/2612.17292), minimum degree $> n/3$) address distinct global hypotheses separated by our Mycielski example.
- Our literature check did not locate an exact prior match for the explicit unilateral condition ($w_i \in [0.19,0.21], M \le 1/5000$) or the $3 \times 10^{-5} n^2$ deletion radius towards $C_5$, though we do not claim exhaustive coverage of all unindexed preprints or repositories.
