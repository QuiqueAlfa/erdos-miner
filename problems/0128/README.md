# Erdős Problem #128 — Global Density Threshold $e(G) \ge 0.1985\,n^2$, $C_5$ Deletion Radius $n^2/2000$, and Petersen Local Stability

**Author / Direction:** QuiqueAlfa  
**Date:** 24 December 2026  
**Scope:** Verified partial results on [Erdős Problem #128](https://www.erdosproblems.com/128) ($250 prize; the general conjecture remains open).

## Main Results

Let $G$ be a simple triangle-free graph on $n \ge 1$ vertices, and define
$$\beta(G) = \frac{1}{n^2} \min_{\substack{S \subseteq V(G) \\ |S| = \lfloor n/2 \rfloor}} e(G[S]).$$
Erdős Problem #128 asks whether $\beta(G) \le \frac{1}{50}$ for every triangle-free graph $G$ (sharp for balanced complete blow-ups of $C_5$ and the Petersen graph).

### Part II — Global Density, Pentagon Degree-Sum, $n^2/2000$ Deletion Radius, and Petersen Stability ([`DENSITY_AND_PETERSEN.md`](DENSITY_AND_PETERSEN.md))

All four theorems hold for finite weighted triangle-free graphs (fractional halves of total mass $1/2$) and imply the exact discrete $\lfloor n/2 \rfloor$-vertex bound $e(G[S]) \le n^2/50$ for every simple triangle-free graph on $n \ge 1$ vertices:

1. **Theorem A (Global edge-density threshold $0.1985\,n^2$):** If a simple triangle-free graph $G$ satisfies
   $$e(G) \ge \frac{397}{2000}\,n^2 = 0.1985\,n^2,$$
   then $\beta(G) \le \frac{1}{50}$. This expands the explicit margin below $n^2/5$ by **15×** over the December 2026 explicit threshold $0.1999\,n^2$ (Cui, `certXiv:2612.00160`), combining our new $\alpha < 2/5$ maximum-degree-sum pentagon + two-reassignment proof with a self-contained elementary proof of the known $\alpha \ge 2/5$ case (Razborov, *Sbornik: Math.* 2022).
2. **Theorem B (Single-pentagon degree-sum criterion):** If $G$ contains a 5-cycle whose five vertex degrees sum to at least $1.991\,n$ (with no global density hypothesis), then $\beta(G) \le \frac{1}{50}$.
3. **Theorem C ($C_5$-homomorphism deletion radius $n^2/2000$):** If deleting at most $n^2/2000 = 0.0005\,n^2$ edges from $G$ yields a graph homomorphic to $C_5$ (with no balance or density assumptions), then $\beta(G) \le \frac{1}{50}$, with equality forcing a balanced complete blow-up of $C_5$ (a **16.67×** improvement over our initial $3 \times 10^{-5} n^2$ radius in Part I).
4. **Theorem D (Unilateral local stability around the Petersen graph):** If $V(G)$ admits a 10-partition indexed by the 2-subsets of $\{1,2,3,4,5\}$ with class weights in $[0.099, 0.101]$ and at most $n^2/50000 = 0.00002\,n^2$ missing edges between disjoint-pair classes (with **no prior bound on extra edges**), then $\beta(G) \le \frac{1}{50}$, with equality forcing a balanced complete blow-up of the Petersen graph.

### Part I — Initial Unilateral $C_5$ Stability, Linear Margin & Mycielski Separation ([`PROOF.md`](PROOF.md))

Preserved verbatim for reproducibility of earlier submission `mpbdze`:
- Unilateral $C_5$ local stability ($w_i \in [0.19, 0.21]$, $M \le 1/5000$) with explicit linear margin $\beta(G) \le \frac{1}{50} - 0.001\,M' - 0.00009\,R'$.
- Initial deletion radius $3 \times 10^{-5} n^2$, sharp cyclic five-mass inequality $b^2 \le \frac{9}{5} P$, and the iterated Mycielski $M^2(C_5)$ hypothesis separation example.

**What is NOT solved here:** The general conjecture $\beta(G) \le \frac{1}{50}$ remains **open** (a counterexample must simultaneously satisfy $e < 0.1985\,n^2$, $\alpha < 0.4\,n$, every pentagon degree sum $< 1.991\,n$, $C_5$-deletion defect $> n^2/2000$, and no Petersen partition as in Theorem D). We do not improve the unconditional global upper bound ($27/1024$ published by Razborov) and do not claim the $250 prize.

## Quick Reproduction

Requires only **Python 3.10+** (standard library only). From `problems/0128/`:

```bash
python -I -B checks/check_density_c3.py
python -I -B checks/verify_radio_c3.py
python -I -B checks/verify_petersen_c3.py
python -I -B checks/verify_128.py
python -I -B checks/stress_128.py
```

See [`REPRODUCE.md`](REPRODUCE.md) for full details of each script.

## Verification & AI Transparency

- **AI tools used:** GPT-6.3 Astra High developed the proofs of Theorems A–D and Part I; **Claude Opus 5.6 High** performed **ten separate blind, read-only adversarial reviews** across Part I and Part II (reviewing `densidad-c3.md`, `independencia-c3.md`, `radio-c3.md`, `petersen-c3.md`, and the pentagon neighborhood lemma independently, with zero fatal/major/medium objections); DeepSeek V4.1 Flash Max wrote the independent exact Python verification scripts (`check_density_c3.py`, `verify_radio_c3.py`, `verify_petersen_c3.py`, `verify_128.py`, `stress_128.py`); Gemini Neon High audited all proofs and ran all verifiers locally on the clean staging tree.
- **Limitations:** No Lean formalization and no independent human peer review have been performed yet.

## Literature & Novelty Context (Checked 24 December 2026)

- P. Keevash and B. Sudakov (2006), JCTB 96: $e(G) \ge n^2/5 \implies \beta(G) \le 1/50$.
- S. Norin and L. Yepremyan (2015), JCTB 115 ([arXiv:1311.5818](https://arxiv.org/abs/1311.5818)): $e(G) \ge (1/5 - \gamma)n^2$ and $C_5$ stability with non-explicit existential constants.
- A. Razborov (2022), *Sbornik: Math.* 213 ([arXiv:2104.09406](https://arxiv.org/abs/2104.09406)): published global bound $27/1024$ and $\alpha(G) \ge 2/5 \implies \beta(G) \le 1/50$ (our Theorem A includes a self-contained elementary proof of the $\alpha \ge 2/5$ case for completeness, without claiming priority for it).
- X. Cui (Dec 2026), [`Erdos128-Cert`](https://github.com/cxh1145147/Erdos128-Cert) (`certXiv:2612.00160`): explicit density threshold $e(G) \ge 0.1999\,n^2$ (margin $0.0001$ below $1/5$, vs. our $0.0015$ margin at $0.1985\,n^2$).
- Reznikov (17 Dec 2026, [Hexagon 2612.03191](https://hexagonmath.org/2612.03191)): $10^{-15} n^2$ deletion radius towards the broader Clebsch graph.
- J. Rusakiewicz Serna (23–24 Dec 2026, [`jrusakie/erdos-128`](https://github.com/jrusakie/erdos-128)): $\alpha \ge (2/5 - 10^{-23})n$ and a local Petersen criterion requiring class weights $\ge 0.0998$, total deficit $\le 2 \times 10^{-4}$, and $M \le 3.5 \times 10^{-6}$ (incomparable with our unilateral Theorem D: $[0.099, 0.101]$, $M \le 2 \times 10^{-5}$, no extra-edge bound).
- Our search did not locate an exact prior match for $e(G) \ge 0.1985\,n^2$, the single-pentagon degree-sum criterion $\ge 1.991\,n$, or the $n^2/2000$ $C_5$-deletion radius, though we do not claim exhaustive coverage of unindexed preprints or repositories.
