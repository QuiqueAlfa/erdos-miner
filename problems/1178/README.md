# Erdős Problem #1178 — Strict Asymptotic Improvement $f_3(n, 10, 7) \le \frac{10}{111}n^2 + O(n)$ for General Simple 3-Graphs

**Status:** Verified partial result (new asymptotic upper bound $b_7 \le 10/111 < 13/144$ for all simple 3-graphs without linearity assumption; does **not** settle the full Brown–Erdős–Sós conjecture $d_r(e) = (r-2)e + 3$).  
**Problem statement:** [erdosproblems.com/1178](https://www.erdosproblems.com/1178). For $r, e \ge 3$, let $d_r(e)$ be the minimal $d$ such that $\mathrm{ex}_r(n, \mathcal{F}_{r,d,e}) = o(n^2)$, where $\mathcal{F}_{r,d,e}$ is the family of $r$-uniform hypergraphs with $e$ edges on at most $d$ vertices. The Brown–Erdős–Sós conjecture asserts $d_r(e) = (r-2)e + 3$, which reduces to $f_3(n, k+3, k) = o(n^2)$ for all $k \ge 3$. Let $b_k = \limsup_{n \to \infty} f_3(n, k+3, k)/n^2$.

## Main Result

**Theorem.** *Let $H$ be any simple $3$-uniform hypergraph on $n$ vertices (repeated pairs are allowed; linearity is **not** assumed) such that every seven distinct triples span at least eleven vertices. Then*
$$
|E(H)| \le \frac{10}{111}\,n^2 + O(n).
$$
*In particular,*
$$
b_7 = \limsup_{n \to \infty} \frac{f_3(n, 10, 7)}{n^2} \le \frac{10}{111} \approx 0.09009009 < \frac{13}{144} \approx 0.09027778,
$$
*a strict improvement of $\frac{13}{144} - \frac{10}{111} = \frac{1}{5328} \approx 1.8769 \times 10^{-4}$ over the previous best bound $13/144$.*

## Proof Outline & Key Ideas

Starting from the root-projection framework of Gishboliner–Solymosi (`arXiv:2606.25931`) and the root-switching / sealing accounting of Wu–Peng (`10.5281/zenodo.25067086`, v3.0.0), we bypass any regularity lemma or linearity reduction and prove $30N - 37L \ge -O(m)$ directly using discharging weights $30s - 37\ell$ (giving balances $-5, +2, +9, +30$ on trees of sizes $6, 5, 4, 1$):

1. **Minimum-degree reduction:** Iteratively removing vertices of degree $< j/6$ loses at most $(n^2 - (n')^2)/12 + O(n)$ triples, and $1/12 < 10/111$.
2. **Classification of critical families:** Every sealed 6-triple family $D$ on 9 vertices has $u \le 3$ full roots; families with $u=1$ have balance $\ge +5$, those with $u=3$ have balance $\ge +12$, and the only families with negative balance ($-2$) are **critical families** ($u = 2$ full roots and four loaded trees of size $5$). We prove that every critical family falls into exactly one of two disjoint branches:
   - **Branch (i) — Prism + seventh triple:** admits an isolated flag $(f, z)$ paired with a loose triangle whose interior vertices lie in the loaded tree of $f$; adding $f$ to two colliding loose triangles produces a forbidden $(10, 7)$ configuration, bounding multiplicity by $\le 3$ and spending $2$ of the $30$ surplus units per use.
   - **Branch (ii) — Unique double family:** isomorphic to $\{oxy, ouv, xua, xub, xvc, xvd\}$, where each non-full root $f$ has a unique globally sealed twin $g$ sharing a repeated pair and a private point $a \in f \setminus g$.
3. **Private-point incidence compensation:** In $P_f$, all $d(a) - 1$ edges coming from triples $h \ne f$ containing $a$ avoid $g$ and avoid every double-family tree loaded at $f$. Vertex-counting in $P_f$ yields $n/6 - 1 \le d(a) - 1 \le \frac{4}{5}(n - 3 - 5B_f) + 5 \implies B_f \le \frac{19}{120}n + O(1) \le d(a) - 1 + O(1)$ (using $\frac{19}{120} < \frac{1}{6}$), yielding $M \ge 4B - O(m)$ marks. Each mark safely receives $1/2$ surplus unit from unloaded trees of size $\le 5$ or non-critical families (where the twin $g$ loses both $f$ and $h$ and therefore has loaded tree size $\le 4$, contributing $+7$ surplus), completely paying the $-2B$ deficit.

## Honest Scope & Prior Work

- **Scope:** Improves the quadratic density constant $b_7$ for all simple 3-graphs from $13/144$ to $10/111$. The Brown–Erdős–Sós conjecture asks for $f_3(n, 10, 7) = o(n^2)$ ($b_7 = 0$), which remains open.
- **Comparison with prior records for $k = 7$:**
  - Gishboliner–Solymosi (`arXiv:2606.25931`, linear 3-graphs): $5/54 \approx 0.09259$.
  - Wu–Peng (`10.5281/zenodo.25067086` v3.0.0, Dec 2026, all simple 3-graphs): $b_7 \le 13/144 \approx 0.09028$ (their six-edge prism argument was applied to $k = 6$, yielding $6/71$, whereas $k \ge 7$ used component-size accounting $C_k$).
  - EPD submission `vt2nuy` (Dec 23, 2026, linear 3-graphs only): $a_7 = 13/144$, matching Wu–Peng at $k = 7$ only under linearity.

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of $f_3(n, 10, 7) \le \frac{10}{111}n^2 + O(n)$.
- [`REPRODUCE.md`](REPRODUCE.md) — Exact commands to run the standard-library Python verifier.
- [`checks/verify_b7_10_111.py`](checks/verify_b7_10_111.py) — Independent exact-arithmetic verifier checking all 1,458 canonical presentations (6 unlabeled 6-vertex trees × 243 root colorings, matching all 314,928 labeled presentations by orbit weights), the exhaustive classification into 30 prism + 96 double critical families, all 2,184 twin-root incidence implications, all exact discharging/ratio inequalities, and adversarial mutation controls.

## Verification & AI Disclosure

- **Orchestration & proof:** GPT-6.3 Astra High.
- **Blind read-only adversarial audit:** Separate clean GPT-6.3 Astra High instance verified the proof end-to-end and independently enumerated all 314,928 labeled presentations with zero substantive objections.
- **Independent exact verifier:** DeepSeek V4.1 Flash Max (exhaustive 1,458-family checker + 2,184 twin checks + mutation controls), consolidated into a single sanitized standard-library script (`checks/verify_b7_10_111.py`).
- **Director review, novelty check & packaging:** Gemini Neon High (with DeepSeek High 6-channel novelty audit).
