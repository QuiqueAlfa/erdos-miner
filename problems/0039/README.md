# Erdős Problem #39 ($500) — A Strict $9/19$ Power-Saving Barrier for Sparse Parabolic Prefix Encodings

**Status:** Verified partial result (structural barrier for a broad natural class of algebraic encodings; does **not** resolve Erdős #39 or improve Ruzsa's constructive exponent $\sqrt{2}-1$).  
**Problem statement:** [erdosproblems.com/39](https://www.erdosproblems.com/39). Is there an infinite Sidon set $A \subset \mathbb{N}$ such that $|A \cap \{1, \ldots, N\}| \gg_\varepsilon N^{1/2-\varepsilon}$ for every $\varepsilon > 0$? The best constructive lower bound remains $N^{\sqrt{2}-1+o(1)}$ ($\sqrt{2}-1 \approx 0.41421$, Ruzsa 1998; explicit construction by Cilleruelo 2014).

## Main Results

Let $F$ be any field of odd prime characteristic $p$, and consider the parabola map $P(x) = (x, x^2)$ into $F^2$ (whose image is an additive Sidon set). For any finite subset $X \subset F$ with $|X| > 1$, define
$$
a = \log_p |X|, \qquad v = \dim_{\mathbb{F}_p} \operatorname{aff}(X), \qquad d = \dim_{\mathbb{F}_p} \operatorname{aff}(P(X)).
$$

1. **Theorem 1 (Nested Sparse Prefix Dimension Barrier):**
   For any nested chain of finite subsets $X_j \subseteq X_{j+1} \subset F$ with $a_j \to \infty$ and consecutive scale ratios $a_{j+1}/a_j \to 1$,
   $$
   \limsup_j \frac{7v_j + 2d_j}{a_j} \ge 12.
   $$
   The same inequality holds in a **uniform finite-horizon form**: for any $\varepsilon > 0$, it is impossible to have $7v_j + 2d_j \le (12-\varepsilon)a_j$ throughout a chain spanning from $a_1$ to $a_s \ge 2a_1$ once $a_1$ is sufficiently large and consecutive scale ratios are sufficiently close to $1$, with thresholds depending only on $\varepsilon$ (and independent of $p$ and $F$). Neither subspace structure nor positive density inside $\operatorname{aff}(X_j)$ is assumed, and $d_j$ allows arbitrary $\mathbb{F}_p$-linear mixing of the two coordinates of $(x, x^2)$.
2. **Lemma (Frobenius-Coordinate Fiber Bound):**
   For every finite subset $X \subset F$ in odd prime characteristic $p$,
   $$
   |X| \le 2^v \, p^{d-v}.
   $$
3. **Corollary (Strict $9/19 < 1/2$ Power-Saving Ceiling for Two Encoding Models):**
   Under either of the following coordinate-budget measures:
   - **(A) Separate coordinates:** $C(X) = v + u$, where $u = \dim_{\mathbb{F}_p} \operatorname{aff}(\{x^2 : x \in X\})$;
   - **(B) Mixed carry-free coordinates:** $C(X) = t\,d$, where $t = \log_p(2p-1)$ (corresponding to reading coordinates in $\{0,\dots,p-1\}$ of an arbitrary $\mathbb{F}_p$-affine basis of $\operatorname{aff}(P(X))$ as digits in base $2p-1$ or larger),

   any infinite Sidon sequence $A = \{n_1 < n_2 < \cdots\}$ with distinct labels $x_i \in F$ and $X_m = \{x_1, \ldots, x_m\}$ satisfying $\log_p n_m \ge C(X_m) - o(\log_p m)$ obeys the strict power ceiling
   $$
   \liminf_{N \to \infty} \frac{\log |A \cap [1, N]|}{\log N} \le \frac{9}{19} \approx 0.47368 < \frac{1}{2}.
   $$
   By the finite-horizon theorem, the same ceiling $9/19$ still holds even if the field $F$, characteristic $p$, basis, and labels are allowed to change completely between unboundedly many horizons $M$ (provided the prefix budget holds uniformly for $\lfloor\sqrt{M}\rfloor \le m \le M$ with $\log_p M \to \infty$).

## Honest Scope & Prior Work

- **Scope:** This is a structural barrier for compatible nested sparse parabolic encodings obeying the affine-dimension cost budgets (A) or (B). It does **not** rule out general infinite Sidon sets achieving $N^{1/2-\varepsilon}$, nor does it cover rank-dropping projections that are only injective on a sparse set, cheaper non-carry-free integer encodings, general bilinear maps without squaring structure, or unrelated block constructions without a common realization. Since $9/19 > \sqrt{2}-1$, it does not improve the known lower bound on #39.
- **Comparison with prior work:**
  - `1337isnot1337/solved-conjectures#1350` (`FILTERED.md`, Dec 2026) proves a quadratic-graph dimension obstruction only for **full nested vector subspaces** $V_1 \subset \cdots \subset V_N$ ruling out logarithmic excess ($S \ge (\sqrt{8N+9}-5)/2$), explicitly leaving open sparse prefixes and sublinear losses $q^{o(m)}$. Here we remove both the subspace assumption and the full-density assumption and obtain a **linear / power-saving** ceiling $9/19 < 1/2$.
  - Roche-Newton and Shparlinski (`arXiv:1407.2273`) study $\dim f(\mathbb{A})$ for an affine subspace $\mathbb{A}$ avoiding subfields at a single scale; here we treat arbitrarily sparse nested subsets $X_j$ via the joint graph $(x, x^2)$ and cross-scale subfield rigidity ($7v+2d \ge 12a$). (At a single scale, a full finite subfield already gives $v=a$, $d=2a$, hence $7v+2d = 11a < 12a$, showing that multi-scale compatibility is essential.)

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof of Theorem 1, the Frobenius fiber lemma, and the $9/19$ integer encoding corollaries.
- [`REPRODUCE.md`](REPRODUCE.md) — Exact commands to run the standard-library Python verifier.
- [`checks/verify_parabola_barrier.py`](checks/verify_parabola_barrier.py) — Exact-arithmetic (`fractions.Fraction`) verifier checking all Fourier–Motzkin rational implications, Cost A and Cost B polynomial/prime bounds (all 53 odd primes $<256$ and shifted binomial positivity for $p \ge 256$), exhaustive finite-field checks across all 2,723 nonempty subsets of $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9, \mathbb{F}_{11}$ (22,760 pairs) plus a deterministic sample on $\mathbb{F}_{25}$, and positive/negative mutation controls.

## Verification & AI Disclosure

- **Orchestration & proof:** GPT-6.3 Astra High.
- **Blind read-only adversarial audit:** Separate clean GPT-6.3 Astra High instance audited every step of the proof (subfield extraction, exponent margins, uniform dyadic losses, Moore/Frobenius fiber bound, integer applications) with zero substantive objections.
- **Independent exact verifier:** DeepSeek V4.1 Flash Max (exact rational Fourier–Motzkin + exhaustive finite-field checks + mutation controls), consolidated into a single sanitized standard-library script (`checks/verify_parabola_barrier.py`).
- **Director review, novelty check & packaging:** Gemini Neon High (with DeepSeek High 6-channel + sibling-problem novelty audit).
