# Erdős Problem #329 — A Strict $7/10$ Ceiling for Variable-Base Erdős–Turán Parabolic Blocks in Infinite Sidon Sets

**Status:** Verified partial result (obstruction for a natural family; does **not** resolve the Erdős–Krückeberg conjecture $\limsup |S \cap [1,X]|/\sqrt{X} = 1$).  
**Problem statement:** [erdosproblems.com/329](https://www.erdosproblems.com/329). Suppose $S \subseteq \mathbb{N}$ is an infinite Sidon set (all unordered sums $a+b$ with $a, b \in S$ are distinct, including $a = b$). How large can $\limsup_{X \to \infty} |S \cap [1, X]| / \sqrt{X}$ be? The best lower bound since Krückeberg (1961) is $1/\sqrt{2} \approx 0.7071$, and Erdős–Turán (1941) gives the upper bound $1$.

## Main Results

Let $S \subseteq \mathbb{N}$ be any fixed infinite Sidon set. As $p \to \infty$ through odd primes, choose for each $p$ any non-degenerate quadratic $Q(U) = AU^2 + CU + D \in \mathbb{F}_p[U]$ ($A \ne 0$), any integers $B \ge p$ and $T \ge 0$, and any cutoff $X \to \infty$. Writing $q(x) \in [0, p)$ for the least nonnegative residue of $Q(x) \bmod p$, set
$$
R = \{T + x + B\,q(x) : x \in \mathbb{Z},\ 0 \le x < p\}.
$$
We do **not** assume $R$ is Sidon (allowing $B < 2p$ carry compression) and we allow arbitrary thinning/trimming of $R$, as well as all parameters $(A, C, D, B, T, X)$ to vary with $p$.

1. **Theorem 1 (Quantitative Window Bound & Base $1/\sqrt{2}$ Ceiling):**
   If $B/p \to \beta \in [1, 2]$, $T/(Bp) \to a \ge 0$, and $(X - T)/(Bp) \to \lambda \in (0, 1]$, then
   $$
   \limsup_{p \to \infty} \frac{|S \cap R \cap [1, X]|}{p} \le \lambda - \frac{(\lambda - a)_+ (2 - \beta)}{3},
   $$
   and unconditionally $\limsup_{p \to \infty} |S \cap R \cap [1, X]| / \sqrt{X} \le 1/\sqrt{2}$.
2. **Theorem 2 (Strict $7/10$ Ceiling via Internal Carry Incidence):**
   Refining the average carry mass to $J = (3 - \beta)^2/4$ for $1 \le \beta < 3$ and adding a single internal carry collision with a retained low-index mark $x_0 \le p/20$, we prove the strict inequality
   $$
   \limsup_{p \to \infty} \frac{|S \cap R \cap [1, X]|}{\sqrt{X}} \le \frac{7}{10} = 0.70 < \frac{1}{\sqrt{2}}.
   $$
   **Corollary:** If an infinite Sidon set $S$ achieves $|S \cap [1, X]| / \sqrt{X} \to 1$ along a sequence of cutoffs $X \to \infty$, then at least $(3/10 - o(1))\sqrt{X}$ elements of $S \cap [1, X]$ must lie **outside** any choice of admissible Erdős–Turán parabolic block $R$ at each scale.

## Honest Scope & Prior Work

- **Scope:** This bounds only the contribution of **one** admissible Erdős–Turán parabolic block $R$ per scale to a fixed infinite Sidon set $S$. It does **not** bound $\limsup |S \cap [1, X]|/\sqrt{X}$ for general infinite Sidon sets $S$, nor does it change the classical bounds $[1/\sqrt{2}, 1]$.
- **Relation to prior work:** Recent community research notes ([`1337isnot1337/solved-conjectures#61`](https://github.com/1337isnot1337/solved-conjectures/issues/61), Dec 11, 2026) obtain a sharp $1/\sqrt{2}+o(1)$ ceiling for shifted periods of the three classical cyclic Sidon families (*Singer, Bose–Chowla, Ruzsa*). Here we treat the fourth classical family — variable-base Erdős–Turán parabolas with integer carry compression — and push the ceiling strictly below Krückeberg's $1/\sqrt{2}$ down to $7/10 = 0.70$.

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proofs of Theorems 1 and 2.
- [`REPRODUCE.md`](REPRODUCE.md) — Exact commands to run all three standard-library Python verifiers.
- [`checks/`](checks/) — Three independent exact-arithmetic Python verifiers (`verify_exact.py`, `verify_profiles_algebra.py`, `verify_070.py`) testing all finite collision identities, profile bounds, rational inequalities for $7/10$, and adversarial mutations.

## Verification & AI Disclosure

- **Orchestration & proofs:** GPT-6.3 Astra High.
- **Blind read-only adversarial audits:** Claude Opus 5.6 High audited both Theorem 1 and Theorem 2 in two separate clean read-only threads, checking every algebraic, geometric (genus $\le 1$ cover / Weil / Hasse–Weil), and numerical step by hand with zero substantive objections.
- **Independent exact checkers:** DeepSeek V4.1 Flash Max (two separate verifier suites, standard-library Python only).
- **Director review, novelty check & packaging:** Gemini Neon High (with DeepSeek High 6-channel novelty audit).
