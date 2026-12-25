# Erdős Problem #554 — Structural Barrier Theorems for the Adaptive Palette-History Framework ($C_5$ vs. $K_3$)

- **Problem:** [Erdős Problem #554](https://www.erdosproblems.com/554) (Erdős–Graham): show that $\lim_{k\to\infty} \frac{R_k(C_{2n+1})}{R_k(K_3)} = 0$ for every fixed integer $n \ge 2$.
- **Status of this entry:** **Verified partial result (structural impossibility / barrier theorem)** on the remaining open core $n = 2$ ($C_5$). This entry does **not** claim to resolve Erdős #554; it proves quantitatively that the prevailing recursive palette-history / adaptive feedback guessing-game framework for $R_k(K_3)$ (OpenAI 2026; Davis 2026; Soriano `hcsgzd` 2026) cannot close the remaining gap against the $\sqrt{k!}\,e^{O(\sqrt{k})}$ upper bound for $R_k(C_5)$.

## Main Results ([`PROOF.md`](PROOF.md))

### Theorem 1 (Exact Lower Bound for the Adaptive Two-Player Feedback Guessing Game — Lean 4.36 Certified)
Fix integers $j \ge 1$ and $d \ge 1$, and disjoint alphabets $A, D$ of size $d$. Consider deterministic valid adaptive strategies $(G^X, G^Y)$ over times $\{0, \dots, j - 1\}$ in which:
- player $X$ observes $x \in [j]^A$ and strictly earlier arrivals of $D$-labels, guessing each label $b \in D$ at most once along any play;
- player $Y$ symmetrically observes $y \in [j]^D$ and strictly earlier arrivals of $A$-labels, guessing each label $a \in A$ at most once along any play.

If $(G^X, G^Y)$ achieves at least one exact arrival-time hit on every pair $(x, y) \in [j]^A \times [j]^D$, then
$$2 d \ge j.$$
*(Machine-checked in pure Lean 4.36 without Mathlib or `sorry`: `BarrierTheorems.adaptive_game_single_label_hit_bound` and `BarrierTheorems.adaptive_game_lower_bound` in [`lean/BarrierTheorems.lean`](lean/BarrierTheorems.lean).)*

### Theorem 2 (Universal Non-Uniform Spherical-Packing Ceiling for the Palette-History Framework)
Let $k \ge 10^4$, and let $t_1, \dots, t_s \ge 1$ be **any** (not necessarily uniform) sequence of block sizes with $\sum_{a=1}^s t_a \le k$. Define $K_0 = 0$, $K_a = \sum_{b=1}^a t_b$, $d_1 = 0$, $d_a = \lceil (a - 1) / 2 \rceil$ for $a \ge 2$, and families $\mathcal{F}_a \subseteq \binom{[K_a]}{t_a}$ satisfying the asymmetric separation condition $|S \setminus T| \ge d_a$ for all distinct $S, T \in \mathcal{F}_a$. Then the number of vertices produced by the recursive palette-history construction satisfies
$$N_s := \prod_{a=1}^s |\mathcal{F}_a| \le \left(40 \sqrt{\frac{k}{\log k}}\right)^k.$$

### Consequence for Erdős #554 ($n = 2$, $C_5$)
- Even if the adaptive feedback game were tightened from $d = \lceil 10^{12} j \log j \rceil$ (Soriano Note I, `hcsgzd`) or $d = O(j \log\log j)$ (Soriano Note II) all the way down to its absolute information-theoretic floor $d = \lceil j/2 \rceil$ (Theorem 1), Theorem 2 proves that **no choice of block-size schedule $t_1, \dots, t_s$** inside the recursive palette-history packing paradigm can reach even $(c\sqrt{k})^k$ — always falling short of $\sqrt{k!}\,e^{O(\sqrt{k})} = (\sqrt{k/e}(1+o(1)))^k$ by at least a factor of $\Omega(\sqrt{\log k})$ in the base.
- Consequently, settling Erdős #554 for $C_5$ requires either breaking the $R(C_5, K_t)$-linked upper-bound barrier for $R_k(C_5)$, or a lower-bound construction for $R_k(K_3)$ fundamentally outside recursive palette-history packing.

## Relation to Prior Work & Honest Scope

- **OpenAI (Aug 2026, #183), Davis (`triangle.md`, `five.md`, Dec 2026), and Soriano (`hcsgzd` / `erdos-554-adaptive`, Dec 2026):** establish constructive lower bounds on $R_k(K_3)$ (up to $(c\sqrt{k}/(\log k)^3)^k$, $(c\sqrt{k}/\log k)^k$, and $(c\sqrt{k/(\log k\log\log k)})^k$) and upper bounds on $R_k(C_5)$ ($\sqrt{k!}\,e^{O(\sqrt{k})}$, improving Huang–Yang–Chen `arXiv:2608.01921`), noting empirically that a polylogarithmic/logarithmic gap remains. None proves the necessity bound $2d \ge j$ or the universal non-uniform packing ceiling $(40\sqrt{k/\log k})^k$.
- **Auxiliary controls in `verify_barriers.py`:** Section 3 includes a finite computational control ($q \in \{2,3,4,5\}$) for the point-doubled projective-plane $C_5$-free graph with $\Theta(N^{3/2})$ edges all lying in triangles; this construction is classically due to **Bollobás–Győri (2008)** and is included strictly as a sanity control, with zero novelty claimed for it.

## Contents & Verification

- [`PROOF.md`](PROOF.md): complete self-contained proof of Theorems 1 and 2.
- [`lean/BarrierTheorems.lean`](lean/BarrierTheorems.lean): pure Lean 4.36 formalization (no Mathlib, 0 `sorry`, standard axioms only) of Theorem 1 (`adaptive_game_lower_bound`), Hamming-ball disjointness (`sphere_packing_balls_disjoint`), and shift-graph triangle-freeness (`shift_graph_triangle_free`).
- [`checks/verify_barriers.py`](checks/verify_barriers.py): independent standard-library verification script (`all_passed=True`, exhaustive finite adaptive-game controls, 733 non-uniform palette schedules for $k \in \{10^4, 10^5, 10^6, 10^8\}$, and analytic-step checks).
- [`REPRODUCE.md`](REPRODUCE.md): exact commands to re-run both verifiers.

## AI Tools & Audit Disclosure

- **Mathematical formulation & proof drafting:** Gemini Neon (High).
- **Independent blind adversarial review:** Claude Opus 5.6 (High, read-only fresh thread) — verified Theorems 1 and 2 line by line; all 5 minor edge-case tightenings raised for Theorem 2 were incorporated directly into `PROOF.md`.
- **Lean 4.36 formalization & Python verifier:** DeepSeek V4.1 Flash (Max), independently re-executed on the clean public copy.
- **Six-channel novelty cross-check:** DeepSeek V4.1 Flash (High) + director line-by-line audit.
