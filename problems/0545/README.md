# Erdős Problem #545 — Diagonal Ramsey Equality, Small-Deficiency Absorption, and Random-Threshold Separation for Near-Complete Graphs

- **Problem:** [Erdős Problem #545](https://www.erdosproblems.com/545) (Erdős–Graham, eventual formulation for sufficiently large $m = \binom{n}{2} + t$, $0 \le t < n$): among all isolate-free graphs $G$ with $m$ edges, is the diagonal Ramsey number $R(G)$ maximized by $H_{n,t} = \widehat{K}_{n,t}$ ($K_n$ plus a vertex adjacent to $t$ vertices of $K_n$)?
- **Status of this entry:** **Verified partial results** (100% self-contained, zero dependence on unrefereed preprints). This entry does **not** claim to resolve the full sufficiently-large-$m$ conjecture.

## Main Results ([`PROOF.md`](PROOF.md))

### Theorem 1 (Exact Diagonal Equality for Fixed $\widehat{K}_{n,2}$ Plus Arbitrary Pendant Stars)
Let $n \ge 7$ and $t \ge 1$. For every fixed graph $G$ obtained from $K_n$ by adding one vertex $v^*$ adjacent to two distinct vertices $x_1, x_2 \in V(K_n)$ ($\widehat{K}_{n,2}$) **and** $t$ additional pendant edges attached to a nonempty subset $Z_{\mathrm{star}} \subseteq V(K_n)$, setting $p' := |Z_{\mathrm{star}} \cup \{x_1, x_2\}| \ge 2$, if $2t + p' \le n - 3$ then
$$R(G) = R(K_n) \le R(H_{n, t+2}).$$
*(Unifies and strictly extends the separate cases of Burr–Erdős–Faudree–Schelp 1989 Thm. 3 [pendant stars only, no $v^*$] and Thm. 4 [$\widehat{K}_{n,2}$ only, $t = 0$] to fixed mixed attachments.)*

### Theorem 2 (Small-Deficiency Attached Absorption $K_{n-s} \cup W$)
Completely self-contained deterministic absorption (using only classical BEFS 1989 Thm. 1, Chvátal 1977, Erdős 1947, and self-contained superadditivity / Asymmetric LLL proofs):
- **Theorem 2A:** General additive Ramsey bound for $G = X \sqcup W$ ($|X| = n - s$, components of $W$ attached to $\le 1$ vertex of $X$, $1 \le p \le n-s-1$, proper 2-coloring $W = L \sqcup R$ with $N_G(X) \cap W \subseteq L$, $\max(n-s, p+\ell) \le k \le n$).
- **Corollary 2B (All fixed $s \ge 4$, and $s = 3$):** For every fixed $s \ge 4$ and $n \ge n_0(s)$, every isolate-free graph $G$ with $m = \binom{n}{2} + t$ edges ($0 \le t < n$) of the form $K_{n-s} \cup W$ ($W$ a rooted forest with $1 \le p \le n-s-1$ and $p + \ell \le n - 1$, **with no bound on $\Delta(W)$ or component sizes**) satisfies
  $$R(G) < R(K_n) \le R(H_{n, t}).$$
  The same strict inequality holds at **$s = 3$** whenever $(\ell + 1) w_{\max} \le \frac{1}{2 \cdot 10^6} \frac{n^2}{(\ln n)^3}$.
- **Corollary 2C (Full-edge-budget brooms at $s = 2$):** For all sufficiently large $n$ and every $0 \le t < n$, the graph $K_{n-2} \cup B_{2n-4+t}$ ($K_{n-2}$ plus a star $K_{1, 2n-4+t}$ joined by a single edge from its center to one vertex of $K_{n-2}$, achieving the full edge budget $m = \binom{n}{2} + t$) satisfies
  $$R(K_{n-2} \cup B_{2n-4+t}) < R(K_n) \le R(H_{n, t}).$$

### Theorem 3 (Random-Threshold Separation Between $K_{n+1} \setminus K_r$ and $H_{n,t}$ in $G(N, 1/2)$)
Let $\alpha^* \approx 0.110027864438$ be the unique root of $H_2(\alpha^*) = 1/2$ in $(0, 1/2)$, and let $R_{\mathrm{rand}}(F)$ be the median random-Ramsey threshold in $G(N, 1/2)$. For every $\alpha \in (\alpha^*, 1/2)$, $r = \lfloor \sqrt{2\alpha n} \rfloor$, $t = n - \binom{r}{2}$, and $G_{n,r} = K_{n+1} \setminus K_r$ (same vertex count $n+1$ and edge count $m = \binom{n}{2}+t$ as $H_{n,t}$):
$$\liminf_{n \to \infty} \frac{R_{\mathrm{rand}}(G_{n,r})}{R_{\mathrm{rand}}(H_{n,t})} \ge 2^{\frac{1}{2} - \alpha} \quad (\text{approaching } 2^{\frac{1}{2}-\alpha^*} \approx 1.310368095 \text{ as } \alpha \downarrow \alpha^*),$$
and unconditionally $R(G_{n,r}) \ge (1 - o(1))\frac{n}{e} 2^{\frac{n}{2} - \alpha}$ (exponentially beating the trivial clique bound $R(K_{n+2-r})$ by $2^{\Omega(\sqrt{n})}$).

## Relation to Prior Work & Honest Scope

- **Theorem 1:** Burr–Erdős–Faudree–Schelp (1989) proved $R(K_n^{n-3}) = R(K_n)$ (Thm. 3, pure pendant stars) and $R(\widehat{K}_{n,2}) = R(K_n)$ (Thm. 4, $t = 0$). Theorem 1 handles the mixed fixed configuration $\widehat{K}_{n,2}$ plus $t \ge 1$ pendant edges simultaneously.
- **Theorem 2:** Recent partial results (`t2v2s4` and `3eeh6b`, Dec 2026; Yi Yu, Zenodo `24722893`/`24764400`/`24764484`, Dec 2026; Bloom–Liebenau 2015) cover vertex-disjoint unions $K_k \sqcup B$ or attached graphs with large deficiency ($s \ge 4000/\varepsilon$ or $s \ge 40\sqrt{\alpha n}$) and bounded $\Delta$. Theorem 2 specifically resolves the **anchored small-deficiency regime** ($s \ge 4$ fixed arbitrary with unbounded $\Delta(W)$, $s = 3$, and $s = 2$ full-edge-budget brooms) completely self-containedly without relying on unrefereed preprints.
- **Theorem 3:** First rigorous separation of median random-Ramsey thresholds between $K_{n+1} \setminus K_r$ and $H_{n,t}$ in $G(N, 1/2)$ (explicitly noting that a separation in $G(N,1/2)$ does not by itself imply $R(G_{n,r}) > R(H_{n,t})$ for worst-case colorings).

## Contents & Verification

- [`PROOF.md`](PROOF.md): complete, self-contained proof of Lemmas 0.1–0.4 and Theorems 1–3.
- [`checks/verify_545.py`](checks/verify_545.py): independent exact/rational Python verifier (`80/80` positive controls, `13/13` adversarial negative mutations rejected, exhaustive verification of 128,383 tuples for Theorem 1, certified rational brackets for $\alpha^*$ and $2^{1/2-\alpha^*}$).
- [`lean/Verify545.lean`](lean/Verify545.lean): pure Lean 4.36 formalization (653 lines, no Mathlib, 0 `sorry`, standard axioms only) of Theorem 1 margins, Ramsey superadditivity (Lemma 0.1), and Claim 2.2 blue embedding (0 axioms).
- [`REPRODUCE.md`](REPRODUCE.md): exact commands to re-run both verifiers.

## AI Tools & Audit Disclosure

- **Mathematical formulation & proof drafting:** Gemini Neon (High).
- **Independent blind adversarial review (2 fresh read-only rounds):** Claude Opus 5.6 (High) — Round 1 caught 0 critical, 3 moderate, and 9 minor items (all repaired); Round 2 returned **ACCEPT** with 0 critical and 0 moderate objections across all 5 results.
- **Exact Python & pure Lean 4.36 verification:** DeepSeek V4.1 Flash (Max), independently re-executed on the clean public copy.
- **Six-channel novelty cross-check:** DeepSeek V4.1 Flash (High) + director line-by-line audit.
