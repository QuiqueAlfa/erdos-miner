# Erdős Problem #568 — Uniform Sub-3/2 Ramsey Bounds under the Quadratic Clique Test and Uniform $K_k$-Supersaturation

- **Problem:** [Erdős Problem #568](https://www.erdosproblems.com/568) (*Ramsey size linearity*, Erdős–Faudree–Rousseau–Schelp 1993): if $G$ is a fixed graph satisfying $R(G, T_n) = O_G(n)$ for every $n$-vertex tree $T_n$ (automatic by Chvátal's theorem) and $R(G, K_n) = O_G(n^2)$, does it follow that $R(G, H) = O_G(m)$ for every graph $H$ with $m$ edges and no isolated vertices?
- **Status of this entry:** **Verified partial result** (does **not** claim to resolve the full linearity conjecture $R(G, H) = O_G(m)$).

## Main Results ([`PROOF.md`](PROOF.md))

### Theorem 1 (Uniform Sub-$3/2$ Ramsey Bound under the Exact Quadratic Clique Test)
There exists an explicit absolute constant $\delta_0 > 0$ (**independent of $G$**) such that for every fixed graph $G$ satisfying $R(G, K_n) = O_G(n^2)$ as $n \to \infty$ and every graph $H$ with $m \ge 1$ edges and no isolated vertices,
$$R(G, H) = O_G\!\left(m^{\frac{3}{2} - \delta_0}\right).$$
Specifically, if $R(G, K_n) \le A n^2$ for all $n \ge 1$ ($A \ge 1$) and $h = v(G)$, then $G$ is $3$-degenerate and $4$-colorable ($\chi(G) \le 4$), and:
1. **Bipartite $G$ ($\chi(G) \le 2$):**
   $$R(G, H) = O\!\left(A^{36/25} h^{2/25} m^{36/25} \bigl(\ln(6 e \sqrt{A}\, m)\bigr)^{24/25}\right) = O_G\!\left(m^{1.44} (\ln m)^{0.96}\right)$$
   (using Alon–Krivelevich–Sudakov 2003, Thm. 3.5 for $r = 3$; Part 3 also yields a fully self-contained uniform power saving without citing AKS03).
2. **$3$-colorable $G$ ($\chi(G) \le 3$):** $R(G, H) = O_G\!\left(m^{3/2 - \delta_3}\right)$ with $\delta_3 = 10^{-9}$ (self-contained).
3. **General $G$ ($\chi(G) \le 4$):** $R(G, H) = O_G\!\left(m^{3/2 - \delta_0}\right)$ with $\delta_0 = 3 \times 10^{-20}$ (self-contained).

### Theorem 2 (Uniform $K_k$-Supersaturation for $k$-Partite $r$-Degenerate Graphs)
For all integers $k \ge 2$ and $r \ge 1$, there exist explicit positive constants $\beta(k, r) > 0$ and (for $k \ge 3$) $\tau(k, r) = \frac{(k - 2)\beta(k, r)}{4k - 4 - 2\beta(k, r)} > 0$, depending **only** on $k$ and $r$ (**independent of $h = v(G)$**), such that every $k$-partite $r$-degenerate graph $G$ on $h$ vertices satisfies:
1. $\operatorname{ex}(N, K_k, G) = O_{k, r, h}\!\left(N^{k - \beta(k, r)}\right)$ for all $N \ge 1$, and
2. (for $k \ge 3$) every $G$-free graph $F$ on $n$ vertices with $\Delta(F) \le d$ satisfies $K_k(F) = O_{k, r, h}\!\left(n d^{k - 1 - \tau(k, r)}\right)$.

For $r = 3$:
$$\beta(3, 3) = \frac{1}{15\,189\,200},\quad \tau(3, 3) = \frac{1}{121\,513\,598},\qquad \beta(4, 3) = \frac{1}{122\,447\,788\,131\,240\,000},\quad \tau(4, 3) = \frac{1}{734\,686\,728\,787\,439\,999}.$$

## Relation to Prior Work & Honest Scope

- **Theorem 1 vs. prior #568 results:**
  - **Demin** (`10.5281/zenodo.25081176`, Dec 2026) proves $R(G, H) \le 8\cdot 10^5 A^{3/2} m \sqrt{v} \ln(6e\sqrt{A}\, m) \le 1.2\cdot 10^6 A^{3/2} m^{3/2} \ln(6e\sqrt{A}\, m)$ under $R(G, K_n) \le A n^2$. Theorem 1 strictly lowers the exponent below $3/2$ by an **absolute constant independent of $G$**.
  - **Davis** (`1337isnot1337/solved-conjectures`, `containers.md`, Dec 2026) proves a deletion-number bound $O_G(m^{3/2 - 2^{-(s+1)}}(\log 2m)^{1 - 2^{-s}})$, which yields a qualitative exponent $< 3/2$ for each fixed $G$ with $\delta_G = 2^{-v(G)} \to 0$ decaying exponentially in $v(G)$. Theorem 1 removes the dependence of the exponent saving on $v(G)$ completely and gives the explicit uniform exponent $36/25 = 1.44$ for all bipartite $G$.
  - **Javi Lopez** (`erdosproblemaday.com/submission/jf96b6`, Dec 2026) and **Davis** (`nested.md`) establish full linearity $O_G(m)$ under strictly stronger clique-test hypotheses ($R(G, K_t) \le t^{4/3+o(1)}$, $t^{1.3869}$ bipartite, or $t^{5/4}$). Theorem 1 works under the **exact quadratic hypothesis** $R(G, K_n) = O_G(n^2)$ of Erdős #568.
- **Theorem 2 vs. extremal literature (explicit overlaps acknowledged):**
  - The special case $k = 2$ recovers a qualitative form of Alon–Krivelevich–Sudakov (2003, Thm. 3.5); the bipartite case for general $k$ follows from AKS03 + Gerbner–Palmer (2019, Cor. 8); $h$-dependent exponents $\varepsilon(G)$ for fixed $k$-partite $G$ are classical (Alon–Shikhelman 2016, Prop. 2.1); and complete $k$-partite $K_{s_1,\dots,s_k}$ are covered by Balogh–Jiang–Luo (2024, Thm. 1).
  - The new contribution of Theorem 2 is the **$h$-independent exponent saving $\beta(k, r) > 0$ for all non-bipartite $k$-partite $r$-degenerate graphs ($k \ge 3$)** (in contrast to the failure of the naive uniform analogue in $k$-uniform hypergraphs, Fox–Sankar–Simkin–Tidor–Zhou 2024, Cor. 3.5) together with its bounded-degree localization $K_k(F) = O_{k,r,h}(n d^{k-1-\tau(k,r)})$.

## Contents & Verification

- [`PROOF.md`](PROOF.md): complete, self-contained proof of Lemmas 1–5 and Theorems 1–2.
- [`checks/verify_568_exponents.py`](checks/verify_568_exponents.py): independent exact rational verifier (`fractions.Fraction` + certified rational Taylor bounds for $\exp$): **202/202** baseline checks, **13/13** positive controls, **6/6** adversarial negative mutations rejected.
- [`lean/Verify568.lean`](lean/Verify568.lean): pure Lean 4.36 algebraic certification (no Mathlib, **26/26** theorems, 0 `sorry`, 0 axioms via `#print axioms`).
- [`REPRODUCE.md`](REPRODUCE.md): exact commands to re-run both verifiers.

## AI Tools & Audit Disclosure

- **Proof discovery & drafting:** Gemini Neon (High).
- **Independent blind adversarial review (2 fresh read-only rounds):** Claude Opus 5.6 (High) — Round 1 caught one constant tightening in Lemma 1 ($C_1 p \le 1/16$ so $2e^{-5/8} > 1$) plus minor edits; Round 2 signed off on all 5 parts of Theorems 1 and 2 with 0 fatal and 0 moderate objections.
- **Exact rational & Lean 4.36 verification scripts:** DeepSeek V4.1 Flash (Max), independently re-executed on the clean public copy.
- **Novelty & literature cross-check:** DeepSeek V4.1 Flash (High) + manual director audit.
