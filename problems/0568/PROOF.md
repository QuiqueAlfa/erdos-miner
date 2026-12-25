# Uniform Sub-3/2 Ramsey Bounds under the Quadratic Clique Test (Erdős Problem #568) and Uniform $K_k$-Supersaturation for $r$-Degenerate $k$-Partite Graphs

**Author:** QuiqueAlfa (AI-assisted research; see `README.md` for full tool disclosure)  
**Target Problem:** Erdős Problem #568 (*Ramsey size linearity* [EFRS93]: if $R(G, T_n) = O_G(n)$ for every $n$-vertex tree $T_n$ and $R(G, K_n) = O_G(n^2)$, does it follow that $R(G, H) = O_G(m)$ for every graph $H$ with $m$ edges and no isolated vertices? By Chvátal's theorem, $R(G, T_n) \le R(K_{v(G)}, T_n) = (v(G) - 1)(n - 1) + 1$, so the tree condition holds automatically for every fixed graph $G$.)  
**Scope:** Partial progress strictly surpassing the $m^{3/2} \ln m$ threshold uniformly across all graphs $G$ satisfying the exact quadratic hypothesis $R(G, K_n) = O_G(n^2)$, together with a standalone extremal theorem on $\operatorname{ex}(n, K_k, G)$ for $k$-partite $r$-degenerate graphs. This document does **not** claim to resolve the full linearity conjecture of Erdős #568.

---

## 1. Main Theorems

All graphs are finite and simple. For a graph $F$, let $v(F) = |V(F)|$, $e(F) = |E(F)|$, $\Delta(F)$ be its maximum degree, $\delta(F)$ its minimum degree, $\alpha(F)$ its independence number, $\chi(F)$ its chromatic number, and $K_k(F)$ the number of unordered copies of the complete graph $K_k$ in $F$. For graphs $G, H$, the Ramsey number $R(G, H)$ is the least positive integer $N$ such that every $G$-free graph $F$ on $N$ vertices contains $H$ as a subgraph of its complement $\overline{F}$. The generalized Turán number is $\operatorname{ex}(N, K_k, G) := \max\{K_k(F) : v(F) = N,\; F \text{ is } G\text{-free}\}$, and $\operatorname{ex}(N, G) := \operatorname{ex}(N, K_2, G)$ is the ordinary Turán number. A graph $G$ is **$r$-degenerate** if every nonempty subgraph $J \subseteq G$ satisfies $\delta(J) \le r$ (equivalently, $V(G)$ admits an ordering $v_1, \dots, v_h$ in which each $v_i$ has at most $r$ neighbors in $\{v_1, \dots, v_{i-1}\}$).

### Theorem 1 (Uniform Sub-$3/2$ Ramsey Bound under the Exact Quadratic Clique Test)
There exists an explicit absolute constant $\delta_0 > 0$ (independent of $G$) such that for every fixed graph $G$ satisfying $R(G, K_n) = O_G(n^2)$ as $n \to \infty$, and every graph $H$ with $m \ge 1$ edges and no isolated vertices,
$$R(G, H) = O_G\!\left(m^{\frac{3}{2} - \delta_0}\right).$$
Specifically, if $R(G, K_n) \le A n^2$ for all $n \ge 1$ (with $A \ge 1$) and $h = v(G)$, then $G$ is $3$-degenerate and $4$-colorable ($\chi(G) \le 4$), and we obtain the following explicit bounds by chromatic number:
1. **Bipartite $G$ ($\chi(G) \le 2$):**
   $$R(G, H) = O\!\left(A^{36/25} h^{2/25} m^{36/25} \bigl(\ln(6 e \sqrt{A}\, m)\bigr)^{24/25}\right) = O_G\!\left(m^{1.44} (\ln m)^{0.96}\right).$$
   In particular, every $\delta < \frac{3}{50} = 0.06$ works for all bipartite $G$ satisfying $R(G, K_n) = O_G(n^2)$.
2. **$3$-colorable $G$ ($\chi(G) \le 3$):**
   $$R(G, H) = O_G\!\left(m^{\frac{3}{2} - \delta_3}\right) \qquad \text{with } \delta_3 = 10^{-9}.$$
3. **General $G$ ($\chi(G) \le 4$):**
   $$R(G, H) = O_G\!\left(m^{\frac{3}{2} - \delta_0}\right) \qquad \text{with } \delta_0 = 3 \times 10^{-20}.$$

### Theorem 2 (Uniform $K_k$-Supersaturation for $k$-Partite $r$-Degenerate Graphs)
For all integers $k \ge 2$ and $r \ge 1$, there exist explicit positive constants $\beta(k, r) > 0$ and (for $k \ge 3$) $\tau(k, r) > 0$, depending **only** on $k$ and $r$ (and completely independent of $h = v(G)$), such that for every $k$-partite $r$-degenerate graph $G$ on $h$ vertices:
1. **(Generalized Turán bound):** For all $N \ge 1$,
   $$\operatorname{ex}(N, K_k, G) = O_{k, r, h}\!\left(N^{k - \beta(k, r)}\right).$$
2. **(Bounded-degree $K_k$-count, $k \ge 3$):** Every $G$-free graph $F$ on $n$ vertices with $\Delta(F) \le d$ ($d \ge 1$) satisfies
   $$K_k(F) = O_{k, r, h}\!\left(n d^{k - 1 - \tau(k, r)}\right), \qquad \tau(k, r) = \frac{(k - 2)\,\beta(k, r)}{4k - 4 - 2\beta(k, r)}.$$
In particular, for $r = 3$, one may take
$$\beta(3, 3) = \frac{1}{15\,189\,200}, \quad \tau(3, 3) = \frac{1}{121\,513\,598}, \qquad \beta(4, 3) = \frac{1}{122\,447\,788\,131\,240\,000}, \quad \tau(4, 3) = \frac{1}{734\,686\,728\,787\,439\,999}.$$

*(Remark on Theorem 2 vs. prior literature and hypergraphs.)* For $k = 2$, Theorem 2 recovers a qualitative form of the Alon–Krivelevich–Sudakov theorem [AKS03, Theorem 3.5] ($\operatorname{ex}(N, G) \le h^{1/(2r)} N^{2 - 1/(4r)}$); for bipartite $G$ and general $k$, an $h$-independent saving also follows by combining [AKS03] with Gerbner–Palmer [GP19, Corollary 8]; for fixed $k$-partite $G$ with $h$-dependent exponent $\varepsilon(G)$, see Alon–Shikhelman [AS16, Proposition 2.1]; and for complete $k$-partite $G = K_{s_1,\dots,s_k}$, see Balogh–Jiang–Luo [BJL24, Theorem 1]. For $k \ge 3$, it is known that the naive uniform analogue for $k$-uniform hypergraphs fails even for $1$-degenerate $k$-partite $k$-graphs [FSSTZ24, Cor. 3.5]; Theorem 2 shows that for $2$-graphs counted by $K_k$'s, an $h$-independent exponent saving $\beta(k, r) > 0$ holds for all (including non-bipartite) $k$-partite $r$-degenerate graphs $G$, together with its bounded-degree localization.

---

## 2. Structural Consequence of the Quadratic Clique Test (Spencer's Bound)

### Lemma 1 (Density, $3$-Degeneracy, and $4$-Colorability)
Let $G$ be a graph such that $R(G, K_n) \le A n^2$ for all integers $n \ge 1$ (for some $A \ge 1$). Then every subgraph $J \subseteq G$ with $v(J) \ge 3$ satisfies
$$e(J) \le 2 v(J) - 3.$$
Consequently, $G$ is $3$-degenerate and $\chi(G) \le 4$.

#### Proof
Suppose for contradiction that $G$ contains a subgraph $J$ with $v(J) \ge 3$ and $e(J) \ge 2 v(J) - 2$. Let
$$m_2(J) := \max\left\{\frac{e(J_0) - 1}{v(J_0) - 2} : J_0 \subseteq J,\; v(J_0) \ge 3\right\} \ge \frac{2 v(J) - 3}{v(J) - 2} = 2 + \frac{1}{v(J) - 2} > 2.$$
Choose a subgraph $J_0 \subseteq J$ with $v_0 = v(J_0) \ge 3$ and $e_0 = e(J_0)$ achieving $m_2(J_0) = m_2(J) > 2$. Note that $e_0 - 1 = m_2(J_0)(v_0 - 2) > 2(v_0 - 2) \ge 2$, so $e_0 \ge 4$.

We recall Spencer's lower bound [Spe77] via the asymmetric Lovász Local Lemma (proved here for completeness). Let $\gamma := \frac{v_0 - 2}{e_0 - 1} = \frac{1}{m_2(J_0)} < \frac{1}{2}$. For large $N$, consider the Erdős–Rényi random graph $G(N, p)$ with $p := c N^{-\gamma}$, where $c \in (0, 1)$ is a small constant depending only on $v_0$ chosen below. Let:
- For each copy $K$ of $J_0$ in $K_N$, let $\mathcal{A}_K$ be the event $K \subseteq G(N, p)$, with $\Pr(\mathcal{A}_K) = p^{e_0}$.
- For each $n$-subset $T \in \binom{[N]}{n}$, let $\mathcal{B}_T$ be the event that $T$ is an independent set in $G(N, p)$, with $\Pr(\mathcal{B}_T) = (1 - p)^{\binom{n}{2}} \le \exp(-p \binom{n}{2})$.

Define the dependency graph where two events are adjacent iff their edge sets intersect in at least one edge. Set weights $x := 2 p^{e_0}$ for every $\mathcal{A}_K$ and $y := \frac{1}{4 \binom{N}{n}}$ for every $\mathcal{B}_T$. For $N$ sufficiently large, $x, y \in (0, 1/4)$, so $1 - z \ge e^{-2z}$ holds for $z \in \{x, y\}$.
- **Check for $\mathcal{A}_K$:** Every copy $K'$ sharing at least one edge with $K$ intersects $K$ in a subgraph $L \subseteq J_0$ with $e(L) \ge 1$ (so $v(L) \ge 2$). By maximality of $J_0$:
  - If $v(L) = 2$ (so $e(L) = 1$), then $(v_0 - v(L)) - \gamma(e_0 - e(L)) = (v_0 - 2) - \gamma(e_0 - 1) = 0$.
  - If $v(L) \ge 3$, then $\frac{e(L) - 1}{v(L) - 2} \le \frac{e_0 - 1}{v_0 - 2} = \frac{1}{\gamma}$, which rearranges to $(v_0 - v(L)) - \gamma(e_0 - e(L)) \le 0$.
  Hence for every nonempty $L \subseteq J_0$, the number of copies $K'$ intersecting $K$ in a copy of $L$ is at most $C_L N^{v_0 - v(L)}$ (with $C_L \le \binom{v_0}{v(L)} v_0!$), so
  $$\sum_{K' \sim K} x \le \sum_{\substack{L \subseteq J_0 \\ e(L) \ge 1}} C_L N^{v_0 - v(L)} \cdot 2 p^{e_0} = 2 \sum_{\substack{L \subseteq J_0 \\ e(L) \ge 1}} C_L c^{e_0 - e(L)} N^{(v_0 - v(L)) - \gamma(e_0 - e(L))} p^{e(L)} \le C_1 p$$
  for a constant $C_1$ depending only on $v_0$. Also $\sum_{T \sim K} y \le \binom{N}{n} y = \frac{1}{4}$. Thus for large $N$ (so $C_1 p \le \frac{1}{16}$),
  $$x \prod_{K' \sim K} (1 - x) \prod_{T \sim K} (1 - y) \ge 2 p^{e_0} \exp\!\left(-2 C_1 p - \frac{1}{2}\right) \ge 2 e^{-5/8} p^{e_0} > p^{e_0} = \Pr(\mathcal{A}_K),$$
  since $e^{5/8} < 1.87 < 2$.
- **Check for $\mathcal{B}_T$:** The number of copies $K$ sharing an edge with $T$ is at most $\binom{n}{2} \cdot e_0 \cdot v_0! N^{v_0 - 2} = C_2 n^2 N^{v_0 - 2}$ (with $C_2$ depending only on $v_0$). Hence
  $$\sum_{K \sim T} x \le C_2 n^2 N^{v_0 - 2} \cdot 2 p^{e_0} = 2 C_2 c^{e_0 - 1} n^2 p.$$
  Choose $c \in (0, 1)$ small enough that $4 C_2 c^{e_0 - 1} \le \frac{1}{8}$ (possible since $e_0 \ge 4$). Also $\sum_{T' \sim T} y \le \binom{N}{n} y = \frac{1}{4}$. Therefore
  $$y \prod_{K \sim T} (1 - x) \prod_{T' \sim T} (1 - y) \ge \frac{1}{4 N^n} \exp\!\left(-\frac{1}{8} n^2 p - \frac{1}{2}\right).$$
  Taking $n := \lceil \frac{5 \ln N}{p} \rceil = \lceil \frac{5}{c} N^{\gamma} \ln N \rceil$, for all large $N$ we have $\binom{n}{2} \ge \frac{3}{8} n^2$ and $p \binom{n}{2} \ge \frac{3}{8} n^2 p = \frac{1}{8} n^2 p + \frac{1}{4} n^2 p \ge \frac{1}{8} n^2 p + \frac{5}{4} n \ln N > \frac{1}{8} n^2 p + n \ln N + \ln 4 + \frac{1}{2}$, so $\Pr(\mathcal{B}_T) \le y \prod (1 - x)\prod (1 - y)$.

By the asymmetric Lovász Local Lemma, for all sufficiently large $N$ there exists a $J_0$-free (hence $G$-free) graph on $N$ vertices with independence number $< n$. Thus $R(G, K_n) > N$. Since $n = \Theta_{J_0}(N^{\gamma} \ln N)$ with $\gamma = \frac{1}{m_2(J_0)} < \frac{1}{2}$, we get
$$R(G, K_n) = \Omega_{J_0}\!\left(\left(\frac{n}{\ln n}\right)^{m_2(J_0)}\right) \gg A n^2$$
as $n \to \infty$ (because $m_2(J_0) > 2$), contradicting $R(G, K_n) \le A n^2$.

Hence $e(J) \le 2 v(J) - 3$ for every subgraph $J \subseteq G$ with $v(J) \ge 3$. For any nonempty subgraph $J \subseteq G$, if $v(J) \le 3$ then $\delta(J) \le v(J) - 1 \le 2 \le 3$, and if $v(J) \ge 3$ then $\sum_{u \in V(J)} \deg_J(u) = 2 e(J) \le 4 v(J) - 6 < 4 v(J)$, so $\delta(J) \le 3$. Thus $G$ is $3$-degenerate. Coloring $V(G)$ greedily in a $3$-degenerate ordering uses at most $3 + 1 = 4$ colors, so $\chi(G) \le 4$. $\square$

---

## 3. Uniform $K_k$-Supersaturation for $k$-Partite $r$-Degenerate Graphs (Proof of Theorem 2)

For a graph $F$ and a nonempty vertex subset $Q \subseteq V(F)$, let $N_F(Q) := \bigcap_{u \in Q} N_F(u)$ be the common neighborhood of $Q$ in $F$, and for $Y \subseteq V(F)$ set $N_Y(Q) := N_F(Q) \cap Y$.

### Lemma 2 (Iterated $k$-Partite Common-Neighborhood Substructure, $\mathcal{L}(k)$)
Let $k \ge 2$ and $q \ge 1$ be integers, and let $a \ge 1$ be an integer, setting $\varepsilon := 2^{-a} \in (0, 1/2]$. Define $\beta(k, q, a) \in (0, 1)$ recursively as follows:
- **Base case ($k = 2$):**
  $$s := 2^{a + 1} q + 1, \qquad q_1 := q + s, \qquad t := 2^a q_1 + 1, \qquad \beta(2, q, a) := \frac{1}{2^{a + 1} t}.$$
- **Inductive step ($k \ge 3$):** Define $R_{k-1} := q$, and for $m = k - 1, k - 2, \dots, 1$ recursively set
  $$s_m := 2^{a + 1} R_m + 1, \qquad R_{m - 1} := R_m + s_m.$$
  Set $q_1 := R_0$, $t := 2^{a + 1} q_1 + 1$, and
  $$\beta(k, q, a) := \min\!\left(\frac{\varepsilon}{2},\; \frac{\beta(k - 1, q_1, a + 1)}{2 t}\right).$$

Then there exists $n_0 = n_0(k, q, a)$ such that for every integer $n \ge n_0$ and every $k$-partite graph $F$ on $(X_1, \dots, X_k)$ with $|X_1| = \dots = |X_k| = n$ and at least $n^{k - \beta(k, q, a)}$ copies of $K_k$, there exist subsets $U_i \subseteq X_i$ ($i = 1, \dots, k$) such that:
1. $|U_i| \ge n^{1 - \varepsilon}$ for every $i \in \{1, \dots, k\}$, and
2. for every $i \in \{1, \dots, k\}$ and every nonempty subset $Q \subseteq \bigcup_{j \ne i} U_j$ with $1 \le |Q| \le q$,
   $$|N_F(Q) \cap U_i| \ge n^{1 - \varepsilon}.$$

#### Proof
We proceed by induction on $k \ge 2$.

**Base case ($k = 2$).** Let $F$ be a bipartite graph on $(X_1, X_2)$ with $|X_1| = |X_2| = n$ and $e(F) \ge n^{2 - \beta}$, where $\beta = \beta(2, q, a) = \frac{\varepsilon}{2 t}$ (so $\beta t = \frac{\varepsilon}{2}$).

*Step 1 (Building $U_1 \subseteq X_1$).* Pick an ordered tuple $Z = (z_1, \dots, z_t) \in X_2^t$ uniformly at random (with replacement), and let $A_0 := N_{X_1}(\{z_1, \dots, z_t\})$. For each $x \in X_1$, $\Pr[x \in A_0] = (\deg_F(x)/n)^t$. By linearity of expectation and Jensen's inequality (since $u \mapsto u^t$ is convex on $[0, \infty)$),
$$\mathbb{E}[|A_0|] = \sum_{x \in X_1} \left(\frac{\deg_F(x)}{n}\right)^t \ge n \left(\frac{1}{n} \sum_{x \in X_1} \frac{\deg_F(x)}{n}\right)^t = n \left(\frac{e(F)}{n^2}\right)^t \ge n^{1 - \beta t} = n^{1 - \varepsilon / 2}.$$
Call a subset $Q \subseteq X_1$ with $1 \le |Q| \le q_1$ **bad** if $|N_{X_2}(Q)| < n^{1 - \varepsilon}$. For each bad $Q$, $Q \subseteq A_0$ holds if and only if $z_1, \dots, z_t \in N_{X_2}(Q)$, so $\Pr[Q \subseteq A_0] = (|N_{X_2}(Q)|/n)^t < n^{-\varepsilon t}$. Letting $B(A_0)$ be the number of bad subsets contained in $A_0$, since there are at most $\sum_{j=1}^{q_1} \binom{n}{j} \le q_1 n^{q_1}$ subsets $Q \subseteq X_1$ of size $1 \le |Q| \le q_1$, we have
$$\mathbb{E}[B(A_0)] \le q_1 n^{q_1 - \varepsilon t} = q_1 n^{q_1 - (q_1 + \varepsilon)} = q_1 n^{-\varepsilon}.$$
Therefore $\mathbb{E}[|A_0| - B(A_0)] \ge n^{1 - \varepsilon / 2} - q_1 n^{-\varepsilon} \ge \frac{1}{2} n^{1 - \varepsilon / 2}$ for all $n \ge n_1(q, a)$. Choose a realization of $Z$ with $|A_0| - B(A_0) \ge \frac{1}{2} n^{1 - \varepsilon / 2}$, and form $U_1 \subseteq A_0$ by deleting one vertex from each bad subset $Q \subseteq A_0$. Then $|U_1| \ge \frac{1}{2} n^{1 - \varepsilon / 2}$, and every nonempty $Q \subseteq U_1$ with $|Q| \le q_1 = q + s$ satisfies $|N_{X_2}(Q)| \ge n^{1 - \varepsilon}$.

*Step 2 (Seeding $U_2' \subseteq X_2$).* Pick an ordered tuple $W = (w_1, \dots, w_s) \in U_1^s$ uniformly at random (with replacement), and let $W_{\mathrm{set}} := \{w_1, \dots, w_s\} \subseteq U_1$ (note $1 \le |W_{\mathrm{set}}| \le s$). Set $U_1' := U_1 \setminus W_{\mathrm{set}}$ and $U_2' := N_{X_2}(W_{\mathrm{set}})$. Call a subset $R \subseteq X_2$ with $1 \le |R| \le q$ **bad** if $|N_F(R) \cap U_1| < n^{1 - \varepsilon} + s$. For any such $R$, $R \subseteq U_2'$ holds iff $w_1, \dots, w_s \in N_F(R) \cap U_1$, so for $n$ large enough that $n^{1 - \varepsilon} + s \le 2 n^{1 - \varepsilon}$,
$$\Pr[R \subseteq U_2'] = \left(\frac{|N_F(R) \cap U_1|}{|U_1|}\right)^s < \left(\frac{2 n^{1 - \varepsilon}}{\frac{1}{2} n^{1 - \varepsilon / 2}}\right)^s = 4^s n^{-\frac{\varepsilon}{2} s}.$$
Since there are at most $q n^q$ subsets $R \subseteq X_2$ with $1 \le |R| \le q$, the expected number of bad subsets in $U_2'$ is at most
$$q 4^s n^{q - \frac{\varepsilon}{2} s} = q 4^s n^{q - (q + \frac{\varepsilon}{2})} = q 4^s n^{-\varepsilon / 2} < 1$$
for all $n \ge n_0(2, q, a)$. Hence there exists $W \in U_1^s$ for which $U_2'$ contains **no** bad subset $R$. For this choice:
- $|U_1'| \ge \frac{1}{2} n^{1 - \varepsilon / 2} - s \ge n^{1 - \varepsilon}$ (for $n \ge n_0$, since $\varepsilon / 2 < \varepsilon$).
- $|U_2'| = |N_{X_2}(W_{\mathrm{set}})| \ge n^{1 - \varepsilon}$ (since $1 \le |W_{\mathrm{set}}| \le s \le q_1$).
- For every $Q \subseteq U_1'$ with $1 \le |Q| \le q$: $Q \cup W_{\mathrm{set}} \subseteq U_1$ satisfies $1 \le |Q \cup W_{\mathrm{set}}| \le q + s = q_1$, so $|N_F(Q) \cap U_2'| = |N_{X_2}(Q \cup W_{\mathrm{set}})| \ge n^{1 - \varepsilon}$.
- For every $R \subseteq U_2'$ with $1 \le |R| \le q$: since $R$ is not bad, $|N_F(R) \cap U_1| \ge n^{1 - \varepsilon} + s$, so $|N_F(R) \cap U_1'| \ge |N_F(R) \cap U_1| - |W_{\mathrm{set}}| \ge n^{1 - \varepsilon}$.

This completes the base case $k = 2$.

---

**Inductive step ($k - 1 \to k$, for $k \ge 3$).** Assume the lemma holds for $k - 1$. Let $\varepsilon = 2^{-a}$, $\varepsilon' := 2^{-(a+1)} = \frac{\varepsilon}{2}$, $\beta_{k-1} := \beta(k - 1, q_1, a + 1)$, and $\beta := \beta(k, q, a) = \min(\frac{\varepsilon}{2}, \frac{\beta_{k-1}}{2 t})$. Let $F$ be a $k$-partite graph on $(X_1, \dots, X_k)$ with $|X_i| = n$ and $K_k(F) \ge n^{k - \beta}$.

*Step 1 (Projecting out $X_k$).* Pick $Z = (z_1, \dots, z_t) \in X_k^t$ uniformly at random (with replacement), and let $A_j := N_{X_j}(\{z_1, \dots, z_t\})$ for $j = 1, \dots, k - 1$. For each $(k - 1)$-tuple $e = (x_1, \dots, x_{k-1}) \in X_1 \times \dots \times X_{k-1}$, define $d_k(e) := |N_{X_k}(\{x_1, \dots, x_{k-1}\})|$ if $e$ spans a $K_{k-1}$ in $F$, and $d_k(e) := 0$ otherwise. Then $\sum_e d_k(e) = K_k(F) \ge n^{k - \beta}$. Let $K_{k-1}(A_1, \dots, A_{k-1})$ be the number of $K_{k-1}$'s in $F[A_1 \cup \dots \cup A_{k-1}]$ with one vertex in each $A_j$. By Jensen's inequality,
$$\mathbb{E}[K_{k-1}(A_1, \dots, A_{k-1})] = \sum_e \left(\frac{d_k(e)}{n}\right)^t \ge n^{k - 1} \left(\frac{\sum_e d_k(e)}{n \cdot n^{k - 1}}\right)^t \ge n^{k - 1 - \beta t}.$$
Call a subset $Q \subseteq \bigcup_{j=1}^{k-1} X_j$ with $1 \le |Q| \le q_1$ **bad-$k$** if $|N_{X_k}(Q)| < n^{1 - \varepsilon}$. There are at most $\sum_{r=1}^{q_1} \binom{(k-1)n}{r} \le q_1 ((k - 1) n)^{q_1}$ such subsets, and each satisfies $\Pr[Q \subseteq \bigcup_{j=1}^{k-1} A_j] = (|N_{X_k}(Q)|/n)^t < n^{-\varepsilon t}$. Let $B$ be the number of bad-$k$ subsets contained in $\bigcup_{j=1}^{k-1} A_j$. Deleting one vertex from each bad-$k$ subset removes at most $n^{k - 2}$ copies of $K_{k-1}$ per bad-$k$ subset. Since $\beta \le \frac{\varepsilon}{2}$ and $t = \frac{2 q_1}{\varepsilon} + 1$, we have
$$(k - 1 - \beta t) - (k - 2 + q_1 - \varepsilon t) = 1 - q_1 + (\varepsilon - \beta) t \ge 1 - q_1 + \frac{\varepsilon}{2} t = 1 + \frac{\varepsilon}{2} > 0.$$
Hence for $n$ sufficiently large,
$$\mathbb{E}\!\left[K_{k-1}(A_1, \dots, A_{k-1}) - n^{k - 2} B\right] \ge n^{k - 1 - \beta t} - q_1 (k - 1)^{q_1} n^{k - 2 + q_1 - \varepsilon t} \ge \frac{1}{2} n^{k - 1 - \beta t}.$$
Moreover, since $\beta t \le \frac{1}{2} \beta_{k-1}$, for $n$ sufficiently large we have $\frac{1}{2} n^{k - 1 - \beta t} \ge n^{k - 1 - \beta_{k-1}}$. Fix a realization of $Z$ achieving at least this bound, and delete one vertex from each bad-$k$ subset to obtain $A_j' \subseteq A_j \subseteq X_j$ ($j = 1, \dots, k - 1$) such that:
- $K_{k-1}(A_1', \dots, A_{k-1}') \ge n^{k - 1 - \beta_{k-1}}$, and
- every nonempty $Q \subseteq \bigcup_{j=1}^{k-1} A_j'$ with $|Q| \le q_1$ satisfies $|N_{X_k}(Q)| \ge n^{1 - \varepsilon}$.

*Step 2 (Applying the induction hypothesis $\mathcal{L}(k - 1)$).* Define a $(k - 1)$-partite graph $F'$ on $(X_1, \dots, X_{k-1})$ whose edges are precisely the edges of $F$ with both endpoints in $\bigcup_{j=1}^{k-1} A_j'$ (so vertices outside $\bigcup_{j=1}^{k-1} A_j'$ are isolated in $F'$). Then $K_{k-1}(F') = K_{k-1}(A_1', \dots, A_{k-1}') \ge n^{k - 1 - \beta_{k-1}}$. For $n \ge n_0(k - 1, q_1, a + 1)$, the induction hypothesis $\mathcal{L}(k - 1)$ yields subsets $B_j \subseteq X_j$ ($j = 1, \dots, k - 1$) such that $|B_j| \ge n^{1 - \varepsilon'}$ and every nonempty $Q \subseteq \bigcup_{r \in [k-1] \setminus \{j\}} B_r$ with $|Q| \le q_1$ satisfies $|N_{F'}(Q) \cap B_j| \ge n^{1 - \varepsilon'}$. Note that every $B_j$ must be contained in $A_j'$: if some $x \in B_j \setminus A_j'$ existed, then $x$ would be isolated in $F'$, so $Q = \{x\}$ (which has $|Q| = 1 \le q_1$) would satisfy $|N_{F'}(Q) \cap B_{j'}| = 0 < n^{1 - \varepsilon'}$ for any $j' \in [k - 1] \setminus \{j\}$, a contradiction. Since $E(F') \subseteq E(F)$, the same common-neighborhood bounds hold in $F$.

*Step 3 ($k - 1$ sequential seeding rounds).* Initialize
$$U_1^{(0)} := B_1, \quad \dots, \quad U_{k-1}^{(0)} := B_{k-1}, \quad U_k^{(0)} := X_k.$$
We construct $U_1^{(m)}, \dots, U_k^{(m)}$ inductively for $m = 0, 1, \dots, k - 1$ maintaining the following three invariants at the end of round $m$:
- **(Inv-A, target $k$):** $|U_k^{(m)}| \ge n^{1 - \varepsilon}$, and for every nonempty $Q \subseteq \bigcup_{j=1}^{k-1} U_j^{(m)}$ with $|Q| \le R_m$, $|N_F(Q) \cap U_k^{(m)}| \ge n^{1 - \varepsilon}$.
- **(Inv-B, already-seeded targets $i \in \{1, \dots, m\}$):** $|U_i^{(m)}| \ge n^{1 - \varepsilon}$, and for every nonempty $Q \subseteq \bigcup_{j \in [k] \setminus \{i\}} U_j^{(m)}$ with $|Q| \le R_m$, $|N_F(Q) \cap U_i^{(m)}| \ge n^{1 - \varepsilon}$.
- **(Inv-C, unseeded targets $i \in \{m + 1, \dots, k - 1\}$):** $|U_i^{(m)}| \ge n^{1 - \varepsilon'}$, and for every nonempty $Q \subseteq \bigcup_{j \in [k-1] \setminus \{i\}} U_j^{(m)}$ with $|Q| \le R_m$, $|N_F(Q) \cap U_i^{(m)}| \ge n^{1 - \varepsilon'}$.

At $m = 0$, $R_0 = q_1$; **(Inv-A)** holds because $U_j^{(0)} = B_j \subseteq A_j'$ ($j \le k - 1$) and $|X_k| = n \ge n^{1 - \varepsilon}$, **(Inv-B)** is vacuous, and **(Inv-C)** holds by Step 2.

Now fix $m \in \{1, \dots, k - 1\}$ and assume **(Inv-A, B, C)** hold at round $m - 1$. In particular, by **(Inv-C)** at round $m - 1$, we have $|U_m^{(m-1)}| \ge n^{1 - \varepsilon'}$. Pick an ordered tuple $W_m = (w_1, \dots, w_{s_m}) \in (U_m^{(m-1)})^{s_m}$ uniformly at random (with replacement), set $W_{m, \mathrm{set}} := \{w_1, \dots, w_{s_m}\}$ (note $1 \le |W_{m, \mathrm{set}}| \le s_m$), and define
$$U_m^{(m)} := U_m^{(m-1)} \setminus W_{m, \mathrm{set}}, \qquad U_j^{(m)} := N_{U_j^{(m-1)}}(W_{m, \mathrm{set}}) \quad \text{for all } j \in [k] \setminus \{m\}.$$
Call a subset $Q \subseteq \bigcup_{j \in [k] \setminus \{m\}} U_j^{(m-1)}$ with $1 \le |Q| \le R_m$ **bad at round $m$** if $|N_F(Q) \cap U_m^{(m-1)}| < n^{1 - \varepsilon} + s_m$. Since $U_j^{(m)} = N_{U_j^{(m-1)}}(W_{m, \mathrm{set}})$ for every $j \ne m$, the event $Q \subseteq \bigcup_{j \ne m} U_j^{(m)}$ occurs if and only if $w_1, \dots, w_{s_m} \in N_F(Q) \cap U_m^{(m-1)}$. For $n$ large enough that $n^{1 - \varepsilon} + s_m \le 2 n^{1 - \varepsilon}$,
$$\Pr\!\left[Q \subseteq \bigcup_{j \ne m} U_j^{(m)}\right] = \left(\frac{|N_F(Q) \cap U_m^{(m-1)}|}{|U_m^{(m-1)}|}\right)^{s_m} < \left(\frac{2 n^{1 - \varepsilon}}{n^{1 - \varepsilon'}}\right)^{s_m} = 2^{s_m} n^{-\frac{\varepsilon}{2} s_m}.$$
There are at most $\sum_{r=1}^{R_m} \binom{(k - 1)n}{r} \le R_m ((k - 1) n)^{R_m}$ subsets $Q$ of size $1 \le |Q| \le R_m$, so the expected number of bad subsets surviving in $\bigcup_{j \ne m} U_j^{(m)}$ is at most
$$R_m (k - 1)^{R_m} 2^{s_m} n^{R_m - \frac{\varepsilon}{2} s_m} = R_m (k - 1)^{R_m} 2^{s_m} n^{-\varepsilon / 2} < 1$$
for all $n$ sufficiently large (since $s_m = 2^{a+1} R_m + 1 = \frac{2 R_m}{\varepsilon} + 1$). Fix a choice of $W_m$ for which **no** bad subset survives. We verify all three invariants at round $m$:
- **(Inv-A):** For any nonempty $Q \subseteq \bigcup_{j=1}^{k-1} U_j^{(m)}$ with $|Q| \le R_m$, we have $Q \cup W_{m, \mathrm{set}} \subseteq \bigcup_{j=1}^{k-1} U_j^{(m-1)}$ with $1 \le |Q \cup W_{m, \mathrm{set}}| \le R_m + s_m = R_{m-1}$, so $|N_F(Q) \cap U_k^{(m)}| = |N_F(Q \cup W_{m, \mathrm{set}}) \cap U_k^{(m-1)}| \ge n^{1 - \varepsilon}$ by **(Inv-A)** at round $m - 1$. Likewise $|U_k^{(m)}| = |N_F(W_{m, \mathrm{set}}) \cap U_k^{(m-1)}| \ge n^{1 - \varepsilon}$ since $1 \le |W_{m, \mathrm{set}}| \le s_m \le R_{m-1}$.
- **(Inv-B) for $i < m$:** Since $m \ne i$, $U_i^{(m)} = N_{U_i^{(m-1)}}(W_{m, \mathrm{set}})$ and $W_{m, \mathrm{set}} \subseteq U_m^{(m-1)} \subseteq \bigcup_{j \ne i} U_j^{(m-1)}$. For any nonempty $Q \subseteq \bigcup_{j \ne i} U_j^{(m)}$ with $|Q| \le R_m$, we have $Q \cup W_{m, \mathrm{set}} \subseteq \bigcup_{j \ne i} U_j^{(m-1)}$ and $1 \le |Q \cup W_{m, \mathrm{set}}| \le R_{m-1}$, so $|N_F(Q) \cap U_i^{(m)}| = |N_F(Q \cup W_{m, \mathrm{set}}) \cap U_i^{(m-1)}| \ge n^{1 - \varepsilon}$ by **(Inv-B)** at round $m - 1$; similarly $|U_i^{(m)}| = |N_F(W_{m, \mathrm{set}}) \cap U_i^{(m-1)}| \ge n^{1 - \varepsilon}$.
- **(Inv-B) for $i = m$:** $|U_m^{(m)}| = |U_m^{(m-1)} \setminus W_{m, \mathrm{set}}| \ge n^{1 - \varepsilon'} - s_m \ge n^{1 - \varepsilon}$ (for large $n$, since $\varepsilon' = \varepsilon/2 < \varepsilon$). For any nonempty $Q \subseteq \bigcup_{j \ne m} U_j^{(m)}$ with $|Q| \le R_m$, because no bad subset survived, $|N_F(Q) \cap U_m^{(m-1)}| \ge n^{1 - \varepsilon} + s_m$, hence $|N_F(Q) \cap U_m^{(m)}| \ge |N_F(Q) \cap U_m^{(m-1)}| - |W_{m, \mathrm{set}}| \ge n^{1 - \varepsilon}$.
- **(Inv-C) for $i \in \{m + 1, \dots, k - 1\}$:** Since $m \in [k - 1] \setminus \{i\}$, $W_{m, \mathrm{set}} \subseteq U_m^{(m-1)} \subseteq \bigcup_{j \in [k-1] \setminus \{i\}} U_j^{(m-1)}$. For any nonempty $Q \subseteq \bigcup_{j \in [k-1] \setminus \{i\}} U_j^{(m)}$ with $|Q| \le R_m$, we have $Q \cup W_{m, \mathrm{set}} \subseteq \bigcup_{j \in [k-1] \setminus \{i\}} U_j^{(m-1)}$ with size $\le R_{m-1}$, so $|N_F(Q) \cap U_i^{(m)}| = |N_F(Q \cup W_{m, \mathrm{set}}) \cap U_i^{(m-1)}| \ge n^{1 - \varepsilon'}$ by **(Inv-C)** at round $m - 1$; likewise $|U_i^{(m)}| = |N_F(W_{m, \mathrm{set}}) \cap U_i^{(m-1)}| \ge n^{1 - \varepsilon'}$.

At the end of round $m = k - 1$, $R_{k-1} = q$, and **(Inv-A)** together with **(Inv-B)** for $i = 1, \dots, k - 1$ give precisely conclusions (1) and (2) for $U_i := U_i^{(k-1)}$. $\square$

---

### Lemma 3 (Bounded-Degree $K_k$-Localization and Proof of Theorem 2)
Let $k \ge 3$ be an integer, and let $G$ be a fixed graph such that $\operatorname{ex}(N, K_k, G) \le C N^{k - \beta}$ for all integers $N \ge 1$ (with $C \ge 1$ and $\beta \in (0, 1)$). Then every $G$-free graph $F$ on $n$ vertices with $\Delta(F) \le d$ ($d \ge 1$) satisfies
$$K_k(F) \le C' n d^{k - 1 - \tau}, \qquad \tau := \frac{(k - 2)\,\beta}{4k - 4 - 2\beta},$$
where $C' > 0$ depends only on $k, C, \beta$.

#### Proof of Lemma 3
Write $K_k(F) = \delta n d^{k - 1}$. If $\delta = 0$ there is nothing to prove. Since every vertex of $F$ lies in at most $\binom{d}{k - 1} \le d^{k - 1}$ copies of $K_k$, we have $k K_k(F) \le n d^{k - 1}$, so $0 < \delta \le \frac{1}{k} < 1$. Similarly, the number of unordered $(k - 1)$-cliques in $F$ is $K_{k-1}(F) \le \frac{n d^{k - 2}}{k - 1} \le n d^{k - 2}$.

Let $\mathcal{H}$ be the family of all unordered $K_k$'s in $F$, so $|\mathcal{H}| = \delta n d^{k - 1}$. Iteratively delete from $\mathcal{H}$ all $K_k$'s containing any $(k - 1)$-clique $T$ that currently lies in at least $1$ and strictly fewer than $\frac{\delta}{2} d$ members of $\mathcal{H}$. Each $(k - 1)$-clique $T$ triggers this step at most once, deleting fewer than $\frac{\delta}{2} d$ members of $\mathcal{H}$. Thus the total number of deleted $K_k$'s is strictly less than $K_{k-1}(F) \cdot \frac{\delta}{2} d \le \frac{1}{2} \delta n d^{k - 1}$. The surviving subfamily $\mathcal{H}' \subseteq \mathcal{H}$ therefore satisfies:
1. $|\mathcal{H}'| \ge \frac{1}{2} \delta n d^{k - 1}$, and
2. every $(k - 1)$-clique $T$ contained in at least one $K \in \mathcal{H}'$ lies in at least $\frac{\delta}{2} d$ members of $\mathcal{H}'$.

By averaging over $v \in V(F)$, there exists a vertex $v$ contained in at least $\frac{k |\mathcal{H}'|}{n} \ge \frac{k}{2} \delta d^{k - 1} \ge \delta d^{k - 1}$ members of $\mathcal{H}'$. Let $U := N_F(v)$ (so $|U| \le d$), and let $\mathcal{R} := \{K \setminus \{v\} : v \in K \in \mathcal{H}'\}$. Each $R \in \mathcal{R}$ is a $(k - 1)$-clique inside $U$, and $|\mathcal{R}| \ge \delta d^{k - 1}$. By property (2), every $R \in \mathcal{R}$ extends to at least $\frac{\delta}{2} d$ members $R \cup \{z\} \in \mathcal{H}'$ (with $z \in V(F)$). Counting pairs $(R, z)$ with $R \in \mathcal{R}$ and $R \cup \{z\} \in \mathcal{H}'$ gives
$$\sum_{z \in V(F)} K_{k-1}\!\left(F[N_F(z) \cap U]\right) \ge |\mathcal{R}| \cdot \frac{\delta}{2} d \ge \frac{1}{2} \delta^2 d^k.$$

Set $\eta := \left(\frac{1}{4} \delta^2\right)^{\frac{1}{k - 2}} \in (0, 1)$ and $W_0 := \{z \in V(F) : |N_F(z) \cap U| \ge \eta d\}$. Since $\sum_{z \in V(F)} |N_F(z) \cap U| = \sum_{u \in U} \deg_F(u) \le |U| d \le d^2$, we have $|W_0| \le \frac{d^2}{\eta d} = \frac{d}{\eta}$, and for every $z \notin W_0$ with $s_z := |N_F(z) \cap U| < \eta d$, we have $K_{k-1}(F[N_F(z) \cap U]) \le \binom{s_z}{k - 1} \le s_z^{k - 1} \le (\eta d)^{k - 2} s_z$. Summing over $z \notin W_0$,
$$\sum_{z \notin W_0} K_{k-1}\!\left(F[N_F(z) \cap U]\right) \le (\eta d)^{k - 2} \sum_{z \in V(F)} s_z \le \eta^{k - 2} d^k = \frac{1}{4} \delta^2 d^k.$$
Hence $\sum_{z \in W_0} K_{k-1}(F[N_F(z) \cap U]) \ge \frac{1}{4} \delta^2 d^k$. Each pair $(R, z)$ with $R \subseteq U$ a $(k - 1)$-clique and $z \in W_0$ adjacent to all of $R$ yields an unordered $K_k$ in $H^* := F[U \cup W_0]$, and each unordered $K_k$ in $H^*$ is counted at most $k$ times (at most $k$ choices for $z$). Therefore
$$K_k(H^*) \ge \frac{1}{4 k} \delta^2 d^k, \qquad N_0 := v(H^*) = |U \cup W_0| \le d + \frac{d}{\eta} \le \frac{2}{\eta} d.$$
Since $H^* \subseteq F$ is $G$-free, the hypothesis $\operatorname{ex}(N_0, K_k, G) \le C N_0^{k - \beta}$ implies
$$\frac{1}{4 k} \delta^2 d^k \le C \left(\frac{2}{\eta} d\right)^{k - \beta} = C \cdot 2^{k - \beta} \cdot 4^{\frac{k - \beta}{k - 2}} \cdot \delta^{-\frac{2(k - \beta)}{k - 2}} d^{k - \beta}.$$
Collecting powers of $\delta$, the exponent of $\delta$ on the left becomes $2 + \frac{2(k - \beta)}{k - 2} = \frac{4k - 4 - 2\beta}{k - 2}$, yielding $\delta \le C' d^{-\tau}$ with $\tau = \frac{(k - 2)\beta}{4k - 4 - 2\beta}$ and $C' = \bigl(4 k C \cdot 2^{k - \beta} \cdot 4^{(k - \beta)/(k - 2)}\bigr)^{(k - 2)/(4k - 4 - 2\beta)}$. $\square$

#### Proof of Theorem 2
Fix $k \ge 2$, $r \ge 1$, and a $k$-partite $r$-degenerate graph $G$ on $h$ vertices. If $e(G) = 0$, then every graph on $N \ge h$ vertices contains $G$, so $\operatorname{ex}(N, K_k, G) = 0$ for $N \ge h$ and part (1) is trivial. Assume $e(G) \ge 1$, and let $G'$ be the subgraph of $G$ induced by its non-isolated vertices (with $2 \le h' := v(G') \le h$); note that $G'$ is also $k$-partite and $r$-degenerate.

Set $a := 1$ (so $\varepsilon = \frac{1}{2}$) and $\beta(k, r) := \beta(k, r, 1) > 0$ from Lemma 2. Let $F$ be any $G$-free graph on $N$ vertices. Pad $F$ with at most $k - 1$ isolated vertices to obtain a graph $F_1$ on $k n$ vertices where $n = \lceil N / k \rceil$. Partition $V(F_1)$ uniformly at random into $k$ parts $(X_1, \dots, X_k)$ of size $n$ each (an equipartition). Each unordered $K_k$ in $F_1$ has all $k$ vertices in distinct parts with probability
$$\frac{k!\, n^k}{kn (kn - 1) \cdots (kn - k + 1)} \ge \frac{k!}{k^k}.$$
Hence there exists an equipartition $(X_1, \dots, X_k)$ whose crossing $k$-partite subgraph $F_2 \subseteq F_1$ has $K_k(F_2) \ge \frac{k!}{k^k} K_k(F)$.

If $n \ge \max(n_0(k, r, 1), h^2)$ and $K_k(F_2) \ge n^{k - \beta(k, r)}$, then Lemma 2 provides subsets $U_i \subseteq X_i$ ($i = 1, \dots, k$) with $|U_i| \ge n^{1/2} \ge h$ and $|N_{F_2}(Q) \cap U_i| \ge n^{1/2} \ge h$ for every $i \in [k]$ and every nonempty $Q \subseteq \bigcup_{j \ne i} U_j$ of size $\le r$. Fix a proper $k$-coloring $c : V(G') \to \{1, \dots, k\}$ and an $r$-degenerate ordering $v_1, \dots, v_{h'}$ of $V(G')$. Embedding $v_1, \dots, v_{h'}$ greedily with $\phi(v_\ell) \in U_{c(v_\ell)}$, at step $\ell$ the set $Q_\ell := \{\phi(v_s) : s < \ell,\; v_s v_\ell \in E(G')\}$ satisfies $Q_\ell \subseteq \bigcup_{j \ne c(v_\ell)} U_j$ and $|Q_\ell| \le r$. Thus the candidate set in $U_{c(v_\ell)}$ (either $U_{c(v_\ell)}$ if $Q_\ell = \emptyset$ or $N_{F_2}(Q_\ell) \cap U_{c(v_\ell)}$ if $|Q_\ell| \ge 1$) has size at least $h \ge h' > \ell - 1$, so an unused vertex always exists. This embeds $G'$ into $F_2 \subseteq F_1$. Because $G'$ has no isolated vertices, $\phi(V(G'))$ cannot contain any of the padded isolated vertices of $V(F_1) \setminus V(F)$, so $\phi(V(G')) \subseteq V(F)$. Since $N > k(n - 1) \ge n \ge h^2 \ge h$ (for $h \ge 2$), the remaining $h - h'$ isolated vertices of $G$ map injectively to arbitrary unused vertices of $V(F)$, embedding $G$ into $F$ and contradicting that $F$ is $G$-free.

Therefore, for all $n \ge \max(n_0(k, r, 1), h^2)$, $K_k(F) < \frac{k^k}{k!} n^{k - \beta(k, r)} = O_{k, r}(N^{k - \beta(k, r)})$; adjusting the leading constant handles all smaller $N < k \max(n_0(k, r, 1), h^2)$. This proves part (1). Part (2) follows immediately from Lemma 3. Evaluating the exact recursion of Lemma 2 at $a = 1, r = 3$ gives:
- For $k = 3$: $R_2 = 3 \Rightarrow s_2 = 13, R_1 = 16 \Rightarrow s_1 = 65, q_1 = R_0 = 81$, $t = 4 \cdot 81 + 1 = 325$; at level $k = 2, q = 81, a = 2$: $s = 8 \cdot 81 + 1 = 649$, $q_1' = 730$, $t' = 4 \cdot 730 + 1 = 2921$, $\beta(2, 81, 2) = \frac{1}{8 \cdot 2921} = \frac{1}{23\,368}$, hence $\beta(3, 3) = \frac{1}{2 \cdot 325 \cdot 23\,368} = \frac{1}{15\,189\,200}$ and $\tau(3, 3) = \frac{\beta(3,3)}{8 - 2\beta(3,3)} = \frac{1}{121\,513\,598}$.
- For $k = 4$: $R_3 = 3 \Rightarrow s_3 = 13, R_2 = 16 \Rightarrow s_2 = 65, R_1 = 81 \Rightarrow s_1 = 325, q_1 = R_0 = 406$, $t = 4 \cdot 406 + 1 = 1625$; at level $k = 3, q = 406, a = 2$: $R_2' = 406 \Rightarrow s_2' = 3249, R_1' = 3655 \Rightarrow s_1' = 29\,241, q_1' = 32\,896, t' = 8 \cdot 32\,896 + 1 = 263\,169$; at level $k = 2, q = 32\,896, a = 3$: $s'' = 16 \cdot 32\,896 + 1 = 526\,337, q_1'' = 559\,233, t'' = 8 \cdot 559\,233 + 1 = 4\,473\,865$, $\beta(2, 32\,896, 3) = \frac{1}{16 \cdot 4\,473\,865} = \frac{1}{71\,581\,840}$, $\beta(3, 406, 2) = \frac{1}{2 \cdot 263\,169 \cdot 71\,581\,840} = \frac{1}{37\,676\,242\,501\,920}$, hence $\beta(4, 3) = \frac{1}{2 \cdot 1625 \cdot 37\,676\,242\,501\,920} = \frac{1}{122\,447\,788\,131\,240\,000}$ and $\tau(4, 3) = \frac{\beta(4,3)}{6 - \beta(4,3)} = \frac{1}{734\,686\,728\,787\,439\,999}$. $\square$

---

## 4. Self-Contained Container Embedding Lemma under $(\star_2)$

We include a self-contained proof of the $(\star_2)$ embedding lemma (essentially [Dem26, Theorem 1.2 / Theorem 4.1]), allowing isolated vertices in the target graph $H'$ so that it applies directly to induced subgraphs $H[V_{\mathrm{top}}]$.

### Lemma 4 (Degree-Split and Kleitman–Winston Container Embedding under $(\star_2)$)
Let $c \in (0, 1]$, and let $R$ be a graph on $N$ vertices satisfying property $(\star_2)$:
$$\alpha(R[S]) \ge c \sqrt{|S|} \qquad \text{for every nonempty } S \subseteq V(R).$$
Let $H'$ be any graph on $v' \ge 0$ vertices with $m' \ge 0$ edges (empty graph and isolated vertices allowed).
1. If $m' = 0$ and $N \ge v'$, then $H' \subseteq \overline{R}$.
2. If $m' \ge 1$ (so $v' \ge 2$) and
   $$N \ge \max\!\left(v',\; 10^6 c^{-3} m' \sqrt{v'} \ln\!\left(\frac{e(m' + v')}{c}\right)\right),$$
   then $H' \subseteq \overline{R}$.

#### Proof
Part (1) is immediate. For Part (2), assume $m' \ge 1$. Let $H''$ be the subgraph of $H'$ induced by its non-isolated vertices, with $v'' := v(H'') \le \min(v', 2 m')$ vertices ($v'' \ge 2$) and $m'$ edges. Since $N \ge v'$, any embedding of $H''$ into $\overline{R}$ extends trivially to $H'$ by placing the $v' - v''$ isolated vertices into arbitrary unused vertices of $V(R)$. Moreover, $v'' \le v'$ implies
$$N \ge 10^6 c^{-3} m' \sqrt{v''} \ln\!\left(\frac{e(m' + v'')}{c}\right).$$
Henceforth we replace $H'$ by $H''$ and $v'$ by $v''$, so $H'$ has no isolated vertices, $2 \le v' \le 2 m'$, and $\frac{m'}{c \sqrt{v'}} \ge \frac{1}{2} \sqrt{v'} > \frac{1}{2}$.

Note first that if $N \ge c^{-2} (v')^2$, then $\alpha(R) \ge c \sqrt{N} \ge v'$, so $\overline{R}$ contains $K_{v'} \supseteq H'$ and we are done. Thus we may assume
$$N < c^{-2} (v')^2. \tag{4.1}$$

*Claim 4.1 (Degree-split embedding).* If $W \subseteq V(R)$ has size $M = |W| \ge 2 v'$ and satisfies $8 m' \Delta(R[W]) \le c M^{3/2}$, then $H' \subseteq \overline{R[W]}$.

*Proof of Claim 4.1.* If $\Delta := \Delta(R[W]) = 0$, then $\overline{R[W]} = K_M \supseteq H'$. Otherwise, set $D := \frac{M}{4 \Delta} > 0$, $V_{\mathrm{hi}} := \{u \in V(H') : \deg_{H'}(u) > D\}$, and $V_{\mathrm{lo}} := V(H') \setminus V_{\mathrm{hi}}$. Then $|V_{\mathrm{hi}}| \cdot D < \sum_{u \in V_{\mathrm{hi}}} \deg_{H'}(u) \le 2 m'$, so
$$|V_{\mathrm{hi}}| < \frac{2 m'}{D} = \frac{8 m' \Delta}{M} \le c \sqrt{M} \le \alpha(R[W]).$$
Embed $V_{\mathrm{hi}}$ injectively into an independent set $I \subseteq W$ of $R[W]$ (a clique in $\overline{R[W]}$). Then embed the vertices of $V_{\mathrm{lo}}$ one by one greedily into $W$: each $u \in V_{\mathrm{lo}}$ has at most $D$ neighbors in $H'$, whose already-embedded images forbid at most $D \Delta = \frac{M}{4}$ vertices of $W$; already-embedded vertices occupy at most $v' - 1 < \frac{M}{2}$ vertices of $W$, leaving at least $M - \frac{M}{2} - \frac{M}{4} = \frac{M}{4} > 0$ valid choices for $u$. Hence $H' \subseteq \overline{R[W]}$. $\blacksquare$

Now suppose for contradiction that $H' \not\subseteq \overline{R}$. By Claim 4.1, every subset $U \subseteq V(R)$ with $|U| > 2 v'$ satisfies
$$\Delta(R[U]) > \frac{c}{8 m'} |U|^{3/2}. \tag{4.2}$$

*Step 1 (Kleitman–Winston containers).* Fix a total order on $V(R)$. Given any independent set $I$ of $R$, run the following deterministic procedure starting from $U := V(R)$ and $F := \emptyset$: while $|U| > 2 v'$, let $u \in U$ be the first vertex (in the fixed order) maximizing $\deg_{R[U]}(u)$:
- if $u \in I$, add $u$ to $F$ and replace $U \leftarrow U \setminus (\{u\} \cup N_{R[U]}(u))$;
- if $u \notin I$, replace $U \leftarrow U \setminus \{u\}$.
When the loop halts, set $C(F) := U$. Because $u \in I$ deletes all neighbors of $u$, the sequence of decisions depends only on $F$ (and not on $I \setminus F$), so $C(F)$ is uniquely determined by $F$, satisfies $F \cap C(F) = \emptyset$, $|C(F)| \le 2 v'$, and $I \subseteq F \cup C(F)$.

To bound $r := |F|$, if $r \le 1$ then $r \le 7 \le f$ below. Assume $r \ge 2$, and let $x_0 > x_1 > \dots > x_{r-1} > 2 v'$ be the sizes of $U$ immediately before the $1$-st, $2$-nd, $\dots$, $r$-th additions to $F$. Set $\gamma := \frac{c}{8 m'}$. For every $0 \le i \le r - 2$, adding the $(i + 1)$-th vertex removes $1 + \deg_{R[U]}(u) > \gamma x_i^{3/2}$ vertices from $U$ (and any subsequent non-member deletions only shrink $U$ further), so $0 < 2 v' < x_{i+1} \le x_i - \gamma x_i^{3/2}$. In particular, $y_i := \gamma \sqrt{x_i} \in (0, 1)$. Using $(1 - y)^{-1/2} - 1 \ge \frac{1}{2} y$ for all $y \in (0, 1)$ (from the Taylor expansion $(1 - y)^{-1/2} = 1 + \frac{1}{2} y + \frac{3}{8} y^2 + \cdots$), we obtain for every $0 \le i \le r - 2$:
$$x_{i+1}^{-1/2} - x_i^{-1/2} \ge x_i^{-1/2}\!\left((1 - \gamma \sqrt{x_i})^{-1/2} - 1\right) \ge \frac{\gamma}{2}.$$
Summing over $i = 0, \dots, r - 2$ yields $(r - 1)\frac{\gamma}{2} \le x_{r-1}^{-1/2} - x_0^{-1/2} < (2 v')^{-1/2}$, so
$$|F| = r < 1 + \frac{2}{\gamma \sqrt{2 v'}} = 1 + \frac{16 m'}{c \sqrt{2 v'}}.$$
Since $\frac{16}{\sqrt{2}} < 11.32$ and $y := \frac{m'}{c \sqrt{v'}} > \frac{1}{2}$ (so $1 < 2 y$), we have $r < 1 + 11.32 y < 14 y$. Because $r$ is an integer,
$$|F| = r \le f := \left\lfloor \frac{14 m'}{c \sqrt{v'}} \right\rfloor \qquad (\text{with } f \ge 7).$$

*Step 2 (Random induced subgraph contradiction).* Let $L := \ln\!\left(\frac{e(m' + v')}{c}\right) \ge \ln(3 e) > 2$, and set
$$\lambda := \lceil 6 L \rceil \qquad (6 L \le \lambda \le 7 L), \qquad k := \lambda f, \qquad p := \frac{2 k^2}{c^2 N} = \frac{2 \lambda^2 f^2}{c^2 N}.$$
We verify $p \in (0, 1)$. Combining $N \ge 10^6 c^{-3} m' \sqrt{v'} L$ with (4.1) gives $10^6 c^{-3} m' \sqrt{v'} L < c^{-2} (v')^2$, hence $\frac{m' L}{c} < 10^{-6} (v')^{3/2}$. Using $f \le \frac{14 m'}{c \sqrt{v'}}$ and $\lambda \le 7 L$,
$$p \le \frac{2 \cdot 49 L^2 \cdot 196 (m')^2}{c^4 v' N} = \frac{19\,208 \cdot (m' L / c) \cdot m' L}{c^3 v' N} < \frac{0.019208\, c^{-3} m' \sqrt{v'} L}{N} < 10^{-7} < 1.$$
Also $N p = \frac{2 k^2}{c^2} \ge 2 \cdot 12^2 \cdot 7^2 = 14\,112 > 100$.

Let $S \subseteq V(R)$ be a random subset obtained by including each vertex independently with probability $p$. By Chernoff's bound, $\Pr[|S| < \frac{1}{2} N p] \le \exp(-N p / 8) < \frac{1}{4}$. Whenever $|S| \ge \frac{1}{2} N p$, property $(\star_2)$ gives
$$\alpha(R[S]) \ge c \sqrt{|S|} \ge \frac{c}{\sqrt{2}} \sqrt{N p} = k.$$
On the other hand, if $\alpha(R[S]) \ge k$, then $S$ contains an independent set $I$ of size $k$, whose fingerprint $F \subseteq I \subseteq S$ has size $j = |F| \le f$ and satisfies $|C(F) \cap S| \ge k - j$. Since $F$ and $C(F)$ are disjoint, these two events are independent, so by the union bound over all $F \subseteq V(R)$ of size $0 \le j \le f$:
$$\Pr[\alpha(R[S]) \ge k] \le \sum_{j=0}^{f} \binom{N}{j} p^j \binom{2 v'}{k - j} p^{k - j}.$$
For each $0 \le j \le f$:
- Since $N p = \frac{2 \lambda^2 f^2}{c^2} > f$, the function $x \mapsto \left(\frac{e N p}{x}\right)^x$ is increasing on $(0, f]$ (its derivative with respect to $x$ has sign $\ln(N p / x) > 0$), so $\binom{N}{j} p^j \le \left(\frac{e N p}{f}\right)^f = \left(\frac{2 e \lambda^2 f}{c^2}\right)^f$ (and trivially for $j = 0$).
- Since $k - j \ge (\lambda - 1) f \ge \frac{5}{6} k$, we have
  $$\frac{2 e v' p}{k - j} \le \frac{12 e v' p}{5 k} = \frac{24 e \lambda v' f}{5 c^2 N} \le \frac{24 e \cdot 7 L \cdot 14 c^{-3} m' \sqrt{v'}}{5 N} < \frac{1300 c^{-3} m' \sqrt{v'} L}{N} \le 0.0013 < 1.$$
  Hence $\binom{2 v'}{k - j} p^{k - j} \le \left(\frac{2 e v' p}{k - j}\right)^{k - j} \le (0.0013)^{(\lambda - 1) f}$.

Since $x^2 \le e^x$ for all $x \ge 0$, we have $L^2 \le e^L$. Also $e^L = \frac{e(m' + v')}{c} > \max(\frac{m'}{c}, \frac{1}{c})$, so $\frac{m'}{c^3} < e^{3 L}$. Using $2 e \cdot 49 \cdot 14 = 1372 e < 3730 < e^9$,
$$\frac{2 e \lambda^2 f}{c^2} \le \frac{1372 e\, m' L^2}{c^3} < e^9 \cdot e^{3 L} \cdot e^L = e^{4 L + 9}.$$
Meanwhile, $\lambda - 1 \ge 6 L - 1 \ge 5 L$ and $\ln(1 / 0.0013) > 6.6$, so $(0.0013)^{\lambda - 1} < e^{-33 L}$. Since $f \ge 7$ implies $f + 1 \le 2^f < e^f$,
$$\Pr[\alpha(R[S]) \ge k] \le (f + 1)\left(e^{4 L + 9 - 33 L}\right)^f < \left(e^{10 - 29 L}\right)^f < e^{-48 \cdot 7} < \frac{1}{4}.$$
Hence $\Pr[|S| \ge \frac{1}{2} N p \text{ and } \alpha(R[S]) < k] > 1 - \frac{1}{4} - \frac{1}{4} = \frac{1}{2} > 0$, contradicting $(\star_2)$. Therefore $H' \subseteq \overline{R}$. $\square$

---

## 5. Top-Down Dyadic Degree Regularization

### Lemma 5 (Top-Down Dyadic Degree Regularization)
Let $F$ be a graph on $M \ge 16$ vertices, and let $a \in (0, 1)$. Set $J := \lceil a \log_2 M \rceil$ (note $1 \le J \le \log_2 M + 1$). Then at least one of the following holds:
1. **(Sparse outcome):** There exists $S \subseteq V(F)$ with $|S| > \frac{3}{4} M$ and $\Delta(F[S]) < M^{1 - a}$.
2. **(Regularized high-degree outcome):** There exist an integer $j \in \{1, \dots, J\}$ and a subset $S \subseteq V(F)$ such that, setting $d := M / 2^j$ (note $\frac{1}{2} M^{1 - a} < d \le \frac{1}{2} M$),
   - $|S| > \frac{3}{4} M$,
   - $\Delta(F[S]) < 2 d$, and
   - $|\{x \in S : \deg_{F[S]}(x) \ge d\}| \ge \frac{M}{4 J} \ge \frac{M}{4 (\log_2 M + 1)}$.

#### Proof
Initialize $S := V(F)$ and $d_0 := M$, noting $\Delta(F[S]) < M = d_0$. For $j = 1, 2, \dots, J$ sequentially, let $d_j := M / 2^j$ and $A_j := \{x \in S : \deg_{F[S]}(x) \ge d_j\}$.
- If $|A_j| \ge \frac{M}{4 J}$, stop and return $(j, S)$. Before step $j$, at most $(j - 1)\frac{M}{4 J} < \frac{M}{4}$ vertices were deleted, so $|S| > \frac{3}{4} M$. Moreover, at step $j - 1$ all vertices of degree $\ge d_{j-1} = 2 d_j$ were deleted (or $j = 1$ and $2 d_1 = M > \Delta(F[S])$), and deleting vertices cannot increase degrees, so $\Delta(F[S]) < 2 d_j = 2 d$. Since $j \le J < a \log_2 M + 1$, we have $d = M / 2^j > \frac{1}{2} M^{1 - a}$, establishing outcome (2).
- Otherwise ($|A_j| < \frac{M}{4 J}$), replace $S \leftarrow S \setminus A_j$ and proceed to $j + 1$.

If the loop finishes all $J$ steps without stopping, we deleted fewer than $J \cdot \frac{M}{4 J} = \frac{M}{4}$ vertices, so $|S| > \frac{3}{4} M$, and every surviving vertex has degree $< d_J = M / 2^J \le M^{1 - a}$, establishing outcome (1). $\square$

---

## 6. Proof of Theorem 1 (Uniform Sub-$3/2$ Ramsey Bounds)

Let $G$ be a fixed graph with $h = v(G)$ vertices satisfying $R(G, K_n) \le A n^2$ for all $n \ge 1$ ($A \ge 1$). Note that $h \le R(G, K_2) \le 4 A$ (for $h \ge 2$, $K_{h-1}$ is $G$-free with $\alpha(K_{h-1}) = 1$; for $h = 1$, $1 \le 4 A$ trivially). If $h \le 2$ or $e(G) = 0$, then $R(G, H) \le \max(h, v(H)) \le 2 m + h \le 2 m + 4 A$, which satisfies both $O_G(m)$ and the explicit bound $O(A^{36/25} h^{2/25} m^{36/25} (\ln(6 e \sqrt{A}\, m))^{24/25})$ of Part 1. Hence we may assume $h \ge 3$ and $e(G) \ge 1$. By Lemma 1, $G$ is $3$-degenerate and $\chi(G) \le 4$.

Let $H$ be any graph with $m \ge 1$ edges and no isolated vertices, so $2 \le v := v(H) \le 2 m$. Let $F$ be any $G$-free graph on $N$ vertices. Since every induced subgraph $F[S]$ is $G$-free, $R(G, K_n) \le A n^2$ implies that for every nonempty $S \subseteq V(F)$: if $|S| \ge 4 A$ and $\alpha(F[S]) < \frac{1}{2\sqrt{A}} \sqrt{|S|}$, then setting $n := \lfloor \frac{1}{2\sqrt{A}} \sqrt{|S|} \rfloor + 1 \le \frac{1}{\sqrt{A}} \sqrt{|S|}$ gives $A n^2 \le |S|$ while $\alpha(F[S]) < n$, contradicting $R(G, K_n) \le A n^2$; and for $1 \le |S| < 4 A$, $\alpha(F[S]) \ge 1 > \frac{1}{2\sqrt{A}} \sqrt{|S|}$. Hence $F$ satisfies property $(\star_2)$ with
$$c := \frac{1}{2 \sqrt{A}} \in (0, 1].$$
In particular, $c^{-3} = 8 A^{3/2}$ and for any $V_{\mathrm{top}} \subseteq V(H)$ with $v_{\mathrm{top}} = |V_{\mathrm{top}}| \le v \le 2 m$ and $m_{\mathrm{top}} = e(H[V_{\mathrm{top}}]) \le m$, we have $\frac{e(m_{\mathrm{top}} + v_{\mathrm{top}})}{c} \le 6 e \sqrt{A}\, m$. Setting $C_0 := 8 \times 10^6$, Lemma 4 guarantees that any subset $W \subseteq V(F)$ embeds $H[V_{\mathrm{top}}]$ in $\overline{F[W]}$ (trivially if $v_{\mathrm{top}} = 0$) whenever $|W| \ge v_{\mathrm{top}}$ and either $e(H[V_{\mathrm{top}}]) = 0$ or
$$|W| \ge C_0 A^{3/2} m \sqrt{v_{\mathrm{top}}} \ln(6 e \sqrt{A}\, m). \tag{6.1}$$
Throughout Parts 1–3, we adopt the global convention that whenever an induced subgraph $F[W]$ is edgeless ($\Delta(F[W]) = 0$), its corresponding degree threshold $D = |W|/(4 \Delta(F[W]))$ is interpreted as $+\infty$, so the higher-degree layer above $D$ is empty ($v_{\mathrm{top}} = 0$) and every remaining vertex of $H$ in the layer at or below $D$ embeds trivially into $K_{|W|} = \overline{F[W]}$.

### Proof of Part 1: Bipartite $G$ ($\chi(G) \le 2$)
Since $G$ is bipartite and $3$-degenerate, Alon–Krivelevich–Sudakov [AKS03, Theorem 3.5] ($r = 3$) gives $\operatorname{ex}(N, G) \le h^{1/6} N^{23/12}$ for all $N \ge h$. (Remark: Lemma 2 with $k = 2$ also gives a fully self-contained uniform power saving for bipartite $G$, while [AKS03, Theorem 3.5] supplies the sharper explicit exponent $23/12$.) Suppose $N \ge \max(h, 8 m)$ and
$$N \ge \left(16 C_0 A^{3/2} h^{1/12} m^{3/2} \ln(6 e \sqrt{A}\, m)\right)^{24/25}. \tag{6.2}$$
Note that $\max(h, 8 m)$ is automatically absorbed into the $O(A^{36/25} h^{2/25} m^{36/25} (\ln(6 e \sqrt{A}\, m))^{24/25})$ bound: the complete graph $K_{h-1}$ is $G$-free and satisfies $\alpha(K_{h-1}) = 1 < 2$, so $h \le R(G, K_2) \le 4 A = O(A^{36/25})$, while $8 m = O(m^{36/25})$ and all remaining factors in (6.2) are bounded below by $1$.
Since $e(F) \le h^{1/6} N^{23/12}$, the average degree of $F$ is at most $2 h^{1/6} N^{11/12}$. By Markov's inequality, $W_0 := \{x \in V(F) : \deg_F(x) \le 4 h^{1/6} N^{11/12}\}$ satisfies $|W_0| \ge \frac{N}{2} \ge 4 m \ge 2 v$ and $\Delta(F[W_0]) \le 4 h^{1/6} N^{11/12}$. If $\Delta(F[W_0]) = 0$, then $H \subseteq K_{|W_0|} = \overline{F[W_0]}$. Otherwise, set
$$D_0 := \frac{|W_0|}{4 \Delta(F[W_0])} \ge \frac{N / 2}{16 h^{1/6} N^{11/12}} = \frac{1}{32 h^{1/6}} N^{1/12}.$$
Partition $V(H)$ into $V_{\mathrm{lo}} := \{u \in V(H) : \deg_H(u) \le D_0\}$ and $V_{\mathrm{hi}} := \{u \in V(H) : \deg_H(u) > D_0\}$. Then
$$v_1 := |V_{\mathrm{hi}}| < \frac{2 m}{D_0} \le 64 h^{1/6} m N^{-1/12}.$$
By (6.2),
$$|W_0| \ge \frac{N}{2} \ge C_0 A^{3/2} m \cdot 8 h^{1/12} m^{1/2} N^{-1/24} \ln(6 e \sqrt{A}\, m) \ge C_0 A^{3/2} m \sqrt{v_1} \ln(6 e \sqrt{A}\, m),$$
and also $|W_0| \ge 2 v \ge v_1$. By (6.1) (Lemma 4), $H[V_{\mathrm{hi}}]$ embeds into $\overline{F[W_0]}$. Finally, extend this embedding greedily to $V_{\mathrm{lo}}$ inside $W_0$: each $u \in V_{\mathrm{lo}}$ has at most $D_0$ neighbors in $H$, whose already-embedded images lie in $W_0$ and forbid at most $D_0 \Delta(F[W_0]) = \frac{|W_0|}{4}$ vertices of $W_0$, while previously embedded vertices occupy at most $v - 1 < \frac{|W_0|}{2}$ vertices of $W_0$, leaving at least $\frac{|W_0|}{4} > 0$ valid choices for $u$. Thus $H \subseteq \overline{F}$. This proves Part 1.

---

### Proof of Part 2: $3$-Colorable $G$ ($\chi(G) \le 3$)
Since $G$ is $3$-degenerate and $3$-colorable, Theorem 2 ($k = 3, r = 3$) provides a constant $C_G \ge 1$ such that every $G$-free graph $F'$ on $n$ vertices with $\Delta(F') \le d$ ($d \ge 1$) satisfies $K_3(F') \le C_G n d^{2 - \tau_3}$, where $\tau_3 := \tau(3, 3) = \frac{1}{121\,513\,598}$. Set
$$a_1 := \frac{\tau_3}{3 + \tau_3} \in (0, 1).$$
Note the exact algebraic identity:
$$E_3 := 1 + \frac{a_1}{2} = (1 - a_1)\!\left(1 + \frac{\tau_3}{2}\right) = \frac{3(2 + \tau_3)}{2(3 + \tau_3)}, \qquad \frac{3/2}{E_3} = \frac{3 + \tau_3}{2 + \tau_3} = \frac{3}{2} - \frac{\tau_3}{2(2 + \tau_3)}.$$
Since $\frac{\tau_3}{2(2 + \tau_3)} = \frac{1}{486\,054\,394} > 2.05 \times 10^{-9} > 10^{-9} = \delta_3$, it suffices to show that there exists $K = K(G, A)$ such that for all sufficiently large $m \ge m_0(G, A)$ and $N = \lceil K m^{\frac{3}{2} - \delta_3} \rceil$, every $G$-free graph $F$ on $N$ vertices satisfies $H \subseteq \overline{F}$ (smaller $m < m_0$ are absorbed into the $O_G$ constant via $R(G, H) \le A (2m)^2$).

Apply Lemma 5 to $F$ (on $M = N$ vertices) with parameter $a_1$:

- **Case 1 (Sparse outcome):** There exists $S \subseteq V(F)$ with $|S| > \frac{3}{4} N$ and $\Delta(F[S]) < N^{1 - a_1}$.
  For $N \ge 6 m$ we have $|S| > \frac{3}{4} N \ge 4 m \ge 2 v$. If $\Delta(F[S]) = 0$, $H \subseteq K_{|S|} = \overline{F[S]}$ trivially. Otherwise, set $D_0 := \frac{|S|}{4 \Delta(F[S])} > \frac{3}{16} N^{a_1}$, $V_0 := \{\deg_H \le D_0\}$, and $V_1 := \{\deg_H > D_0\}$. Then $v_1 := |V_1| < \frac{2 m}{D_0} < 11 m N^{-a_1}$. By (6.1) (using $|S| \ge 2 v \ge v_1$), $H[V_1]$ embeds into $\overline{F[S]}$ once
  $$\frac{3}{4} N \ge C_0 A^{3/2} m \sqrt{11 m N^{-a_1}} \ln(6 e \sqrt{A}\, m) \iff N^{E_3} \ge \frac{4 \sqrt{11}}{3} C_0 A^{3/2} m^{3/2} \ln(6 e \sqrt{A}\, m),$$
  which holds for all large $m$ since $\frac{3}{2} - \delta_3 > \frac{3/2}{E_3}$. Greedy extension to $V_0$ inside $S$ succeeds because each $u \in V_0$ forbids $\le D_0 \Delta(F[S]) = \frac{|S|}{4}$ vertices and $< v \le \frac{|S|}{2}$ vertices are used.

- **Case 2 (Regularized high-degree outcome):** There exist $d_1 \in (\frac{1}{2} N^{1 - a_1}, \frac{1}{2} N]$ and $S \subseteq V(F)$ with $|S| > \frac{3}{4} N$, $\Delta(F[S]) < 2 d_1$, and $A_1 := \{v \in S : \deg_{F[S]}(v) \ge d_1\}$ of size $|A_1| \ge \frac{N}{4 (\log_2 N + 1)}$.
  For each $v \in A_1$, every edge inside $N_{F[S]}(v)$ forms a triangle with $v$, so
  $$\sum_{v \in A_1} e\!\left(F[N_{F[S]}(v)]\right) \le 3 K_3(F[S]) \le 3 C_G N (2 d_1)^{2 - \tau_3}.$$
  By averaging, there exists $v \in A_1$ whose neighborhood $U_1 := N_{F[S]}(v) \subseteq S$ (of size $d_1 \le |U_1| < 2 d_1$) satisfies
  $$e(F[U_1]) \le \frac{3 C_G N (2 d_1)^{2 - \tau_3}}{N / (4 (\log_2 N + 1))} = 12 C_G (2 d_1)^{2 - \tau_3} (\log_2 N + 1).$$
  The average degree of $F[U_1]$ is at most $\frac{2 e(F[U_1])}{d_1} \le C_1 d_1^{1 - \tau_3} (\log_2 N + 1)$ (with $C_1 := 96 C_G$). By Markov's inequality, there exists $W_1 \subseteq U_1$ with $|W_1| \ge \frac{1}{2} |U_1| \ge \frac{1}{2} d_1$ and $\Delta(F[W_1]) \le 2 C_1 d_1^{1 - \tau_3} (\log_2 N + 1)$.

  Set $D_0 := \frac{|S|}{4(2 d_1)} > \frac{3 N}{32 d_1}$, and (if $\Delta(F[W_1]) > 0$) set
  $$D_1 := \frac{|W_1|}{4 \Delta(F[W_1])} \ge \frac{d_1^{\tau_3}}{16 C_1 (\log_2 N + 1)}$$
  (if $\Delta(F[W_1]) = 0$, set $D_1 := \infty$ so $V_2 = \emptyset$). Partition $V(H)$ into:
  $$V_0 := \{\deg_H \le D_0\}, \qquad V_1 := \{u \notin V_0 : \deg_H(u) \le D_1\}, \qquad V_2 := V(H) \setminus (V_0 \cup V_1).$$
  Check the capacity $|W_1| \ge 2 |V_1 \cup V_2|$:
  - If $D_0 \ge 1$, then $|V_1 \cup V_2| < \frac{2 m}{D_0} < \frac{64 m d_1}{3 N}$, so $|W_1| \ge \frac{1}{2} d_1 \ge 2 |V_1 \cup V_2|$ holds whenever $N \ge 86 m$.
  - If $D_0 < 1$, then $d_1 > \frac{3}{32} N$, and $|V_1 \cup V_2| \le 2 m$, so $|W_1| \ge \frac{1}{2} d_1 > \frac{3}{64} N \ge 4 m$ holds whenever $N \ge 86 m$.
  Also, $v_2 := |V_2| < \frac{2 m}{D_1} \le 32 C_1 m d_1^{-\tau_3} (\log_2 N + 1)$ (or $v_2 = 0$ if $D_1 = \infty$). By (6.1), $H[V_2]$ embeds into $\overline{F[W_1]}$ once
  $$\frac{1}{2} d_1 \ge C_0 A^{3/2} m \sqrt{32 C_1 m d_1^{-\tau_3} (\log_2 N + 1)} \ln(6 e \sqrt{A}\, m),$$
  i.e., $d_1^{1 + \tau_3 / 2} \ge C_2 m^{3/2} (\log_2 N + 1)^{1/2} \ln(6 e \sqrt{A}\, m)$. Since $d_1 > \frac{1}{2} N^{1 - a_1}$ and $(1 - a_1)(1 + \frac{\tau_3}{2}) = E_3$, this holds for all sufficiently large $m$ because $\frac{3}{2} - \delta_3 > \frac{3/2}{E_3}$.
  Now extend greedily in two stages:
  1. Embed $V_1$ inside $W_1$: every $u \in V_1$ has $\deg_H(u) \le D_1$, all already-embedded neighbors of $u$ lie in $W_1$ and forbid at most $D_1 \Delta(F[W_1]) \le \frac{|W_1|}{4}$ vertices, and previously embedded vertices occupy $< |V_1 \cup V_2| \le \frac{|W_1|}{2}$ vertices of $W_1$, leaving $> \frac{|W_1|}{4} > 0$ valid spots.
  2. Embed $V_0$ inside $S$: every $u \in V_0$ has $\deg_H(u) \le D_0$, all already-embedded neighbors of $u$ lie in $W_1 \cup S = S$ and forbid at most $D_0 \Delta(F[S]) < D_0 (2 d_1) = \frac{|S|}{4}$ vertices, and previously embedded vertices occupy $< v \le 2 m \le \frac{|S|}{2}$ vertices of $S$ (for $N \ge 6 m$), leaving $> \frac{|S|}{4} > 0$ valid spots.

Thus $H \subseteq \overline{F}$ in both cases, proving Part 2.

---

### Proof of Part 3: General $G$ ($\chi(G) \le 4$)
Since $G$ is $3$-degenerate and $4$-colorable, Theorem 2 ($k = 4, r = 3$) provides a constant $C_G \ge 1$ such that every $G$-free graph $F'$ on $n$ vertices with $\Delta(F') \le d$ ($d \ge 1$) satisfies $K_4(F') \le C_G n d^{3 - \tau_4}$, where $\tau_4 := \tau(4, 3) = \frac{1}{734\,686\,728\,787\,439\,999}$. Set
$$a_2 := \frac{\tau_4}{5}, \qquad a_1 := \frac{\tau_4}{15 + \tau_4}.$$
Observe the exact algebraic identities:
$$E_4 := 1 + \frac{a_1}{2} = (1 - a_1)\!\left(1 + \frac{a_2}{2}\right) = (1 - a_1)\!\left(1 + \frac{\tau_4}{2} - 2 a_2\right) = \frac{3(10 + \tau_4)}{2(15 + \tau_4)},$$
and
$$\frac{3/2}{E_4} = \frac{15 + \tau_4}{10 + \tau_4} = \frac{3}{2} - \frac{\tau_4}{2(10 + \tau_4)}.$$
Since $\frac{\tau_4}{2(10 + \tau_4)} = \frac{1}{14\,693\,734\,575\,748\,799\,982} > 6.80 \times 10^{-20} > 3 \times 10^{-20} = \delta_0$, it suffices to show that for all sufficiently large $m \ge m_0(G, A)$ and $N = \lceil m^{\frac{3}{2} - \delta_0} \rceil$, every $G$-free graph $F$ on $N$ vertices satisfies $H \subseteq \overline{F}$.

Apply Lemma 5 to $F$ (on $M = N$ vertices) with parameter $a_1$:

- **Case 1 (Sparse outcome):** There exists $S \subseteq V(F)$ with $|S| > \frac{3}{4} N$ and $\Delta(F[S]) < N^{1 - a_1}$.
  For $N \ge 6 m$ we have $|S| > \frac{3}{4} N \ge 2 v$. Identically to Case 1 of Part 2 (including the $\Delta(F[S]) = 0$ convention), $H \subseteq \overline{F[S]}$ once $N^{E_4} \ge \frac{4 \sqrt{11}}{3} C_0 A^{3/2} m^{3/2} \ln(6 e \sqrt{A}\, m)$, which holds for all large $m$ since $\frac{3}{2} - \delta_0 > \frac{3/2}{E_4}$.

Otherwise, Lemma 5 produces $d_1 \in (\frac{1}{2} N^{1 - a_1}, \frac{1}{2} N]$ and $S \subseteq V(F)$ with $|S| > \frac{3}{4} N$, $\Delta(F[S]) < 2 d_1$, and $A_1 := \{v \in S : \deg_{F[S]}(v) \ge d_1\}$ of size $|A_1| \ge \frac{N}{4 (\log_2 N + 1)}$. Note that for all large $m$, $d_1 > \frac{1}{2} N^{1 - a_1} \ge 16$ (and in fact $d_1 \gg m$, since $(1 - a_1)(\frac{3}{2} - \delta_0) > 1.4 > 1$).

For every $v \in A_1$, let $U_1(v) := N_{F[S]}(v) \subseteq S$, whose size $M_v := |U_1(v)|$ satisfies $d_1 \le M_v < 2 d_1$. Apply Lemma 5 to the induced subgraph $F[U_1(v)]$ (on $M_v$ vertices) with parameter $a_2$:

- **Case 2 (Some $v \in A_1$ yields the sparse outcome):** There exists $v \in A_1$ and $S_1 \subseteq U_1(v) \subseteq S$ with $|S_1| > \frac{3}{4} M_v \ge \frac{3}{4} d_1$ and $\Delta(F[S_1]) < M_v^{1 - a_2} < (2 d_1)^{1 - a_2}$.
  Proceeding identically to Case 2 of Part 2 (with $S_1$ in place of $W_1$, $D_0 := \frac{|S|}{4(2 d_1)}$, and $D_1 := \frac{|S_1|}{4 \Delta(F[S_1])} > \frac{3}{32} (2 d_1)^{a_2}$ if $\Delta(F[S_1]) > 0$, or $\infty$ otherwise): we have $|S_1| \ge 2 |V_1 \cup V_2|$ for $N \ge 86 m$, $|V_2| < \frac{2 m}{D_1} < 22 m d_1^{-a_2}$, and $H[V_2]$ embeds into $\overline{F[S_1]}$ via (6.1) once
  $$\frac{3}{4} d_1 \ge C_0 A^{3/2} m \sqrt{22 m d_1^{-a_2}} \ln(6 e \sqrt{A}\, m) \iff d_1^{1 + a_2 / 2} \ge \frac{4 \sqrt{22}}{3} C_0 A^{3/2} m^{3/2} \ln(6 e \sqrt{A}\, m).$$
  Since $d_1 > \frac{1}{2} N^{1 - a_1}$ and $(1 - a_1)(1 + \frac{a_2}{2}) = E_4$, this holds for all large $m$, and greedy extension $V_2 \to V_1$ (in $S_1$) and $V_1 \cup V_2 \to V_0$ (in $S$) embeds $H$ in $\overline{F}$.

- **Case 3 (Every $v \in A_1$ yields the regularized high-degree outcome):**
  For each $v \in A_1$, Lemma 5 produces an integer $j(v) \in \{1, \dots, J_2(v)\}$ (where $J_2(v) = \lceil a_2 \log_2 M_v \rceil \le \log_2 N + 1$) and a subset $S_1(v) \subseteq U_1(v)$ such that, setting $d_2(v) := M_v / 2^{j(v)}$:
  - $|S_1(v)| > \frac{3}{4} M_v \ge \frac{3}{4} d_1$,
  - $\Delta(F[S_1(v)]) < 2 d_2(v)$, and
  - $A_2(v) := \{w \in S_1(v) : \deg_{F[S_1(v)]}(w) \ge d_2(v)\}$ has size $|A_2(v)| \ge \frac{M_v}{4 (\log_2 M_v + 1)} \ge \frac{d_1}{4 (\log_2 N + 1)}$.

  By the pigeonhole principle over $j(v) \in \{1, \dots, \lfloor \log_2 N \rfloor + 1\}$, there exist a single index $j^*$ and a subset $A_1' \subseteq A_1$ of size
  $$|A_1'| \ge \frac{|A_1|}{\log_2 N + 1} \ge \frac{N}{4 (\log_2 N + 1)^2}$$
  such that $j(v) = j^*$ for all $v \in A_1'$. Set $d_2 := d_1 / 2^{j^*}$. Since $d_1 \le M_v < 2 d_1$, every $v \in A_1'$ satisfies $d_2 \le d_2(v) < 2 d_2$. Moreover, since $d_2(v) > \frac{1}{2} M_v^{1 - a_2} \ge \frac{1}{2} d_1^{1 - a_2}$, we have $d_2 > \frac{1}{4} d_1^{1 - a_2}$.

  For every $v \in A_1'$ and $w \in A_2(v)$, set $U_2(v, w) := N_{F[S_1(v)]}(w) \subseteq S_1(v) \subseteq U_1(v) \subseteq S$. Then:
  - $d_2 \le d_2(v) \le |U_2(v, w)| < 2 d_2(v) < 4 d_2$, and
  - every edge $xy \in E(F[U_2(v, w)])$ forms an unordered $K_4 = \{v, w, x, y\}$ in $F[S]$ (the four vertices are distinct because $w \in N_{F[S]}(v)$ and $x, y \in N_{F[S]}(v) \cap N_{F[S]}(w)$ with $xy \in E(F)$).

  Each unordered $K_4$ in $F[S]$ contains at most $4 \cdot 3 = 12$ ordered pairs $(v, w)$, so summing over all pairs $(v, w)$ with $v \in A_1'$ and $w \in A_2(v)$ yields
  $$\sum_{v \in A_1'} \sum_{w \in A_2(v)} e\!\left(F[U_2(v, w)]\right) \le 12 K_4(F[S]) \le 12 C_G N (2 d_1)^{3 - \tau_4}.$$
  Since the total number of such pairs $(v, w)$ is at least $|A_1'| \cdot \frac{d_1}{4(\log_2 N + 1)} \ge \frac{N d_1}{16 (\log_2 N + 1)^3}$, by averaging there exists a pair $(v, w)$ with $v \in A_1'$ and $w \in A_2(v)$ such that
  $$e\!\left(F[U_2(v, w)]\right) \le \frac{12 C_G N (2 d_1)^{3 - \tau_4}}{N d_1 / (16 (\log_2 N + 1)^3)} \le C_3 d_1^{2 - \tau_4} (\log_2 N + 1)^3$$
  (with $C_3 := 1536 C_G$). Since $|U_2(v, w)| \ge d_2$, the average degree in $F[U_2(v, w)]$ is at most $2 C_3 \frac{d_1^{2 - \tau_4}}{d_2} (\log_2 N + 1)^3$. By Markov's inequality, there exists $W_2 \subseteq U_2(v, w)$ with
  $$|W_2| \ge \frac{1}{2} |U_2(v, w)| \ge \frac{1}{2} d_2, \qquad \Delta(F[W_2]) \le 4 C_3 \frac{d_1^{2 - \tau_4}}{d_2} (\log_2 N + 1)^3.$$

  We now have three nested sets $W_2 \subseteq S_1(v) \subseteq S$ with $|S| > \frac{3}{4} N$, $\Delta(F[S]) < 2 d_1$, $|S_1(v)| > \frac{3}{4} d_1$, $\Delta(F[S_1(v)]) < 4 d_2$, and $|W_2| \ge \frac{1}{2} d_2$. Set
  $$D_0 := \frac{|S|}{4(2 d_1)} > \frac{3 N}{32 d_1}, \qquad D_1 := \frac{|S_1(v)|}{4(4 d_2)} > \frac{3 d_1}{64 d_2},$$
  and (if $\Delta(F[W_2]) > 0$)
  $$D_2 := \frac{|W_2|}{4 \Delta(F[W_2])} \ge \frac{d_2^2}{32 C_3 d_1^{2 - \tau_4} (\log_2 N + 1)^3}$$
  (setting $D_2 := \infty$ if $\Delta(F[W_2]) = 0$). Partition $V(H)$ into four layers:
  $$V_0 := \{\deg_H \le D_0\}, \quad V_1 := \{u \notin V_0 : \deg_H(u) \le D_1\}, \quad V_2 := \{u \notin V_0 \cup V_1 : \deg_H(u) \le D_2\}, \quad V_3 := V(H) \setminus (V_0 \cup V_1 \cup V_2).$$
  Check the three capacities for large $m$:
  1. $|S| > \frac{3}{4} N \ge 2 v$ holds for $N \ge 6 m$.
  2. $|S_1(v)| \ge 2 |V_1 \cup V_2 \cup V_3|$: if $D_0 \ge 1$ then $|V_1 \cup V_2 \cup V_3| < \frac{2m}{D_0} < \frac{64 m d_1}{3 N}$, while if $D_0 < 1$ then $d_1 > \frac{3}{32} N$ and $|V_1 \cup V_2 \cup V_3| \le 2m$; in both cases $|S_1(v)| > \frac{3}{4} d_1 \ge 2 |V_1 \cup V_2 \cup V_3|$ holds for $N \ge 64 m$.
  3. $|W_2| \ge 2 |V_2 \cup V_3|$: if $D_1 \ge 1$ then $|V_2 \cup V_3| < \frac{2m}{D_1} < \frac{128 m d_2}{3 d_1}$, while if $D_1 < 1$ then $d_2 > \frac{3}{64} d_1$ and $|V_2 \cup V_3| \le 2m$; in both cases $|W_2| \ge \frac{1}{2} d_2 \ge 2 |V_2 \cup V_3|$ holds whenever $d_1 \ge 171 m$, which holds for all large $m$ since $d_1 > \frac{1}{2} N^{1 - a_1} \gg m$.

  Moreover, $v_3 := |V_3| < \frac{2 m}{D_2} \le 64 C_3 m \frac{d_1^{2 - \tau_4}}{d_2^2} (\log_2 N + 1)^3$ (or $v_3 = 0$ if $D_2 = \infty$). By (6.1), $H[V_3]$ embeds into $\overline{F[W_2]}$ once
  $$\frac{1}{2} d_2 \ge C_0 A^{3/2} m \sqrt{64 C_3 m \frac{d_1^{2 - \tau_4}}{d_2^2} (\log_2 N + 1)^3} \ln(6 e \sqrt{A}\, m),$$
  which rearranges to
  $$d_2^2 d_1^{\frac{\tau_4}{2} - 1} \ge C_4 m^{3/2} (\log_2 N + 1)^{3/2} \ln(6 e \sqrt{A}\, m)$$
  (with $C_4 := 16 C_0 A^{3/2} \sqrt{C_3}$). Since $d_2 > \frac{1}{4} d_1^{1 - a_2}$ and $d_1 > \frac{1}{2} N^{1 - a_1}$, the left-hand side is at least
  $$\frac{1}{16} d_1^{2(1 - a_2) + \frac{\tau_4}{2} - 1} = \frac{1}{16} d_1^{1 + \frac{\tau_4}{2} - 2 a_2} > \frac{1}{64} N^{(1 - a_1)(1 + \frac{\tau_4}{2} - 2 a_2)} = \frac{1}{64} N^{E_4}.$$
  Because $\frac{3}{2} - \delta_0 > \frac{3/2}{E_4}$, the inequality $N^{E_4} \ge 64 C_4 m^{3/2} (\log_2 N + 1)^{3/2} \ln(6 e \sqrt{A}\, m)$ holds for all sufficiently large $m$.

  Finally, extend the embedding of $H[V_3]$ greedily in three stages:
  1. Embed $V_2$ in $W_2$: each $u \in V_2$ has $\deg_H(u) \le D_2$; all already-embedded neighbors lie in $W_2$ and forbid $\le D_2 \Delta(F[W_2]) \le \frac{|W_2|}{4}$ vertices; already-embedded vertices take $< |V_2 \cup V_3| \le \frac{|W_2|}{2}$ vertices, leaving $> \frac{|W_2|}{4} > 0$ valid choices.
  2. Embed $V_1$ in $S_1(v)$: each $u \in V_1$ has $\deg_H(u) \le D_1$; all already-embedded neighbors lie in $W_2 \cup S_1(v) = S_1(v)$ and forbid $< D_1 (4 d_2) = \frac{|S_1(v)|}{4}$ vertices; already-embedded vertices take $< |V_1 \cup V_2 \cup V_3| \le \frac{|S_1(v)|}{2}$ vertices, leaving $> \frac{|S_1(v)|}{4} > 0$ valid choices.
  3. Embed $V_0$ in $S$: each $u \in V_0$ has $\deg_H(u) \le D_0$; all already-embedded neighbors lie in $S$ and forbid $< D_0 (2 d_1) = \frac{|S|}{4}$ vertices; already-embedded vertices take $< v \le \frac{|S|}{2}$ vertices, leaving $> \frac{|S|}{4} > 0$ valid choices.

Thus $H \subseteq \overline{F}$ in all three cases, completing the proof of Theorem 1. $\square$

---

## References

- **[AKS03]** N. Alon, M. Krivelevich, and B. Sudakov, *Turán numbers of bipartite graphs and related Ramsey-type questions*, Combin. Probab. Comput. **12** (2003), 477–494.
- **[Dem26]** D. Demin, *Ramsey size linearity under the quadratic clique test*, Zenodo preprint `10.5281/zenodo.25081176` (2026).
- **[EFRS93]** P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *Ramsey size linear graphs*, Combin. Probab. Comput. **2** (1993), 389–399.
- **[FSSTZ24]** J. Fox, M. Sankar, M. Simkin, J. Tidor, and Y. Zhou, *Ramsey and Turán numbers of sparse hypergraphs*, arXiv:2401.00359v2 (2024).
- **[AS16]** N. Alon and C. Shikhelman, *Many $T$ copies in $H$-free graphs*, J. Combin. Theory Ser. B **121** (2016), 146–172 (arXiv:1409.4192).
- **[BJL24]** J. Balogh, T. Jiang, and H. Luo, *On the maximum number of $r$-cliques in graphs free of complete $r$-partite subgraphs*, arXiv:2402.16818 (2024).
- **[Dav26]** C. Davis (ed.), *Erdős #568 research notes (`containers.md`, `nested.md`)*, `1337isnot1337/solved-conjectures` (Dec 2026).
- **[GP19]** D. Gerbner and C. Palmer, *Counting copies of a fixed subgraph in $F$-free graphs*, European J. Combin. **82** (2019), 103001 (arXiv:1805.07520).
- **[Lop26]** J. Lopez, *Erdős #568 clique-test sufficient condition (`jf96b6`)*, `Javilop/erdos-568-clique-test` (Dec 2026).
- **[Spe77]** J. Spencer, *Asymptotic lower bounds for Ramsey functions*, Discrete Math. **20** (1977), 69–76.
