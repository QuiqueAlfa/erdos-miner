# Three Theorems on Diagonal Ramsey Numbers of Near-Complete Graphs (Erdős #545)

**Author:** QuiqueAlfa (AI-assisted research; see `README.md` for full tool disclosure)  
**Scope:** Self-contained partial results for Erdős Problem #545 (does not claim to resolve the full conjecture).  

## Notation and Preliminaries

For simple finite graphs $F$ and $H$, let $R(F, H)$ denote the two-color Ramsey number: the least positive integer $N$ such that every Red/Blue edge-coloring of the complete graph $K_N$ contains either a Red subgraph isomorphic to $F$ or a Blue subgraph isomorphic to $H$. We write $R(F) := R(F, F)$ for the diagonal Ramsey number.

For integers $n \ge 2$ and $0 \le t < n$, let $m = \binom{n}{2} + t$, and let $H_{n, t} = \widehat{K}_{n, t}$ denote the graph on $n + 1$ vertices obtained from $K_n$ by adding one new vertex adjacent to exactly $t$ vertices of $K_n$ (with the convention $H_{n, 0} = K_n$). Note that $e(H_{n, t}) = m$ and $R(K_n) \le R(H_{n, t})$ by monotonicity.

We record four preliminary lemmas (two classical citations and two self-contained proofs):

- **Lemma 0.1 (Superadditivity of Ramsey Numbers).** For all integers $a \ge 2$ and $b, c \ge 1$,
  $$R(K_a, K_{b + c - 1}) - 1 \;\ge\; \big(R(K_a, K_b) - 1\big) + \big(R(K_a, K_c) - 1\big).$$
  *Proof.* If $b = 1$ or $c = 1$, then $R(K_a, K_1) = 1$ and the inequality holds with equality. For $b, c \ge 2$, take a Red/Blue coloring $C_1$ of $K_{R(K_a, K_b) - 1}$ with no Red $K_a$ and no Blue $K_b$, and a Red/Blue coloring $C_2$ of $K_{R(K_a, K_c) - 1}$ with no Red $K_a$ and no Blue $K_c$. Take their vertex-disjoint union and color all edges between $V(C_1)$ and $V(C_2)$ Blue. Any Red clique lies entirely inside $V(C_1)$ or $V(C_2)$, hence has size at most $a - 1$. Any Blue clique intersects $V(C_1)$ in at most $b - 1$ vertices and $V(C_2)$ in at most $c - 1$ vertices, hence has size at most $b + c - 2$. $\square$

- **Lemma 0.2 (Burr–Erdős–Faudree–Schelp 1989, Theorem 1).** For all integers $a, b \ge 3$,
  $$R(K_a, K_b) \;\ge\; R(K_a, K_{b - 1}) + 2a - 3.$$
  *(Reference: S. A. Burr, P. Erdős, R. J. Faudree, R. H. Schelp, "On the difference between consecutive Ramsey numbers", Utilitas Mathematica 35 (1989), 115–118.)*

- **Lemma 0.3 (Chvátal 1977).** For every forest $F$ on $w \ge 1$ vertices and every integer $v \ge 1$,
  $$R(F, K_v) \;\le\; (w - 1)(v - 1) + 1.$$
  *(Proof: Adding edges to $F$ yields a tree $T$ on $w$ vertices, and by Chvátal's theorem $R(T, K_v) = (w - 1)(v - 1) + 1$.)*

- **Lemma 0.4 (Explicit Off-Diagonal Lower Bound via the Asymmetric Lovász Local Lemma, cf. Spencer 1977).** Fix an integer $c \ge 3$. For every integer $n \ge c$ and integer $N \ge n$ such that there exists $p \in (0, 1/2)$ satisfying:
  1. $p \le \frac{1}{2 c(c - 1)}$,
  2. $8 \, p^{\binom{c}{2} - 1} \, N^{c - 2} \le 1$, and
  3. $n \ln N + 2 \le \frac{p n(n - 1)}{4}$,
  we have $R(K_c, K_n) > N$. In particular, for every fixed $c \ge 3$ and every integer $n$ large enough that $N := \lfloor (n / (10 c \ln n))^{(c + 1)/2} \rfloor \ge n$, $\frac{n - 5}{4} \ln N \ge 2$, and $\frac{10 c \ln n}{3 n} \le \frac{1}{2 c(c - 1)}$,
  $$R(K_c, K_n) \;>\; \left\lfloor \left(\frac{n}{10 c \ln n}\right)^{\frac{c + 1}{2}} \right\rfloor.$$
  *Proof.* Color each edge of $K_N$ independently Red with probability $p$ and Blue with probability $1 - p$. For each $c$-subset $S \subseteq V(K_N)$, let $A_S$ be the event that $S$ is a Red $K_c$; for each $n$-subset $T \subseteq V(K_N)$, let $B_T$ be the event that $T$ is a Blue $K_n$. Set
  $$x_A := 2 p^{\binom{c}{2}}, \qquad x_B := \frac{1}{4 \binom{N}{n}}.$$
  Note that $x_A \le 2 p^3 < 1/2$ and $x_B \le 1/4 < 1/2$, so $1 - x \ge e^{-2x}$ for $x \in \{x_A, x_B\}$.
  In the dependency graph (two events are adjacent iff their vertex sets share at least $2$ vertices):
  - Each $A_S$ is adjacent to at most $d_{AA} = \binom{c}{2} N^{c - 2}$ events $A_{S'}$ and at most $d_{AB} = \binom{N}{n}$ events $B_T$.
  - Each $B_T$ is adjacent to at most $d_{BA} = \binom{n}{2} N^{c - 2}$ events $A_S$ and at most $d_{BB} = \binom{N}{n}$ events $B_{T'}$.

  Check the Asymmetric Lovász Local Lemma conditions:
  - For $A_S$: by (1) and (2),
    $$2 x_A d_{AA} + 2 x_B d_{AB} \;\le\; 4 \binom{c}{2} p^{\binom{c}{2}} N^{c - 2} + \frac{1}{2} \;=\; \frac{c(c - 1) p}{4} \cdot \Big(8 p^{\binom{c}{2} - 1} N^{c - 2}\Big) + \frac{1}{2} \;\le\; \frac{1}{8} + \frac{1}{2} \;=\; \frac{5}{8} \;<\; \ln 2.$$
    Therefore,
    $$x_A (1 - x_A)^{d_{AA}} (1 - x_B)^{d_{AB}} \;\ge\; 2 p^{\binom{c}{2}} e^{-5/8} \;>\; p^{\binom{c}{2}} = \mathbb{P}(A_S).$$
  - For $B_T$: by (2), $2 x_B d_{BB} \le 1/2$ and
    $$2 x_A d_{BA} \;\le\; 4 p^{\binom{c}{2}} \frac{n(n - 1)}{2} N^{c - 2} \;=\; \frac{p n(n - 1)}{4} \cdot \Big(8 p^{\binom{c}{2} - 1} N^{c - 2}\Big) \;\le\; \frac{p n(n - 1)}{4}.$$
    Using $\mathbb{P}(B_T) = (1 - p)^{\binom{n}{2}} \le \exp(-p n(n - 1)/2)$, $\binom{N}{n} \le N^n$, $\ln(4 e^{1/2}) = \ln 4 + 1/2 < 2$, and (3), we obtain
    $$x_B (1 - x_A)^{d_{BA}} (1 - x_B)^{d_{BB}} \;\ge\; \frac{1}{4 N^n} \exp\!\left(-\frac{p n(n - 1)}{4} - \frac{1}{2}\right) \;\ge\; \exp\!\left(-\frac{p n(n - 1)}{2}\right) \;\ge\; \mathbb{P}(B_T).$$
  By the Asymmetric Lovász Local Lemma, with positive probability no event $A_S$ or $B_T$ occurs, so $R(K_c, K_n) > N$.

  For the asymptotic specialization, set $N := \left\lfloor \left(\frac{n}{10 c \ln n}\right)^{\frac{c + 1}{2}} \right\rfloor$ and $p := \frac{5 \ln N}{n}$. Since $c \ge 3$ implies $\frac{5(c + 1)}{2} \le \frac{10 c}{3}$ and $\ln N \le \frac{c + 1}{2} \ln n$, we have $p \le \frac{10 c \ln n}{3 n}$. For all $n \ge n_1(c)$ sufficiently large so that $N \ge n$, $\frac{n - 5}{4} \ln N \ge 2$, and $\frac{10 c \ln n}{3 n} \le \frac{1}{2 c(c - 1)}$:
  - Condition (1) holds immediately.
  - Condition (3) holds since $\frac{p n(n - 1)}{4} = \frac{5(n - 1)}{4} \ln N = n \ln N + \frac{n - 5}{4} \ln N \ge n \ln N + 2$.
  - Condition (2) holds since $\binom{c}{2} - 1 = \frac{(c - 2)(c + 1)}{2} \ge 2$ and $p \cdot N^{\frac{2}{c + 1}} \le \frac{10 c \ln n}{3 n} \cdot \frac{n}{10 c \ln n} = \frac{1}{3}$, whence
    $$8 \, p^{\binom{c}{2} - 1} N^{c - 2} \;=\; 8 \left(p \cdot N^{\frac{2}{c + 1}}\right)^{\frac{(c - 2)(c + 1)}{2}} \;\le\; 8 \left(\frac{1}{3}\right)^2 \;=\; \frac{8}{9} \;<\; 1.$$
  $\square$

---

## Theorem 1: Exact Diagonal Ramsey Equality for Fixed $\widehat{K}_{n, 2}$ Plus Arbitrary Pendant Stars

**Theorem 1.** Let $n \ge 7$ and $t \ge 1$ be integers. Let $G$ be any fixed graph on $n + 1 + t$ vertices obtained from $K_n$ by adding:
1. one vertex $v^*$ adjacent to two distinct vertices $x_1, x_2 \in V(K_n)$ (forming $\widehat{K}_{n, 2}$), and
2. $t$ additional pendant edges attached to a nonempty subset $Z_{\mathrm{star}} \subseteq V(K_n)$ (so each of the $t$ new leaves has degree $1$ in $G$ and its unique neighbor lies in $Z_{\mathrm{star}}$; $Z_{\mathrm{star}}$ may intersect $\{x_1, x_2\}$ arbitrarily).

Let $p' := |Z_{\mathrm{star}} \cup \{x_1, x_2\}| \ge 2$. If
$$2 t + p' \;\le\; n - 3,$$
then
$$R(G) \;=\; R(K_n) \;\le\; R(H_{n, t + 2}).$$
*(In particular, $R(G) = R(K_n)$ holds for every fixed distribution of $t \le \lfloor (n - 5)/3 \rfloor$ pendant edges on $\widehat{K}_{n, 2}$, and when $Z_{\mathrm{star}} \subseteq \{x_1, x_2\}$ it holds for all $t \le \lfloor (n - 5)/2 \rfloor$.)*

### Proof of Theorem 1

Since $K_n \subseteq G$, we have $R(G) \ge R(K_n)$. Note also that $e(G) = \binom{n}{2} + t + 2$ with $t + 2 \le (n - 1)/2 < n$, so $R(K_n) \le R(H_{n, t + 2})$ by monotonicity.

Suppose for contradiction that $N := R(K_n)$ admits a Red/Blue edge-coloring of $K_N$ with **no monochromatic copy of $G$**. We first establish a structural dichotomy for any monochromatic $K_n$.

**Lemma 1.1 (Red Clique Dichotomy).** Let $A \subseteq V(K_N)$ induce a Red $K_n$, and let $B \subseteq V(K_N) \setminus A$ be any subset. Define
$$H := \{a \in A : |N_R(a) \cap B| \ge t + 1\}, \qquad A' := A \setminus H.$$
Then one of the following holds:
- **(Type 1)** $H = A$ (i.e., $A' = \emptyset$) and every vertex $v \in B$ has $|N_R(v) \cap A| \le 1$.
- **(Type 2a)** $|H| \le p' - 1$, so $|A'| \ge n - p' + 1 \ge 6$ and every $a \in A'$ has $|N_R(a) \cap B| \le t$.
- **(Type 2b)** $p' \le |H| \le n - 1$, so $A' \ne \emptyset$, every $a \in A'$ has $|N_R(a) \cap B| \le t$, and every $v \in B$ has $|N_R(v) \cap H| \le 1$.

*Proof of Lemma 1.1.* If $|H| \le p' - 1$, we are in Type 2a (note $n - p' + 1 \ge 2t + 4 \ge 6$). Suppose instead that $|H| \ge p'$. If some vertex $v \in B$ had at least $2$ Red neighbors $y_1, y_2 \in H$, we could embed $G$ in Red as follows: map $x_1 \mapsto y_1$, $x_2 \mapsto y_2$, map the remaining $p' - 2$ vertices of $Z_{\mathrm{star}} \setminus \{x_1, x_2\}$ injectively into $H \setminus \{y_1, y_2\}$ (possible since $|H| \ge p'$), map $V(K_n) \setminus (Z_{\mathrm{star}} \cup \{x_1, x_2\})$ injectively into the remaining $n - p'$ vertices of $A$, and map $v^* \mapsto v$. Every vertex of $Z_{\mathrm{star}}$ is mapped into $H$, hence has at least $t + 1$ Red neighbors in $B$ and therefore at least $t$ Red neighbors in $B \setminus \{v\}$. Since the sum of pendant degrees over $Z_{\mathrm{star}}$ is $t$, we greedily assign $t$ distinct Red neighbors in $B \setminus \{v\}$ to the $t$ leaves of $G$, producing a Red copy of $G$, contradiction. Thus every $v \in B$ has $|N_R(v) \cap H| \le 1$. If $H = A$, this is Type 1; if $p' \le |H| \le n - 1$, this is Type 2b. $\square$

**Lemma 1.2 (Blue Embedding Lemma).** Let $A_1 \subseteq V(K_N)$ be a Red $K_n$, let $B_1 \subseteq V(K_N) \setminus A_1$, and let $a_1 \in A_1$ satisfy:
- if $A_1$ is Type 1 (with respect to $V(K_N) \setminus A_1$), $a_1 \in A_1$ is arbitrary and $B_1 = V(K_N) \setminus A_1$;
- if $A_1$ is Type 2a or Type 2b (with respect to $V(K_N) \setminus A_1$), $a_1 \in A_1'$ and $B_1 = (V(K_N) \setminus A_1) \setminus N_R(a_1)$.

Suppose $Q \subseteq V(K_N)$ is a Blue $K_n$ such that $a_1 \in Q$ and $S' := Q \setminus \{a_1\} \subseteq B_1$. Then $K_N$ contains a Blue copy of $G$.

*Proof of Lemma 1.2.* Note that $|S'| = n - 1$ and $S'$ is disjoint from $A_1$. We find a subset $W \subseteq A_1 \setminus \{a_1\}$ of size $m'$ and a set $U \subseteq S'$ of at least $p'$ vertices such that every $u \in U$ has Blue degree $d_B(u, W) \ge \max(t + 1, \lceil (m' + 1)/2 \rceil)$ into $W$. Once such $W$ and $U$ exist, we embed $G$ in Blue as follows: map $Z_{\mathrm{star}} \cup \{x_1, x_2\}$ injectively into $U$ (possible since $|U| \ge p'$), and map the remaining $n - p'$ vertices of $K_n$ bijectively onto $Q \setminus \mathrm{im}(Z_{\mathrm{star}} \cup \{x_1, x_2\})$. Since the images $u_1, u_2 \in U$ of $x_1, x_2$ each have at least $\lceil (m' + 1)/2 \rceil$ Blue neighbors in $W$ and $|W| = m'$, they share at least
$$2 \left\lceil \frac{m' + 1}{2} \right\rceil - m' \;\ge\; 1$$
common Blue neighbor $w^* \in W$. Map $v^* \mapsto w^*$. Every vertex $u \in U$ still has at least $(t + 1) - 1 = t$ Blue neighbors in $W \setminus \{w^*\}$, so we greedily assign $t$ distinct vertices of $W \setminus \{w^*\}$ to the $t$ pendant leaves of $G$. This produces a Blue copy of $G$.

It remains to verify the existence of $W$ and $U$ in all three types (recall $p' \ge 2$, $t \ge 1$, and $2t + p' \le n - 3$, so $n - p' \ge 2t + 3 \ge 5$):

- **Case Type 1:** Set $W := A_1 \setminus \{a_1\}$, so $m' = n - 1$. Every $u \in S'$ has at most $1$ Red neighbor in $W$, so $d_B(u, W) \ge n - 2$ for ALL $u \in S'$. Since $2t \le n - 5$ gives $t + 1 \le (n - 3)/2 \le n - 2$ and $\lceil n/2 \rceil \le n - 2$ (as $n \ge 4$), we take $U := S'$ ($|U| = n - 1 \ge p'$).

- **Case Type 2a:** Set $W := A_1' \setminus \{a_1\}$, so $m' = |A_1'| - 1 \ge n - p' \ge 5$. Every $w \in W$ has at most $t$ Red neighbors in $S'$, so the total number $E_R$ of Red edges between $S'$ and $W$ satisfies $E_R \le m' t$.
  Since $2t \le n - p' - 3 \le m' - 3$, we have $t + 1 \le (m' - 1)/2 < \lceil (m' + 1)/2 \rceil$, so $\max(t + 1, \lceil (m' + 1)/2 \rceil) = \lceil (m' + 1)/2 \rceil$.
  A vertex $u \in S'$ fails to satisfy $d_B(u, W) \ge \lceil (m' + 1)/2 \rceil$ iff $d_R(u, W) \ge m' - \lceil (m' + 1)/2 \rceil + 1 = \lfloor (m' + 1)/2 \rfloor \ge m'/2$.
  Let $q$ be the number of failing vertices in $S'$. Then
  $$q \cdot \frac{m'}{2} \;\le\; q \cdot \left\lfloor \frac{m' + 1}{2} \right\rfloor \;\le\; E_R \;\le\; m' t \implies q \;\le\; 2t.$$
  Hence the number of good vertices is
  $$|U| \;=\; (n - 1) - q \;\ge\; n - 1 - 2t \;\ge\; p' + 2 \;>\; p'.$$

- **Case Type 2b:** Set $W := A_1 \setminus \{a_1\} = H \cup (A_1' \setminus \{a_1\})$, so $m' = n - 1$. Every $u \in S'$ has at most $1$ Red neighbor in $H$, and every $w \in A_1' \setminus \{a_1\}$ has at most $t$ Red neighbors in $S'$. Since $|H| \ge p'$, we have $|A_1' \setminus \{a_1\}| = n - 1 - |H| \le n - 1 - p'$, so
  $$E_R \;\le\; (n - 1) + (n - p' - 1) t.$$
  Since $2t \le n - p' - 3 \le n - 5$, we have $t + 1 \le (n - 3)/2 < \lceil n/2 \rceil$, so $\max(t + 1, \lceil (m' + 1)/2 \rceil) = \lceil n/2 \rceil$.
  A vertex $u \in S'$ fails to satisfy $d_B(u, W) \ge \lceil n/2 \rceil$ iff $d_R(u, W) \ge (n - 1) - \lceil n/2 \rceil + 1 = \lfloor n/2 \rfloor$.
  If $q \ge n - p'$ vertices of $S'$ failed, then using $\lfloor n/2 \rfloor \ge (n - 1)/2$ and $t \le (n - p' - 3)/2$:
  $$E_R \;\ge\; (n - p') \left\lfloor \frac{n}{2} \right\rfloor \;\ge\; (n - p') \frac{n - 1}{2}.$$
  On the other hand,
  $$(n - p') \frac{n - 1}{2} - \big((n - 1) + (n - p' - 1) t\big) \;>\; (n - p') \frac{n - 1}{2} - (n - 1) - (n - p') \frac{n - p' - 3}{2}$$
  $$=\; (n - p') \frac{p' + 2}{2} - (n - 1) \;=\; \frac{p'(n - p' - 2) + 2}{2} \;>\; 0,$$
  since $p' \ge 2$ and $n - p' - 2 \ge 2t + 1 \ge 3 > 0$. Contradiction! Therefore $q \le n - p' - 1$, so $|U| = (n - 1) - q \ge p'$. $\square$

We now construct a sequence of vertex-disjoint Red $K_n$'s $A_1, A_2, \dots, A_{n - 1}$ and nested remainders $V(K_N) = B_0 \supset B_1 \supset \dots \supset B_{n - 1}$ inductively.

At step $1$: since $N = R(K_n)$, $K_N$ contains a monochromatic $K_n$; without loss of generality (by Red/Blue symmetry) it is a Red $K_n$, denoted $A_1$. Apply Lemma 1.1 to $(A_1, V(K_N) \setminus A_1)$:
- If $A_1$ is Type 1, set $B_1 := V(K_N) \setminus A_1$ (and we leave $a_1 \in A_1$ to be chosen later).
- If $A_1$ is Type 2a or Type 2b, pick an arbitrary vertex $a_1 \in A_1'$ and set $B_1 := (V(K_N) \setminus A_1) \setminus N_R(a_1)$.

Inductively, suppose for some $k \in \{1, \dots, n - 1\}$ we have found vertex-disjoint Red $K_n$'s $A_1, \dots, A_k$ and subsets $B_0 \supset B_1 \supset \dots \supset B_k$ such that for each $i \in \{1, \dots, k\}$:
- $A_i \subseteq B_{i - 1}$;
- applying Lemma 1.1 to $(A_i, B_{i - 1} \setminus A_i)$ classifies $A_i$ as Type 1 (in which case $B_i := B_{i - 1} \setminus A_i$ and every vertex of $B_i$ has at most $1$ Red neighbor in $A_i$) or Type 2a/2b (in which case we have fixed $a_i \in A_i'$ and set $B_i := (B_{i - 1} \setminus A_i) \setminus N_R(a_i)$, so every vertex of $B_i$ is Blue-adjacent to $a_i$ and $|B_{i - 1} \setminus B_i| \le n + t$).

In all cases, $|B_k| \ge N - k(n + t)$.

**Claim 1.3.** $B_k$ contains **no Blue $K_{n - k}$**.

*Proof of Claim 1.3.* Suppose $S \subseteq B_k$ is a Blue $K_{n - k}$. We extend $S$ to a Blue $K_n$ $Q$ by choosing one vertex $a_i \in A_i$ for each Type-1 index $i \in \{1, \dots, k\}$ (keeping the already-fixed $a_i \in A_i'$ for each Type-2 index $i$) in **reverse order** $i = k, k - 1, \dots, 1$:
- Suppose we are at a Type-1 index $i \in \{1, \dots, k\}$, and we have already assembled the set $Q_{> i} := S \cup \{a_j : i < j \le k\} \subseteq B_i$ (size $n - i \le n - 1$) together with the fixed Type-2 vertices $T_{< i} := \{a_j : 1 \le j < i,\; A_j \text{ is Type 2}\}$.
- Every vertex $a_j \in T_{< i}$ is Blue-adjacent to ALL of $A_i$ (because $A_i \subseteq B_{i - 1} \subseteq B_j$, and $a_j$ is completely Blue to $B_j$).
- Every vertex $v \in Q_{> i} \subseteq B_i$ has at most $1$ Red neighbor in $A_i$ (because $A_i$ is Type 1 with respect to $B_{i - 1} \setminus A_i \supseteq B_i$).
- Since $|Q_{> i}| = n - i \le n - 1 < n = |A_i|$, at least one vertex $a_i \in A_i$ has zero Red edges to $Q_{> i}$, hence is Blue-adjacent to all of $Q_{> i} \cup T_{< i}$.

After processing all $i = k, \dots, 1$, the resulting set $Q = S \cup \{a_1, \dots, a_k\}$ is a Blue $K_n$ with $a_1 \in Q$ and $Q \setminus \{a_1\} \subseteq B_1$. By Lemma 1.2, $K_N$ contains a Blue copy of $G$, contradiction! $\square$

**Closing the induction:**
- For each $k \in \{1, \dots, n - 2\}$, iterating Lemma 0.2 (BEFS Theorem 1) $k$ times gives
  $$R(K_n, K_n) - R(K_n, K_{n - k}) \;\ge\; k(2n - 3).$$
  Since $2t + p' \le n - 3$ and $p' \ge 2$, we have $t \le (n - 5)/2 < n - 3$, hence $n + t \le 2n - 3$, so
  $$|B_k| \;\ge\; R(K_n) - k(n + t) \;\ge\; R(K_n, K_{n - k}).$$
  Because $B_k$ has no Blue $K_{n - k}$ (Claim 1.3), $B_k$ MUST contain a Red $K_n$, which we take as $A_{k + 1}$.
- When we reach $k = n - 1$, iterating Lemma 0.2 $(n - 2)$ times from $R(K_n, K_2) = n$ yields
  $$R(K_n) \;\ge\; n + (n - 2)(2n - 3) \;=\; 2n^2 - 6n + 6.$$
  Since $t \le (n - 5)/2$, we have
  $$|B_{n - 1}| \;\ge\; R(K_n) - (n - 1)(n + t) \;\ge\; (2n^2 - 6n + 6) - (n - 1)\frac{3n - 5}{2} \;=\; \frac{n^2 - 4n + 7}{2} \;>\; 0$$
  for all integers $n$ (discriminant $16 - 28 = -12 < 0$). Thus $B_{n - 1}$ is nonempty, so it contains a Blue $K_1 = K_{n - (n - 1)}$, contradicting Claim 1.3!

This contradiction completes the proof that $R(G) = R(K_n)$. $\square$

---

## Theorem 2: Small-Deficiency Clique-Attachment Absorption ($K_{n - s} \cup W$)

### Theorem 2A (Deterministic Master Absorption Bound)

**Theorem 2A.** Let $n \ge 4$, $1 \le s \le n - 2$, and let $G$ be a graph with vertex partition $V(G) = X \sqcup W$ ($|X| = n - s$, $|W| = w \ge 1$) satisfying:
1. Every connected component of $G[W]$ has neighbors in at most one vertex of $X$. Let $Z := N_G(W) \cap X$, and assume $1 \le p := |Z| \le n - s - 1$. For each $z \in Z$, let $W_z$ denote the union of components of $G[W]$ having a neighbor at $z$, and let $W_0$ denote the union of components of $G[W]$ with no neighbors in $X$.
2. $G[W]$ admits a proper $2$-coloring $W = L \sqcup R$ (both $L$ and $R$ independent in $G$) such that $N_G(X) \cap W \subseteq L$. Set $\ell := |L|$ and $r := |R| = w - \ell$.
3. Let $k$ be any integer with $\max(n - s, p + \ell) \le k \le n$, and set
   $$M := w + \max_{z \in Z} R(W_z, G), \qquad M_0 := \begin{cases} 0 & \text{if } W_0 = \emptyset, \\ R(W_0, G) & \text{if } W_0 \ne \emptyset. \end{cases}$$

Then
$$R(G) \;\le\; \max\!\left\{\; R(K_k, K_k),\;\; k + w + M_0,\;\; \max_{1 \le j \le n - s - 2}\!\Big(R(K_k, K_{n - s - j}) + j k + (\ell + j)(M - 1)\Big),\;\; (n - s - 1) k + (\ell + n - s - 1)(M - 1) + 1 + r \;\right\}$$
*(with the convention that the maximum over $1 \le j \le n - s - 2$ is omitted when $n - s = 2$).*

### Proof of Theorem 2A

Let $N$ equal the right-hand side of the stated bound, and suppose for contradiction that $K_N$ admits a Red/Blue edge-coloring with **no monochromatic copy of $G$**. Note $M \ge w + 1 \ge 2$, so $M - 1 \ge 1$.

**Claim 2.1 (Red-Neighborhood Bound).** Let $A \subseteq V(K_N)$ induce a Red $K_k$, and let $U \subseteq V(K_N) \setminus A$ be any subset. Then at most $p - 1$ vertices $a \in A$ satisfy $|N_R(a) \cap U| \ge M$.

*Proof of Claim 2.1.* Suppose $p$ distinct vertices $a_1, \dots, a_p \in A$ satisfy $|N_R(a_i) \cap U| \ge M = w + \max_{z \in Z} R(W_z, G)$. Write $Z = \{z_1, \dots, z_p\}$. Map $z_i \mapsto a_i$ and map $X \setminus Z$ injectively into $A \setminus \{a_1, \dots, a_p\}$ (possible since $k \ge n - s = |X|$). We embed $W_{z_1}, \dots, W_{z_p}$ greedily inside $U$: at step $i \in \{1, \dots, p\}$, at most $\sum_{q < i} |W_{z_q}| < w$ vertices of $U$ have been used, so removing them from $N_R(a_i) \cap U$ leaves at least $M - w \ge R(W_{z_i}, G)$ vertices, all Red-adjacent to $a_i$. Since $K_N$ has no Blue $G$, this subset contains a Red copy of $W_{z_i}$. Finally, if $W_0 \ne \emptyset$, the vertices of $V(K_N)$ outside $A$ and the already-embedded copies of $W_{z_1}, \dots, W_{z_p}$ number at least $N - k - w \ge M_0 = R(W_0, G)$, hence contain a Red copy of $W_0$. Together with $X \subseteq A$, this forms a Red copy of $G$, contradiction. $\square$

We now inductively construct vertex-disjoint Red $K_k$'s $A_1, \dots, A_{n - s - 1}$, a subset $L_1 \subseteq A_1$ of size $\ell$, vertices $a_i \in A_i$ ($i = 1, \dots, n - s - 1$, with $a_1 \notin L_1$), and nested sets $V(K_N) = B_0 \supset B_1 \supset \dots \supset B_{n - s - 1}$ such that for every $j \in \{1, \dots, n - s - 1\}$:
1. $A_j \subseteq B_{j - 1}$;
2. $\{a_1, \dots, a_j\}$ induces a Blue $K_j$;
3. every vertex of $L_1$ is Blue-adjacent to every vertex of $\{a_2, \dots, a_j\} \cup B_j$;
4. every vertex of $\{a_1, \dots, a_j\}$ is Blue-adjacent to every vertex of $B_j$;
5. $|V(K_N) \setminus B_j| \le j k + (\ell + j)(M - 1)$.

**Step $j = 1$:** Since $N \ge R(K_k, K_k)$, $K_N$ contains a monochromatic $K_k$; WLOG it is a Red $K_k$, denoted $A_1$. By Claim 2.1 applied to $(A_1, V(K_N) \setminus A_1)$, the set $A_1' = \{a \in A_1 : |N_R(a) \cap (V(K_N) \setminus A_1)| \le M - 1\}$ has size at least $k - (p - 1) = k - p + 1 \ge \ell + 1$. Choose a subset $C_1 \subseteq A_1'$ of size $\ell + 1$, pick $a_1 \in C_1$, set $L_1 := C_1 \setminus \{a_1\}$, and define
$$B_1 := (V(K_N) \setminus A_1) \setminus \bigcup_{u \in C_1} N_R(u).$$
Then properties (1)–(5) hold for $j = 1$, since $|V(K_N) \setminus B_1| \le k + (\ell + 1)(M - 1)$.

**Claim 2.2 (Forbidden Blue Cliques in $B_j$).** For every $j \in \{1, \dots, n - s - 1\}$, $B_j$ contains **no Blue $K_{n - s - j}$**.

*Proof of Claim 2.2.* Notice first that by property (5) and the fourth branch of the definition of $N$:
$$|B_j| \;\ge\; N - j k - (\ell + j)(M - 1) \;\ge\; (n - s - 1 - j)(k + M - 1) + 1 + r \;\ge\; (n - s - j) + r.$$
Suppose $S \subseteq B_j$ is a Blue $K_{n - s - j}$. Set $X_{\mathrm{blue}} := S \cup \{a_1, \dots, a_j\}$. By properties (2) and (4), $X_{\mathrm{blue}}$ is a Blue $K_{n - s}$. Note that $S \cup \{a_2, \dots, a_j\}$ has size $n - s - 1 \ge p$, and by property (3) every vertex of $L_1$ is Blue-adjacent to all of $S \cup \{a_2, \dots, a_j\}$ and to all of $B_j \setminus S$. We embed $G$ in Blue as follows:
- map $Z$ injectively into $S \cup \{a_2, \dots, a_j\}$, and map $X \setminus Z$ bijectively onto the remaining vertices of $X_{\mathrm{blue}}$ (so $a_1$ receives a vertex of $X \setminus Z$, which has no neighbors in $W$);
- map $L$ bijectively onto $L_1$;
- map $R$ injectively into $B_j \setminus S$ (possible since $|B_j \setminus S| = |B_j| - (n - s - j) \ge r = |R|$).
Because $L$ and $R$ are independent in $G$ and $N_G(X) \cap W \subseteq L$, every edge of $G$ lies inside $X$, between $Z$ and $L$, or between $L$ and $R$; all of these are Blue, and $X_{\mathrm{blue}}, L_1, B_j \setminus S$ are pairwise disjoint. This gives a Blue copy of $G$, contradiction! $\square$

**Inductive step $j \to j + 1$ ($1 \le j \le n - s - 2$):** By property (5) and the third branch of the definition of $N$,
$$|B_j| \;\ge\; N - j k - (\ell + j)(M - 1) \;\ge\; R(K_k, K_{n - s - j}).$$
By Claim 2.2, $B_j$ contains no Blue $K_{n - s - j}$, so $B_j$ must contain a Red $K_k$, which we take as $A_{j + 1} \subseteq B_j$. By Claim 2.1 applied to $(A_{j + 1}, B_j \setminus A_{j + 1})$, there exists $a_{j + 1} \in A_{j + 1}$ with $|N_R(a_{j + 1}) \cap (B_j \setminus A_{j + 1})| \le M - 1$ (since $k - p + 1 \ge 1$). Set
$$B_{j + 1} := (B_j \setminus A_{j + 1}) \setminus N_R(a_{j + 1}).$$
Since $A_{j + 1} \subseteq B_j$, properties (1)–(4) are preserved for $j + 1$, and $|B_j \setminus B_{j + 1}| \le k + (M - 1)$, preserving (5).

**Final contradiction at $j = n - s - 1$:** By property (5) and the fourth branch of $N$, $|B_{n - s - 1}| \ge 1 + r \ge 1$, so $B_{n - s - 1}$ is nonempty and hence contains a Blue $K_1 = K_{n - s - (n - s - 1)}$, contradicting Claim 2.2! $\square$

---

### Corollary 2B (Rooted Forests on $K_{n - s}$ for Every Fixed $s \ge 4$, and $s = 3$ with Mild Attachment Bound)

**Corollary 2B.** Fix an integer $s \ge 4$. Then there exists a threshold $n_0(s)$ such that for every $n \ge n_0(s)$, every $0 \le t < n$, and every graph $G$ with $m = \binom{n}{2} + t$ edges and **no isolated vertices**, containing a clique $X = K_{n - s}$ such that:
1. $W := G - X$ is a forest in which every connected component has neighbors in at most one vertex of $X$, with $1 \le p := |N_G(W) \cap X| \le n - s - 1$, and
2. $W$ admits a proper $2$-coloring $W = L \sqcup R$ with $N_G(X) \cap W \subseteq L$ and $p + \ell \le n - 1$, where $\ell := |L|$ *(note: a proper $2$-coloring with $N_G(X) \cap W \subseteq L$ always exists whenever each attached tree component of $W$ sends only one edge to $X$, by placing vertices at odd distance from $X$ in $L$ and one bipartition class of each unattached tree in $L$; the size bound $p + \ell \le n - 1$ is a separate assumption)*,
we have
$$R(G) \;<\; R(K_n) \;\le\; R(H_{n, t}).$$
*(Moreover, the same conclusion holds for $s = 3$ whenever $(\ell + 1) w_{\max} \le \frac{1}{2 \cdot 10^6} \frac{n^2}{(\ln n)^3}$, where $w_{\max} := \max_{z \in Z} |W_z|$.)*

*Proof of Corollary 2B.* Notice that $G$ has $e(W) + e(W, X) = m - \binom{n - s}{2} = s n - \binom{s + 1}{2} + t$ edges outside $X$. Because $G$ has no isolated vertices, every unattached component $T$ of $W_0$ has $e(T) \ge 1$ and hence $|V(T)| \le 2 e(T)$, while every attached tree component $T$ of $W \setminus W_0$ has $e(T, X) \ge 1$ and hence $|V(T)| = e(T) + 1 \le e(T) + e(T, X)$. Summing over all components of $W$ gives
$$w = |W| \;\le\; 2\big(e(W) + e(W, X)\big) \;=\; 2\left(s n - \binom{s + 1}{2} + t\right) \;\le\; 2(s + 1) n.$$
Apply Theorem 2A with $k := n - 1$ (valid since $\max(n - s, p + \ell) \le n - 1$).
By Lemma 0.3 (Chvátal's theorem), for every $z \in Z$ (noting $1 \le |W_z| \le w_{\max}$ and $n - s + w - 1 \le (2s + 3) n - 1$):
$$R(W_z, G) \;\le\; R(W_z, K_{n - s + w}) \;\le\; (|W_z| - 1)(n - s + w - 1) + 1 \;\le\; (w_{\max} - 1)\big((2s + 3) n - 1\big) + 1.$$
Therefore, for all $w_{\max} \ge 1$ (checking $w_{\max} = 1$ gives $M = w + 1 \le 2(s + 1) n + 1 \le (2s + 3) n$, and $w_{\max} \ge 2$ gives $M \le 2(s + 1) n + (w_{\max} - 1)(2s + 3) n - (w_{\max} - 2) \le (2s + 3) w_{\max} n$):
$$M \;=\; w + \max_{z \in Z} R(W_z, G) \;\le\; (2s + 3) w_{\max} n \;\le\; 2(s + 1)(2s + 3) n^2.$$
Separately, for $W_0$ (if nonempty), Lemma 0.3 gives
$$M_0 \;=\; R(W_0, G) \;\le\; R(W_0, K_{n - s + w}) \;\le\; w (n + w) \;\le\; 2(s + 1)(2s + 3) n^2.$$
We verify that every term in the maximum of Theorem 2A is strictly less than $R(K_n)$ for all $n \ge n_0(s)$:
1. $R(K_{n - 1}, K_{n - 1}) \le R(K_n) - (4n - 8) < R(K_n)$ (Lemma 0.2 applied twice).
2. $k + w + M_0 = O_s(n^2) < 2^{n / 2} \le R(K_n)$ (Erdős 1947).
3. Last term: $(n - s - 1)(n - 1) + (\ell + n - s - 1)(M - 1) + 1 + r = O_s(n^3) < 2^{n / 2} \le R(K_n)$.
4. Middle terms ($1 \le j \le n - s - 2$): by Lemma 0.1 (superadditivity) and monotonicity,
   $$R(K_n) - R(K_{n - 1}, K_{n - s - j}) \;\ge\; R(K_n, K_n) - R(K_n, K_{n - s - j}) \;\ge\; R(K_n, K_{s + j + 1}) - 1 \;\ge\; R(K_n, K_{s + 2}) - 1.$$
   Meanwhile, $j k + (\ell + j)(M - 1) \le n^2 + 2 n M \le 5(s + 1)(2s + 3) n^3$.
   For $s \ge 4$, $s + 2 \ge 6$, so by Lemma 0.4,
   $$R(K_n, K_{s + 2}) - 1 \;\ge\; R(K_6, K_n) - 1 \;\ge\; \left(\frac{n}{60 \ln n}\right)^{7/2} - 1 \;>\; 5(s + 1)(2s + 3) n^3$$
   for all $n \ge n_0(s)$.
   For $s = 3$:
   - At $j = 1$: since $2s + 3 = 9$, we have $M \le 9 w_{\max} n$, so $k + (\ell + 1)(M - 1) \le n + 9 (\ell + 1) w_{\max} n$. By Lemma 0.4, $R(K_n, K_5) - 1 \ge \left(\frac{n}{50 \ln n}\right)^3 - 1 = \frac{8 \cdot 10^{-6} n^3}{(\ln n)^3} - 1$. When $(\ell + 1) w_{\max} \le \frac{1}{2 \cdot 10^6} \frac{n^2}{(\ln n)^3}$, the left-hand side is at most $n + \frac{4.5 \cdot 10^{-6} n^3}{(\ln n)^3}$, which is strictly smaller than $\frac{8 \cdot 10^{-6} n^3}{(\ln n)^3} - 1$ for all sufficiently large $n$.
   - At $2 \le j \le n - 5$: $s + j + 1 \ge 6$, so $R(K_n, K_{s + j + 1}) - 1 \ge R(K_6, K_n) - 1 \ge \left(\frac{n}{60 \ln n}\right)^{7/2} - 1 > n^2 + 2 n M = O(n^3)$ for all sufficiently large $n$, with no restriction on $\ell$ or $w_{\max}$. $\square$

---

### Corollary 2C (Strict Absorption at $s = 2$ for Brooms / Double-Stars with Full Edge Budget $m = \binom{n}{2} + t$)

**Corollary 2C.** Let $n \ge 5$, $d \ge 1$, and let $G = K_{n - 2} \cup B_d$ be the graph obtained from $K_{n - 2}$ by attaching a star $K_{1, d}$ via a single edge between one vertex $z \in K_{n - 2}$ and the center $u$ of $K_{1, d}$ (so $v(G) = n - 1 + d$ and $e(G) = \binom{n - 2}{2} + 1 + d$; for $d = 2n - 4 + t$ with $0 \le t < n$, we have $e(G) = \binom{n}{2} + t$).
Then
$$R(G) \;\le\; \max\!\left\{\; R(K_{n - 1}, K_{n - 1}),\;\; 2n + 2d - 2,\;\; \max_{1 \le j \le n - 4}\!\Big(R(K_{n - 1}, K_{n - 2 - j}) + j\big((n - 1) + (n - 2) d\big)\Big),\;\; (n - 3)\big((n - 1) + (n - 2) d\big) + 1 + d \;\right\}.$$
In particular, for all sufficiently large $n$ and EVERY $0 \le t < n$ (taking $d = 2n - 4 + t$),
$$R(K_{n - 2} \cup B_{2n - 4 + t}) \;<\; R(K_n) \;\le\; R(H_{n, t}).$$

*Proof of Corollary 2C.* Let $N$ be the right-hand side of the displayed bound, and suppose $K_N$ has a Red/Blue edge-coloring with no monochromatic $G$. We construct vertex-disjoint Red $K_{n - 1}$'s $A_1, \dots, A_{n - 3}$ and nested sets $V(K_N) = B_0 \supset B_1 \supset \dots \supset B_{n - 3}$ such that for each $j \in \{1, \dots, n - 3\}$: $A_j \subseteq B_{j - 1}$, every edge between $A_j$ and $B_j$ is Blue, and $|B_{j - 1} \setminus B_j| \le (n - 1) + (n - 2) d$.

At step $1$, $N \ge R(K_{n - 1}, K_{n - 1})$ gives a monochromatic $K_{n - 1}$, WLOG Red $A_1$. At step $j \ge 1$, given a Red $K_{n - 1}$ $A_j \subseteq B_{j - 1}$, set
$$H_j := \{v \in B_{j - 1} \setminus A_j : N_R(v) \cap A_j \ne \emptyset\}.$$
- Every $v \in H_j$ has at most $d - 1$ Red neighbors in $V(K_N) \setminus A_j$: otherwise, picking a Red neighbor $a \in N_R(v) \cap A_j$, removing one vertex of $A_j \setminus \{a\}$ leaves a Red $K_{n - 2}$ containing $a$, which together with $v$ and $d$ Red neighbors of $v$ in $V(K_N) \setminus A_j$ forms a Red copy of $G$.
- Consequently, the Red subgraph induced on $H_j$ has maximum degree at most $d - 1$. By greedy independent-set selection (repeatedly picking a vertex and deleting its at most $d - 1$ Red neighbors), $H_j$ contains a Blue clique of size at least $\lceil |H_j| / d \rceil$.
- If $|H_j| \ge (n - 2) d + 1$, then passing to a subset gives a Blue clique $Q \subseteq H_j$ of size **exactly** $n - 1$. Pick any $u_0 \in Q$; then $Q \setminus \{u_0\}$ is a Blue $K_{n - 2}$ completely Blue to $u_0$. Since $u_0 \in H_j$, $u_0$ has at most $d - 1$ Red neighbors in $V(K_N) \setminus A_j$, hence at least
  $$N - |A_j| - |Q| - (d - 1) \;=\; N - 2(n - 1) - (d - 1) \;=\; N - 2n - d + 3 \;\ge\; d + 1 \;>\; d$$
  Blue neighbors in $V(K_N) \setminus (A_j \cup Q)$ (as $N \ge 2n + 2d - 2$), forming a Blue copy of $G$, contradiction!
- Thus $|H_j| \le (n - 2) d$. Setting $B_j := (B_{j - 1} \setminus A_j) \setminus H_j$ ensures that all edges between $A_j$ and $B_j$ are Blue and $|B_{j - 1} \setminus B_j| \le (n - 1) + (n - 2) d$.

For any $1 \le j \le n - 3$, note $|B_j| \ge N - j((n - 1) + (n - 2) d) \ge (n - 3 - j)((n - 1) + (n - 2) d) + 1 + d \ge (n - 2 - j) + d$ (from the fourth branch of $N$). If $B_j$ contained a Blue $K_{n - 2 - j}$ $S$, pick $a_i \in A_i$ ($i = 1, \dots, j$) and a distinct vertex $a_1' \in A_1 \setminus \{a_1\}$ (possible since $n - 1 \ge 2$). Then $X_{\mathrm{blue}} := S \cup \{a_1, \dots, a_j\}$ is a Blue $K_{n - 2}$, and $a_1'$ is Blue-adjacent to $S \cup \{a_2, \dots, a_j\}$ (which is nonempty of size $n - 3 \ge 2$) and to all of $B_j \setminus S$ (size $\ge d$), producing a Blue copy of $G$, contradiction! Hence $B_j$ has no Blue $K_{n - 2 - j}$. For $1 \le j \le n - 4$, since $|B_j| \ge R(K_{n - 1}, K_{n - 2 - j})$ (third branch of $N$), $B_j$ contains a Red $K_{n - 1}$ $A_{j + 1}$.

When we reach $j = n - 3$, $|B_{n - 3}| \ge 1 + d \ge 1$, so $B_{n - 3}$ contains a Blue $K_1 = K_{n - 2 - (n - 3)}$, contradiction!

To deduce $R(G) < R(K_n)$ for $d = 2n - 4 + t \le 3n - 5$: let $L := (n - 1) + (n - 2) d \le 3 n^2$. By Lemma 0.1 and Lemma 0.4, for all sufficiently large $n$:
- $j = 1$: $L \le 3 n^2 < \left(\frac{n}{40 \ln n}\right)^{5/2} - 1 \le R(K_4, K_n) - 1 \le R(K_n) - R(K_{n - 1}, K_{n - 3})$;
- $j = 2$: $2 L \le 6 n^2 < \left(\frac{n}{50 \ln n}\right)^3 - 1 \le R(K_5, K_n) - 1 \le R(K_n) - R(K_{n - 1}, K_{n - 4})$;
- $j = 3$: $3 L \le 9 n^2 < \left(\frac{n}{60 \ln n}\right)^{7/2} - 1 \le R(K_6, K_n) - 1 \le R(K_n) - R(K_{n - 1}, K_{n - 5})$;
- $4 \le j \le n - 4$: $j L \le 3 n^3 < \left(\frac{n}{70 \ln n}\right)^4 - 1 \le R(K_7, K_n) - 1 \le R(K_n) - R(K_{n - 1}, K_{n - 2 - j})$;
and the remaining terms $R(K_{n - 1}, K_{n - 1})$, $2n + 2d - 2$, and $(n - 3) L + 1 + d$ are all strictly less than $R(K_n)$. $\square$

---

## Theorem 3: Random-Threshold Separation Between $K_{n + 1} \setminus K_r$ and $H_{n, t}$ in $G(N, 1/2)$

Let $H_2(x) := -x \log_2 x - (1 - x) \log_2(1 - x)$ be the binary entropy function on $(0, 1)$, and let $\alpha^* \in (0, 1/2)$ be the unique root of $H_2(\alpha^*) = 1/2$ ($\alpha^* \approx 0.110027864438$). For any finite graph $F$, define the **median random-Ramsey threshold** $R_{\mathrm{rand}}(F)$ to be the least positive integer $N$ such that $\mathbb{P}[G(N, 1/2) \text{ contains a monochromatic copy of } F] \ge 1/2$ (note that this probability is nondecreasing in $N$ by restriction to a sub-clique).

**Theorem 3.** Fix any $\alpha \in (\alpha^*, 1/2)$ and any $\varepsilon \in \left(0, \frac{1/2 - \alpha}{2}\right)$. For each integer $n$ sufficiently large (in particular so that $r \ge 2$ and $0 < t < n$), set
$$r := \lfloor \sqrt{2 \alpha n} \rfloor, \qquad t := n - \binom{r}{2}, \qquad m := \binom{n}{2} + t = \binom{n + 1}{2} - \binom{r}{2},$$
and consider the two $(n + 1)$-vertex, $m$-edge graphs
$$H_{n, t} := K_{n + 1} \setminus K_{1, n - t} \qquad \text{and} \qquad G_{n, r} := K_{n + 1} \setminus K_r.$$
Then for all sufficiently large $n$ and every integer $N$ in the nonempty interval
$$\frac{n}{e} 2^{\frac{n - 1}{2} + \varepsilon} \;\le\; N \;\le\; \frac{n}{e} 2^{\frac{n}{2} - \alpha - \varepsilon},$$
in a uniformly random Red/Blue edge-coloring $G(N, 1/2)$ of $K_N$:
1. $\mathbb{P}\big[G(N, 1/2) \text{ contains a monochromatic } H_{n, t}\big] = 1 - o(1)$ (in fact, a Red $H_{n, t}$ exists with probability $1 - o(1)$);
2. $\mathbb{P}\big[G(N, 1/2) \text{ contains a monochromatic } G_{n, r}\big] \le 2^{-\varepsilon n + O(\sqrt{n} \log n)} \to 0$.

Consequently, for every $\alpha \in (\alpha^*, 1/2)$,
$$\liminf_{n \to \infty} \frac{R_{\mathrm{rand}}(G_{n, r})}{R_{\mathrm{rand}}(H_{n, t})} \;\ge\; 2^{\frac{1}{2} - \alpha},$$
where the right-hand side approaches $2^{\frac{1}{2} - \alpha^*} \approx 1.310368095$ as $\alpha \downarrow \alpha^*$. Moreover, unconditionally,
$$R(G_{n, r}) \;\ge\; (1 - o(1)) \frac{n}{e} 2^{\frac{n}{2} - \alpha}.$$

*Remark.* A separation of median thresholds in $G(N, 1/2)$ does not by itself imply $R(G_{n, r}) > R(H_{n, t})$ for worst-case colorings; rather, it shows that in the dense regime $t = n - \binom{r}{2} \in (0.5 n, (1 - \alpha^*) n)$, $G(N, 1/2)$ violates the Erdős #545 ordering and no comparison $R(G_{n, r}) \le R(K_n)$ can be deduced via the Erdős $2^{n/2}$ lower bound.

### Proof of Theorem 3

**Part (2) (First moment for $G_{n, r}$):** For $n$ sufficiently large, $2 \le r < n/2$, so $G_{n, r} = K_{n + 1} \setminus K_r$ has $r$ vertices of degree $n + 1 - r$ and $n + 1 - r$ vertices of degree $n$. The number of unlabeled copies of $G_{n, r}$ in $K_N$ is therefore exactly
$$\binom{N}{r} \binom{N - r}{n + 1 - r} \;=\; \binom{N}{n + 1} \binom{n + 1}{r} \;\le\; \frac{N^{n + 1}}{(n + 1)!} (n + 1)^r.$$
Since $e(G_{n, r}) = \binom{n + 1}{2} - \binom{r}{2}$, each copy is monochromatic with probability $2 \cdot 2^{-\binom{n + 1}{2} + \binom{r}{2}}$. Using $(n + 1)! > \left(\frac{n + 1}{e}\right)^{n + 1} > \left(\frac{n}{e}\right)^{n + 1}$ and $\binom{r}{2} = \frac{r(r - 1)}{2} < \frac{r^2}{2} \le \alpha n < \alpha(n + 1)$, we obtain for every $N \le \frac{n}{e} 2^{\frac{n}{2} - \alpha - \varepsilon}$:
$$\mathbb{E}[\#\text{mono } G_{n, r}] \;\le\; 2 (n + 1)^r \left(\frac{e N}{n \cdot 2^{\frac{n}{2} - \frac{\binom{r}{2}}{n + 1}}}\right)^{n + 1} \;\le\; 2 (n + 1)^{\sqrt{2 \alpha n}} \cdot 2^{-\varepsilon (n + 1)} \;=\; 2^{-\varepsilon n + O(\sqrt{n} \log n)} \;\to\; 0.$$
By Markov's inequality, $\mathbb{P}[G(N, 1/2) \text{ contains a monochromatic } G_{n, r}] \le \mathbb{E}[\#\text{mono } G_{n, r}] \to 0$. Since this probability is strictly less than $1$ for large $n$, we immediately obtain $R(G_{n, r}) > \left\lfloor \frac{n}{e} 2^{\frac{n}{2} - \alpha - \varepsilon} \right\rfloor$ for every $\varepsilon > 0$, giving $R(G_{n, r}) \ge (1 - o(1)) \frac{n}{e} 2^{\frac{n}{2} - \alpha}$.

**Part (1) (Two-round exposure + second moment for $H_{n, t}$):** Set $\delta := 1 - 2^{-\varepsilon / 2} \in (0, 1/2)$, and partition $V(K_N) = V_1 \sqcup V_2$ deterministically with $N_1 := |V_1| = \lfloor (1 - \delta) N \rfloor$ and $N_2 := |V_2| = \lceil \delta N \rceil$. Since $N \ge \frac{n}{e} 2^{\frac{n - 1}{2} + \varepsilon}$, for all sufficiently large $n$ we have
$$N_1 \;\ge\; \frac{n}{e} 2^{\frac{n - 1}{2} + \frac{\varepsilon}{3}}.$$

*Step 1 (Existence of a Red $K_n$ in $G[V_1]$ via Chebyshev's inequality).* Let $X$ be the number of Red copies of $K_n$ in $G[V_1]$. Then
$$\mu := \mathbb{E}[X] = \binom{N_1}{n} 2^{-\binom{n}{2}} = \frac{1 + o(1)}{\sqrt{2 \pi n}} \left(\frac{e N_1}{n \cdot 2^{\frac{n - 1}{2}}}\right)^n \;\ge\; \frac{1 + o(1)}{\sqrt{2 \pi n}} 2^{\frac{\varepsilon}{3} n} \;\to\; \infty.$$
For the second moment,
$$\frac{\mathbb{E}[X^2]}{\mu^2} \;=\; \sum_{j = 0}^{n} \frac{\binom{n}{j} \binom{N_1 - n}{n - j}}{\binom{N_1}{n}} 2^{\binom{j}{2}} \;=:\; \sum_{j = 0}^{n} f(j).$$
- For $j = 0, 1$: $f(0) + f(1) \le 1 + \frac{n^2}{N_1 - n} = 1 + o(1)$.
- For $2 \le j \le \lfloor n / 2 \rfloor$: note that
  $$\frac{\binom{N_1 - n}{n - j}}{\binom{N_1}{n}} \;=\; \frac{\prod_{i = 0}^{j - 1} (n - i)}{\prod_{i = 0}^{j - 1} (N_1 - i)} \cdot \prod_{i = 0}^{n - j - 1} \frac{N_1 - n - i}{N_1 - j - i} \;\le\; \left(\frac{n}{N_1 - n}\right)^j.$$
  Using $\binom{n}{j} \le n^j$, $2^{\binom{j}{2}} = 2^{j(j - 1)/2} \le 2^{j(n - 2)/4}$, and $N_1 - n \ge 2^{\frac{n - 1}{2}}$ (valid for all sufficiently large $n$), we obtain
  $$f(j) \;\le\; \left(\frac{n^2 \cdot 2^{\frac{n - 2}{4}}}{2^{\frac{n - 1}{2}}}\right)^j \;=\; \left(n^2 \cdot 2^{-\frac{n}{4}}\right)^j \;\le\; n^4 \cdot 2^{-\frac{n}{2}}.$$
- For $\lfloor n / 2 \rfloor < j \le n - 1$: set $k := n - j \in \{1, \dots, \lceil n / 2 \rceil - 1\}$, so $k + 1 \le \frac{n + 1}{2}$ and $\binom{k + 1}{2} \le \frac{k(n + 1)}{4}$. Rewriting $f(n - k)$ via $\binom{n}{2} - \binom{n - k}{2} = k n - \binom{k + 1}{2}$ gives
  $$f(n - k) \;=\; \frac{1}{\mu} \cdot \binom{n}{k} \binom{N_1 - n}{k} 2^{-k n + \binom{k + 1}{2}}.$$
  Using $\binom{n}{k} \le n^k$, $\binom{N_1 - n}{k} \le N_1^k$, and $N_1 \le N \le \frac{n}{e} 2^{\frac{n}{2} - \alpha} < n \cdot 2^{\frac{n}{2}}$, we get
  $$f(n - k) \;\le\; \frac{1}{\mu} \left(n^2 \cdot 2^{\frac{n}{2}} \cdot 2^{-n + \frac{n}{4} + \frac{1}{4}}\right)^k \;=\; \frac{1}{\mu} \left(2^{1/4} \, n^2 \cdot 2^{-\frac{n}{4}}\right)^k \;\le\; \frac{1}{\mu} \cdot 2^{-\frac{n}{5}} \quad (\text{for } n \text{ large}).$$
- For $j = n$: $f(n) = \frac{1}{\mu} \le 2^{-\frac{\varepsilon}{4} n}$ (for $n$ large).

  Summing over all $j = 0, \dots, n$ yields
  $$\frac{\mathbb{E}[X^2]}{\mu^2} \;\le\; 1 + \frac{n^2}{N_1 - n} + n \cdot n^4 2^{-n/2} + \frac{n}{\mu} 2^{-n/5} + \frac{1}{\mu} \;=\; 1 + o(1).$$
  By Chebyshev's inequality, $\mathbb{P}[X = 0] \le \frac{\mathrm{Var}(X)}{\mu^2} = \frac{\mathbb{E}[X^2]}{\mu^2} - 1 = o(1)$, so $G[V_1]$ contains a Red $K_n$ with probability $1 - o(1)$.

*Step 2 (Extending the Red $K_n$ via $V_2$).* Condition on the event $\mathcal{E}_1$ that $G[V_1]$ contains at least one Red $K_n$, and let $A \subseteq V_1$ be the lexicographically first Red $K_n$ in $G[V_1]$ (a deterministic function of the edges inside $V_1$ alone). The edges between $A$ and $V_2$ are completely independent of $G[V_1]$. For each $v \in V_2$, its Red degree $d_R(v, A)$ into $A$ is distributed as $\mathrm{Bin}(n, 1/2)$, independently over $v \in V_2$.

Let $k_n := n - t = \binom{r}{2} = \alpha n - O(\sqrt{n})$. Using the elementary inequality $\binom{n}{k} \ge \frac{1}{n + 1} 2^{n H_2(k/n)}$ (valid for all $0 \le k \le n$), the probability that a fixed $v \in V_2$ has at least $t$ Red neighbors in $A$ satisfies
$$q_n \;:=\; \mathbb{P}\big[\mathrm{Bin}(n, 1/2) \ge t\big] \;\ge\; \binom{n}{t} 2^{-n} \;=\; \binom{n}{k_n} 2^{-n} \;\ge\; \frac{1}{n + 1} 2^{-n\big(1 - H_2(k_n / n)\big)}.$$
Since $k_n / n \to \alpha \in (\alpha^*, 1/2)$ and $H_2$ is continuous and strictly increasing on $(0, 1/2)$ with $H_2(\alpha) > H_2(\alpha^*) = 1/2$, set $\eta := \frac{H_2(\alpha) - 1/2}{2} > 0$. Then for all sufficiently large $n$, $1 - H_2(k_n / n) \le \frac{1}{2} - \eta$, hence
$$N_2 q_n \;\ge\; \frac{\delta N}{n + 1} \cdot 2^{-\left(\frac{1}{2} - \eta\right) n} \;\ge\; \frac{\delta n}{e(n + 1)} \cdot 2^{\frac{n - 1}{2} + \varepsilon} \cdot 2^{-\left(\frac{1}{2} - \eta\right) n} \;=\; \frac{\delta n}{e \sqrt{2}(n + 1)} 2^{\varepsilon} \cdot 2^{\eta n} \;\to\; \infty.$$
By independence across $v \in V_2$,
$$\mathbb{P}\big[\text{no } v \in V_2 \text{ has } d_R(v, A) \ge t \;\big|\; \mathcal{E}_1\big] \;=\; (1 - q_n)^{N_2} \;\le\; \exp(-N_2 q_n) \;\to\; 0.$$
Since any $v \in V_2$ with $d_R(v, A) \ge t$ yields a Red copy of $H_{n, t}$ on $A \cup \{v\}$, we conclude
$$\mathbb{P}\big[G(N, 1/2) \text{ contains a Red } H_{n, t}\big] \;\ge\; \mathbb{P}[\mathcal{E}_1] \cdot \big(1 - \exp(-N_2 q_n)\big) \;=\; 1 - o(1).$$

**Deduction of the ratio bound:** For any fixed $\varepsilon \in (0, \frac{1/2 - \alpha}{2})$ and all sufficiently large $n$, Part (1) gives $\mathbb{P}[G(N_-, 1/2) \text{ contains a monochromatic } H_{n, t}] > 1/2$ for $N_- := \left\lceil \frac{n}{e} 2^{\frac{n - 1}{2} + \varepsilon} \right\rceil$, so $R_{\mathrm{rand}}(H_{n, t}) \le N_-$. Part (2) gives $\mathbb{P}[G(N_+, 1/2) \text{ contains a monochromatic } G_{n, r}] < 1/2$ for $N_+ := \left\lfloor \frac{n}{e} 2^{\frac{n}{2} - \alpha - \varepsilon} \right\rfloor$, so $R_{\mathrm{rand}}(G_{n, r}) > N_+$. Hence
$$\liminf_{n \to \infty} \frac{R_{\mathrm{rand}}(G_{n, r})}{R_{\mathrm{rand}}(H_{n, t})} \;\ge\; \lim_{n \to \infty} \frac{N_+}{N_-} \;=\; 2^{\frac{1}{2} - \alpha - 2\varepsilon}.$$
Since $\varepsilon > 0$ can be chosen arbitrarily small, $\liminf_{n \to \infty} \frac{R_{\mathrm{rand}}(G_{n, r})}{R_{\mathrm{rand}}(H_{n, t})} \ge 2^{\frac{1}{2} - \alpha}$. $\square$
