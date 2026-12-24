# Proof of Explicit Upper Bounds on $f(k,r)$ for $r \in \{11, 12, 13, 14\}$

## 1. Statement and Convention

Let $k \ge 1$ be an integer, and let $\mathcal{H}$ be a finite nonempty family of $k$-element sets (*edges*). We say $\mathcal{H}$ has **property $(r,2)$** if for every subfamily of **at most** $r$ edges there exist two points $x, y$ (possibly $x = y$) such that every edge in the subfamily contains $x$ or $y$. Let $\tau(\mathcal{H})$ denote the minimum size of a transversal (a set intersecting every edge of $\mathcal{H}$), and let $f(k,r)$ be the maximum of $\tau(\mathcal{H})$ over all such families $\mathcal{H}$.

**Theorem 1.** For every integer $k \ge 1$:

| $r$ | Upper bound |
|---:|---|
| 11 | $f(k,11) \le \lceil 127k/200 \rceil + 6$ |
| 12 | $f(k,12) \le \lceil 121k/200 \rceil + 9$ |
| 13 | $f(k,13) \le \lceil 29k/50 \rceil + 11$ |
| 14 | $f(k,14) \le \lceil 111k/200 \rceil + 13$ |

*Remark on convention.* If property $(r,2)$ is instead imposed only on subfamilies of **exactly** $r$ distinct edges, Theorem 1 holds verbatim whenever $|\mathcal{H}| \ge r$ (every smaller subfamily is contained in a subfamily of size $r$). If $|\mathcal{H}| < r$, that variant is vacuous and only implies $\tau(\mathcal{H}) \le r-1$, which can exceed the tabulated bounds for very small $k$ (witnessed by $r-1$ pairwise disjoint edges); under that convention the bound is $\max(\lceil ck \rceil + K,\; r-1)$.

Theorem 2 below reduces Theorem 1 to a finite exact-rational certificate check, specified in Section 4.

---

## 2. Plans, Feasibility, and Parameter Polytope

Fix an integer $r \ge 4$, set $m = r - 3$, $[m] = \{1, \dots, m\}$, and let $c \in \mathbb{Q}$ satisfy $\frac{1}{2} \le c < 1$.

**Cells and conflicts.** Define six cells $P_A, P_B, P_C, S_A, S_B, S_C$, each tagged with the subset of $\{A, B, C\}$ that it *misses*:

| Cell | $P_A$ | $P_B$ | $P_C$ | $S_A$ | $S_B$ | $S_C$ |
|---|---|---|---|---|---|---|
| Missed edges | $\{A\}$ | $\{B\}$ | $\{C\}$ | $\{B,C\}$ | $\{A,C\}$ | $\{A,B\}$ |

Two cells are **in conflict** if their missed-edge sets are disjoint. There are exactly six conflicting pairs:
$$(P_A, P_B),\quad (P_A, P_C),\quad (P_B, P_C),\quad (P_A, S_A),\quad (P_B, S_B),\quad (P_C, S_C).$$
No cell conflicts with itself.

**Cell sizes.** For $v = (\gamma, \alpha, \beta) \in \mathbb{R}^3$, define
$$p(P_A)=\alpha,\quad p(P_B)=\beta,\quad p(P_C)=\gamma,\quad p(S_A)=1-\beta-\gamma,\quad p(S_B)=1-\alpha-\gamma,\quad p(S_C)=1-\alpha-\beta.$$

**Parameter region.** Define the convex polytope
$$Q_c = \left\{ (\gamma, \alpha, \beta) \in \mathbb{R}^3 : 0 \le \gamma \le 1-c,\; 0 \le \beta \le \alpha \le \frac{2-c-\gamma}{2},\; \alpha + \beta \le 1 \right\}.$$
Every $v \in Q_c$ has all six cell sizes nonnegative: $\alpha + \gamma \le \frac{2-c+\gamma}{2} \le \frac{3-2c}{2} \le 1$ since $c \ge \frac{1}{2}$, and $\beta \le \alpha$.

**Plan.** A *plan* $F$ assigns to each cell $Z$ a finite nonempty family $F(Z)$ of nonempty subsets (*types*) of $[m]$ such that whenever cells $Z, Z'$ are in conflict, every $T \in F(Z)$ intersects every $T' \in F(Z')$.

**Feasibility.** A plan $F$ is *feasible* at $v \in Q_c$ if there exist weights $w_{Z,T} \ge 0$ ($Z$ a cell, $T \in F(Z)$) such that
$$\sum_{T \in F(Z)} w_{Z,T} \ge p(Z) \quad \text{for every cell } Z, \qquad \text{and} \qquad \sum_{(Z,T):\, i \in T} w_{Z,T} \le c \quad \text{for every } i \in [m].$$

For a plan $F$, define
$$N(F) = \max_{i \in [m]} \#\{(Z,T) : T \in F(Z),\; i \in T\}.$$

**Theorem 2.** Suppose there exists a finite collection $\mathcal{F}$ of plans such that at every point $v \in Q_c$ at least one plan $F \in \mathcal{F}$ is feasible. Then, setting $K = \max\!\bigl(1,\; \max_{F \in \mathcal{F}} N(F) - 1\bigr)$, we have
$$f(k,r) \le \lceil ck \rceil + K \qquad \text{for every } k \ge 1.$$

---

## 3. Proof of Theorem 2

Let $t = \lceil ck \rceil + K$, and suppose for contradiction that $\mathcal{H}$ has property $(r,2)$ and $\tau(\mathcal{H}) > t$. Then:
$$(*) \qquad \text{for every vertex set } X \text{ with } |X| \le t, \text{ there is an edge of } \mathcal{H} \text{ disjoint from } X.$$

**Step 1: Three edges with empty common intersection.** Pick any edge $A \in \mathcal{H}$. Choose $A' \subseteq A$ with $|A'| = \min(t, k)$ and, by $(*)$, an edge $B \in \mathcal{H}$ disjoint from $A'$. Let $g = |A \cap B|$. Then
$$g \le \max(0, k - t) \le (1-c)k,$$
and also $g \le t$ because $(1-c)k \le ck \le t$.

Both $A \setminus B$ and $B \setminus A$ have size $k - g$. Choose $A_1 \subseteq A \setminus B$ and $B_1 \subseteq B \setminus A$ of sizes
$$|A_1| = \min\!\bigl(k-g,\; \lceil (t-g)/2 \rceil\bigr), \qquad |B_1| = \min\!\bigl(k-g,\; \lfloor (t-g)/2 \rfloor\bigr).$$
Then $|(A \cap B) \cup A_1 \cup B_1| \le g + (t-g) = t$. By $(*)$, there is an edge $C \in \mathcal{H}$ disjoint from $(A \cap B) \cup A_1 \cup B_1$. In particular, **$A \cap B \cap C = \varnothing$**.

Set $a = |B \cap C|$ and $b = |A \cap C|$. Both $a$ and $b$ are at most
$$\max\!\bigl(0,\; k - g - \lfloor (t-g)/2 \rfloor\bigr) \le \max\!\left(0,\; \frac{2k - g - t + 1}{2}\right) \le \frac{(2-c)k - g}{2},$$
using $t \ge ck + 1$ (since $K \ge 1$) and $g \le (1-c)k$. Since $A \cap B \cap C = \varnothing$, the sets $A \cap C$ and $B \cap C$ are disjoint subsets of $C$, so $a + b \le k$.

By symmetry between $A$ and $B$ we may assume $a \ge b$. Setting $\gamma = g/k$, $\alpha = a/k$, $\beta = b/k$, we obtain $v = (\gamma, \alpha, \beta) \in Q_c$.

**Step 2: Cell decomposition.** Since $A \cap B \cap C = \varnothing$, the union $A \cup B \cup C$ partitions into the six disjoint cells
$$P_A = B \cap C,\quad P_B = A \cap C,\quad P_C = A \cap B,\quad S_A = A \setminus (B \cup C),\quad S_B = B \setminus (A \cup C),\quad S_C = C \setminus (A \cup B),$$
of cardinalities $a, b, g, k-b-g, k-a-g, k-a-b$, i.e., $k \cdot p(Z)$ for each cell $Z$. A vertex in cell $Z$ misses precisely the edges among $\{A, B, C\}$ listed in Section 2.

**Step 3: Integer rounding.** By hypothesis, some plan $F \in \mathcal{F}$ is feasible at $v$ with weights $w_{Z,T} \ge 0$. Lowering weights if needed, we may assume $\sum_{T \in F(Z)} w_{Z,T} = p(Z)$ for every cell $Z$ without increasing any load. Put $x_{Z,T} = k \cdot w_{Z,T}$. For each cell $Z$, $\sum_{T \in F(Z)} x_{Z,T} = |Z|$ is an integer, so we can choose integers $n_{Z,T} \in \{\lfloor x_{Z,T} \rfloor, \lceil x_{Z,T} \rceil\}$ with $\sum_{T \in F(Z)} n_{Z,T} = |Z|$. Partition each cell $Z$ so that $n_{Z,T}$ vertices receive type $T$.

For each $i \in [m]$, let $X_i \subseteq A \cup B \cup C$ be the set of vertices whose assigned type contains $i$. If no pair $(Z,T)$ has $i \in T$, then $X_i = \varnothing$. Otherwise, since $n_{Z,T} < x_{Z,T} + 1$ for every pair,
$$|X_i| = \sum_{(Z,T):\, i \in T} n_{Z,T} < \sum_{(Z,T):\, i \in T} (x_{Z,T} + 1) \le ck + N(F).$$
Because $|X_i|$ is an integer, $|X_i| \le \lceil ck \rceil + N(F) - 1 \le t$ (including when $ck$ is an integer). By $(*)$, for each $i \in [m]$ there is an edge $E_i \in \mathcal{H}$ disjoint from $X_i$.

**Step 4: Contradiction.** Consider the subfamily $\{A, B, C, E_1, \dots, E_m\}$, which has at most $3 + m = r$ edges. By property $(r,2)$, there exist two points $x, y$ such that every edge in this subfamily contains $x$ or $y$.
- If one of them, say $x$, lies outside $A \cup B \cup C$, then $y$ must lie in $A \cap B \cap C = \varnothing$, impossible.
- Otherwise $x \in Z$ and $y \in Z'$ for some cells $Z, Z'$ (possibly $Z = Z'$). Since each of $A, B, C$ contains $x$ or $y$, the missed-edge sets of $Z$ and $Z'$ must be disjoint; hence $Z$ and $Z'$ are in conflict (in particular $Z \ne Z'$). By the plan condition, the types $T$ of $x$ and $T'$ of $y$ share some element $i \in [m]$. Then $x, y \in X_i$, so $E_i$ contains neither $x$ nor $y$, contradiction. $\square$

---

## 4. Finite Polytope-Covering Certificates

Set $s = 1 - c$ and $u = (2 - c)/2$. Define the seven points in $(\gamma, \alpha, \beta)$-coordinates:
$$O=(0,0,0),\quad u_0=(0,u,0),\quad u_1=(0,u,1-u),\quad h=(0,\tfrac{1}{2},\tfrac{1}{2}),\quad s_0=(s,0,0),\quad s_1=(s,\tfrac{1}{2},0),\quad s_2=(s,\tfrac{1}{2},\tfrac{1}{2}).$$

**Lemma 3.** $Q_c$ is the union of the four tetrahedra
$$\{O, s_0, s_1, s_2\},\quad \{O, u_0, u_1, s_2\},\quad \{O, u_0, s_1, s_2\},\quad \{O, u_1, h, s_2\}.$$

*Proof.* For each $\gamma \in [0, s]$, the horizontal slice of $Q_c$ is $\{0 \le \beta \le \alpha \le M(\gamma),\; \alpha + \beta \le 1\}$ with $M(\gamma) = (2 - c - \gamma)/2 \in [\frac{1}{2}, 1)$. This slice is the convex quadrilateral with vertices $(0,0), (M,0), (M,1-M), (\frac{1}{2},\frac{1}{2})$, which degenerates at $\gamma = s$ ($M = \frac{1}{2}$) to the triangle $(0,0), (\frac{1}{2},0), (\frac{1}{2},\frac{1}{2})$. Since all slice vertices are affine in $\gamma$, $Q_c$ is the convex hull of its $\gamma = 0$ and $\gamma = s$ slices, with the seven vertices listed above.

A convex polytope is the union of the cones from vertex $O$ over the facets not containing $O$. The facets containing $O$ are $\gamma = 0$, $\beta = 0$, and $\alpha = \beta$. The remaining three facets are:
- $\gamma = s$: the triangle $s_0 s_1 s_2$;
- $\alpha = (2 - c - \gamma)/2$: the planar quadrilateral $u_0 u_1 s_2 s_1$, triangulated along the diagonal $u_0 s_2$ into triangles $u_0 u_1 s_2$ and $u_0 s_1 s_2$;
- $\alpha + \beta = 1$: the triangle $u_1 h s_2$.

Taking cones from $O$ yields the four tetrahedra. $\square$

**Convexity and midpoint subdivision.** For a fixed plan $F$, the feasibility constraints are linear inequalities in $(v, w)$. Thus if $F$ is feasible at all four vertices of a tetrahedron, convex combinations of those weights certify feasibility on the entire tetrahedron. Bisecting an edge $(v_i, v_j)$ of a tetrahedron at its midpoint $M = (v_i + v_j)/2$ splits the tetrahedron into two sub-tetrahedra whose union equals the parent.

**Certificate format.** Each file in `certificates/` specifies:
1. Header lines: `r R`, `c num den`, `den 10000000`, `planes N`.
2. $N$ plan lines, each containing six blocks separated by ` ; ` in the order $P_A, P_B, P_C, S_A, S_B, S_C$. Each block lists `count mask_1 ... mask_count`, where each positive integer `mask` encodes a subset $T \subseteq [m]$ via bit $i-1$.
3. `arbol M` followed by $M$ preorder lines encoding four binary trees rooted at the four tetrahedra of Lemma 3 (in the order listed above). An internal node `S i j` bisects edge $(i,j)$ (first child replaces vertex $j$ by midpoint $M$; second child replaces vertex $i$ by $M$). A leaf `L p w...` assigns plan index $p \in \{0, \dots, N-1\}$ and gives $4 n_p$ nonnegative integer numerators (over `den = 10^7`) for the weights at vertices $0, 1, 2, 3$ in order.

**Certified summary:**

| $r$ | $c$ | Leaves | Plans used | $K$ | File | SHA-256 |
|---:|---|---:|---:|---:|---|---|
| 11 | $127/200$ | 27 | 17 | 6 | `certificates/r11_127_200.txt` | `5b374a10272b605f6f7b2e605e1a2eb52055aeb610121bd08364311dd75f1b7f` |
| 12 | $121/200$ | 18 | 18 | 9 | `certificates/r12_121_200.txt` | `0bd58156271643c08e447485e4d8e542a3be341be92c0695e56b0459e9fb3275` |
| 13 | $29/50$ | 28 | 26 | 11 | `certificates/r13_29_50.txt` | `89a0cec07b5819e773e465a0a54141420af982d47e802b177800ff31f7971ec6` |
| 14 | $111/200$ | 34 | 27 | 13 | `certificates/r14_111_200.txt` | `bacbc74fd856318b0355cb3794900d3e76b4913745918bdbf6d46fb3cc4f8860` |

Combining Theorem 2, Lemma 3, and exact rational verification of these four certificates establishes Theorem 1. $\square$
