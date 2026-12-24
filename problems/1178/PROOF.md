# Seven Triples on Ten Points: $f_3(n, 10, 7) \le \frac{10}{111}n^2 + O(n)$

Complete, self-contained proof for Erdős Problem #1178 (Brown–Erdős–Sós conjecture, $k = 7$).

## Theorem

**Theorem.** *Let $H$ be a simple $3$-uniform hypergraph on $n$ vertices (repeated pairs are permitted; linearity is not assumed) such that any seven distinct triples cover at least eleven vertices. Then the number of triples $m = |E(H)|$ satisfies*
$$
m \le \frac{10}{111}\,n^2 + O(n).
$$
*In particular, $b_7 = \limsup_{n\to\infty} f_3(n, 10, 7)/n^2 \le 10/111 < 13/144$, improving $13/144$ by $1/5328$.*

The starting framework is the root projection of Gishboliner–Solymosi (`arXiv:2606.25931`) and the root-switching / sealing accounting of Wu–Peng (`10.5281/zenodo.25067086`, v3.0.0, §4). We extend their six-triple prism idea to a seventh triple for $k = 7$, and handle the unique critical configuration escaping the prism by counting private-point incidences in the projections of twin triples sharing a repeated pair.

---

## 1. Root Projections and Discharging Weights

It suffices to prove the bound under minimum vertex degree $\delta(H) \ge n/6$. Indeed, iteratively deleting any vertex of degree $< j/6$ when $j$ vertices remain removes at most
$$
\sum_{j = n' + 1}^{n} \frac{j}{6} \le \frac{n^2 - (n')^2}{12} + O(n)
$$
triples. Since $1/12 < 10/111$, establishing $|E(H')| \le \frac{10}{111}(n')^2 + O(n')$ on the remaining $n'$-vertex core (including $n' = 0$) implies $m \le \frac{10}{111}n^2 + O(n)$.

For each root triple $f \in E(H)$, form the projection multigraph $P_f$ on the $n - 3$ external vertices $V(H) \setminus f$ by placing one edge $h \setminus f$ for every triple $h \in E(H)$ with $|h \cap f| = 1$. A **flag** is a pair $(f, x)$ with $f \in E(H)$ and $x \in V(H) \setminus f$.

- Every connected component of $P_f$ has at most $5$ edges: six edges in a connected component together with the root $f$ would form $7$ triples on at most $3 + 7 = 10$ vertices, which is forbidden.
- The cyclic components of $P_f$ (where parallel edges count as a $2$-cycle) contain at most $5$ edges in total per root $f$. Otherwise, take entire cyclic components until the last component needed to reach $6$ edges, and inside that last component take a connected subgraph of the remaining edge count; every cyclic component uses at most as many vertices as edges, and the partial connected piece of $e' \ge 1$ edges uses at most $e' + 1$ vertices, so the $6$ edges use at most $7$ external vertices, giving $7$ triples on at most $10$ vertices — contradiction.

Set $N = (n - 3)m$ (total flags) and $L = \sum_{f \in E(H)} |E(P_f)|$. Assign to each connected component of $P_f$ with $s$ vertices and $\ell$ edges the **balance**
$$
\beta(s, \ell) = 30s - 37\ell.
$$
For a tree of size $s$ ($\ell = s - 1$), this gives $\beta(s, s - 1) = 37 - 7s$, taking values
$$
-5,\quad +2,\quad +9,\quad +16,\quad +23,\quad +30 \qquad \text{for } s = 6, 5, 4, 3, 2, 1.
$$
We will prove
$$
30N - 37L \ge -O(m). \tag{1}
$$
Since every pair of vertices has codegree at most $6$ (seven triples sharing a pair span at most $2 + 7 = 9 < 11$ vertices), each root $f$ shares a pair with at most $3 \times 5 = 15$ other triples. Double-counting pairs of triples sharing at least one vertex gives
$$
\frac{9m^2}{n} \le \sum_{v \in V(H)} d(v)^2 = \sum_{f \in E(H)} \left(3 + |E(P_f)| + 2|\{h \ne f : |h \cap f| = 2\}|\right) \le L + 33m.
$$
Substituting $L \ge 9m^2/n - 33m$ and $N = (n - 3)m$ into (1) gives
$$
30(n - 3)m - 37\left(\frac{9m^2}{n} - 33m\right) \ge -O(m) \implies \frac{333m^2}{n} \le 30nm + O(m),
$$
and hence $m \le \frac{30}{333}n^2 + O(n) = \frac{10}{111}n^2 + O(n)$.

---

## 2. Grouping by Sealed Six-Triple Families

A tree component of $P_f$ on $6$ vertices ($5$ edges) is called **full**. Its $5$ edges together with the root $f$ form a family $D \subset E(H)$ of $6$ triples spanning $9$ vertices. Every such family $D$ is **sealed**: no seventh triple $h \in E(H) \setminus D$ can intersect $\operatorname{supp}(D)$ in at least $2$ vertices (otherwise $D \cup \{h\}$ would be $7$ triples on at most $10$ vertices). A triple $e \in D$ is a **full root** of $D$ if the remaining $5$ triples of $D$ project to a full tree in $P_e$. Let $u = u(D)$ be the number of full roots of $D$.

For each non-full root $f \in D$, pick a full root $e \in D$ (note $|f \cap e| = 1$ since $f$ projects an edge in $P_e$) and **load** onto $D$ the connected component of $P_f$ containing the edge $e \setminus f$. We also load onto $D$ the full trees at its $u$ full roots. By sealing, every loaded component lies entirely inside $\operatorname{supp}(D)$ and uses only triples of $D$.

**Claim (Disjointness of loads).** *Every loaded flag $(f, x)$ uniquely determines $D$; hence loaded components of distinct families $D$ are pairwise disjoint.*

*Proof.* Given $(f, x)$, define the closure starting from the vertex set $f \cup \{x\}$ by repeatedly adding the third vertex of any triple of $H$ sharing a pair with the current vertex set, until stabilization. Since $D$ is sealed, this closure never leaves $\operatorname{supp}(D)$. Starting from $f$ and $x$ in the loaded component of $P_f$, the closure walks along the edges of that component to absorb $e$ (and if $f$ itself is full, it already traverses the full tree of $P_f$), and once $e$ is absorbed, it traverses the full tree of $P_e$ starting from the edge $f \setminus e$, recovering all $9$ vertices of $\operatorname{supp}(D)$ and hence all $6$ triples of $D$ (by sealing). $\square$

Discard all cyclic components across all projections $P_f$, as well as all families $D$ that load any cyclic component. By disjointness of loads and the $5$-edge cyclic bound per root, these discarded components and families affect at most $O(m)$ flags and edges, which is absorbed into $-O(m)$ in (1). Every remaining full tree belongs to a non-discarded family $D$.

**Lemma (Full-root bound and $u = 3$ structure; cf. Wu–Peng Lemma 2).** *For every non-discarded family $D$, we have $u \le 3$. Moreover, if $u = 3$, then the three full roots form a loose triangle on $6$ vertices, and every loaded tree at the three non-full roots has size exactly $4$.*

*Proof.* Any two full roots intersect in exactly $1$ vertex.
- If four full roots share a common center $o$, any of the remaining two triples of $D$ must contain $o$ to intersect all four, leaving its projection disconnected from the petals — impossible.
- If four full roots do not share a common center, then either they form a Pasch configuration on $6$ vertices, or three share a center $o$ and the fourth meets all three petals on $7$ vertices total. In the Pasch case, each of the two remaining triples must use at least $2$ old vertices (to intersect all four roots), so the total vertex count is at most $6 + 1 + 1 = 8 < 9$. In the $7$-vertex case, the fifth triple must avoid $o$ (using $o$ would force a repeated intersection of size $2$ with one of the three petals, or miss the fourth root), so it must use $3$ old vertices (on the petals) and adds $0$ new vertices, while the sixth uses at least $2$ old vertices, giving at most $7 + 0 + 1 = 8 < 9$ — contradiction. Thus $u \le 3$.
- Three full roots sharing a common center $o$ cannot occur: each remaining triple through $o$ uses two vertices outside the petals (disconnected from the petals in projection), while a triple avoiding $o$ uses only the petals and never adds new vertices to reach $9$.
- Hence when $u = 3$, the three full roots form a loose triangle on $6$ vertices (three intersection vertices and three tips). To reach $9$ vertices, each of the three non-full triples must use $2$ vertices of the loose triangle and $1$ private new vertex; to intersect all three full roots in $1$ vertex each, it must contain one intersection vertex and the opposite tip. At any such non-full root $f$, the three full roots project to a $4$-vertex path, while each of the other two non-full triples either misses $f$ or shares $2$ vertices with $f$ (if they share the same intersection-tip pair), so the loaded tree at $f$ has size exactly $4$. $\square$

Consequently, the minimum total balance of a non-discarded family $D$ is:
- **$u = 1$:** $(-5) + 5 \cdot (+2) = \mathbf{+5}$;
- **$u = 3$:** $3(-5) + 3(+9) = \mathbf{+12}$;
- **$u = 2$:** $2(-5) + 4(+2) = \mathbf{-2}$.

Notice that in the $u = 1, 2$ cases, every loaded tree of size $\le 4$ instead of $5$ adds at least $+7$ to the family's balance (raising $u = 2$ from $-2$ to at least $+5$). Therefore, the **only** families with negative balance are those with **$u = 2$ full roots and four loaded trees of size $5$** (balance $-2$). We call these **critical families**.

---

## 3. Complete Classification of Critical Families

Let $D$ be a critical family with its two full roots denoted $oxy$ and $ouv$, where $X = \{x, y\}$, $U = \{u, v\}$, and $o$ is their unique common vertex. Since $|V(D)| = 9$, there are four **new** vertices outside $X \cup U \cup \{o\}$. Every non-full triple of $D$ intersects both full roots in $1$ vertex each, so it is either:
- a **center triple** containing $o$ and two new vertices, or
- a **crossing triple** containing one vertex from $X$, one from $U$, and one new vertex.

In any critical family, each of the four non-full triples $f$ has loaded tree size $5$ ($4$ edges), meaning $f$ intersects **exactly four** other triples of $D$ in $1$ vertex. (A fifth triple intersecting $f$ in $1$ vertex would have to meet the $5$-vertex loaded tree, since only $1$ vertex of $\operatorname{supp}(D) \setminus f$ lies outside that tree, forcing a full tree or cycle.) Since both full roots meet $f$ in $1$ vertex, among the four non-full triples, the pairs that do **not** intersect in exactly $1$ vertex (i.e., are either disjoint or share $2$ vertices) form a **perfect matching** (two exceptional pairs).

Consider the projection $P_{oxy}$ (a $6$-vertex tree) and contract the edge $uv$ (from $ouv$) to a single vertex $c^*$, yielding a $5$-vertex tree on $c^*$ plus the four new vertices. Each crossing triple projects to an edge incident with $c^*$ going to a distinct new vertex (distinct because $P_{oxy}$ is a tree!). Deleting $c^*$ breaks the $5$-vertex tree into connected components, each containing **exactly one** crossing new vertex, whose edges are precisely the center triples. In particular, every center triple meets at most one crossing triple!

Let $t$ be the number of center triples ($0 \le t \le 3$, since at least one crossing triple is needed to connect $c^*$ to the new vertices):
- **$t = 1$:** Impossible, because the unique center triple meets at most one of the three crossing triples, so it fails to intersect at least two of them in $1$ vertex (contradicting the perfect matching of exceptional pairs).
- **$t = 3$:** The unique crossing triple must meet exactly two of the three center triples (forming an exceptional pair with the third). Those two center triples share both $o$ and the crossing's new vertex, so they already form an exceptional pair with each other; by connectivity of the $4$-vertex tree of center triples, the third center triple shares a new vertex (and $o$) with one of them, creating a second exceptional pair at that triple — impossible.
- **$t = 2$:** Each center triple must intersect the other in $\{o\}$ only (otherwise they share $2$ vertices, leaving no partner for each to avoid a crossing), and each must meet its own crossing triple. Hence the two center triples are vertex-disjoint on new vertices, and the two crossing triples must intersect in $1$ vertex. Up to relabeling $X, U$ and swapping the two full roots, the four non-full triples are
  $$
  xua,\quad xvb,\quad oac,\quad obd.
  $$
  However, in $P_{oac}$, the projected edges from the other triples are $xy$, $uv$, $xu$ (forming a $4$-vertex tree) and $bd$ (a separate component, since $b, d \notin \{x, y, u, v\}$ and $xvb$ shares no vertices with $oac$). By sealing, no external edge can connect $bd$ to $\{x, y, u, v\}$, contradicting loaded tree size $5$. Thus $t = 2$ is impossible.
- **$t = 0$ (all four non-full triples are crossings, each with its own distinct new vertex):**
  - **Branch (i) — Disjoint crossing pair:** Suppose two crossings are completely disjoint, say $xua$ and $yvb$ (with $a \ne b$). Then at the root $f = xua$, the vertex $b$ is **isolated** in $P_f$ (by sealing, since the only triple of $D$ containing $b$ is $yvb$, which is disjoint from $f$). Moreover, the three triples $yvb, oxy, ouv$ form a **loose triangle** with tips $\{b, x, u\}$ (two of which lie in $f$) and interior vertices $\{y, v, o\}$, all three of which lie in the loaded tree of $P_f$ (since $oxy$ projects $oy$ and $ouv$ projects $ov$).
  - **Branch (ii) — No disjoint crossings:** Every exceptional pair consists of two crossings sharing the **same** pair in $X \times U$. The two duplicated pairs in $X \times U$ must share exactly one coordinate (if they were disjoint, crossings from different pairs would be disjoint, falling into Branch (i)). Up to relabeling, $D$ is uniquely the **double family**
    $$
    oxy,\quad ouv,\quad xua,\quad xub,\quad xvc,\quad xvd. \tag{2}
    $$
    In (2), each non-full root $f$ contains a unique repeated pair of codegree $2$ in $D$, and its third (private) vertex appears only in $f$ within $D$.

---

## 4. Simultaneous Compensation

### 4.1 Prism + seventh triple (Branch (i) critical families)

Each Branch (i) critical family $D$ chooses one isolated flag $(f, z)$ from §3 together with the pair $P \subset f$ that, with $z$, forms the three tips of the loose triangle $\{T_1, T_2, T_3\} \subset D$ whose interior vertices lie in the loaded tree of $D$ at $f$.

Suppose two distinct Branch (i) families $D, D'$ choose the **same** isolated flag $(f, z)$ and the **same** pair $P \subset f$. By disjointness of loaded trees at $f$ (§2), the interior vertex sets of the two loose triangles are disjoint; hence their six triples are all distinct and disjoint from $f$. Together with $f$ (which contains two of the three tips $P$), these $7$ triples span at most $3 + 3 + 3 + 1 = 10$ vertices (the $3$ tips, $3 + 3$ interior vertices, and the third vertex of $f \setminus P$) — forbidden!

Since $f$ has only $\binom{3}{2} = 3$ pairs $P$, any isolated flag $(f, z)$ is used at most **$3$ times** across all Branch (i) families. Moreover, an isolated flag $(f, z)$ is a size-$1$ component of $P_f$, so it is never part of any loaded component (which always contains an edge) and has balance $+30$. Reserving $2$ units per use spends at most $6 \le 30$ units of its balance and pays the entire $-2$ deficit of every Branch (i) family.

### 4.2 Private-point incidences (Branch (ii) double families)

Let $B$ be the number of non-discarded double families (2). For any triple $f$ occurring as a non-full root of at least one double family, its repeated pair (say $xu$) and its **twin** triple $g$ sharing that pair ($xub$ for $f = xua$) are **globally unique**: any other triple containing $xu$ would touch $\operatorname{supp}(D)$ in $2$ vertices, contradicting sealing! Write $a$ for the private vertex of $f$ ($f \setminus g = \{a\}$) and $b$ for the private vertex of $g$ ($g \setminus f = \{b\}$). Since no triple of (2) contains both $a$ and $b$, by sealing **no triple of $H$ contains $\{a, b\}$**.

In $P_f$, **mark** every edge coming from a triple $h \in E(H) \setminus \{f\}$ containing $a$. Every such $h$ intersects $f$ only at $a$ (otherwise $h$ shares a pair of $f$ containing $a$, contradicting sealing of (2)) and avoids $b$ (hence is disjoint from $g$). There are exactly $d(a) - 1$ marked edges in $P_f$. Moreover, no marked edge lies in the loaded tree of any double family at $f$, because in (2) no triple other than $f$ contains $a$, and sealing keeps every loaded tree inside $\operatorname{supp}(D)$.

Let $B_f$ be the number of non-discarded double families having $f$ as a non-full root. Their loaded trees at $f$ are pairwise disjoint and occupy $5B_f$ external vertices. Because $f$ contains a repeated pair, $f$ cannot be a full root of any sealed family $D$ (in a full tree every other triple of $D$ intersects the root in $1$ vertex, whereas the twin $g$ shares $2$ vertices with $f$). Thus outside those $5B_f$ vertices, every non-cyclic component of $P_f$ is a tree of size at most $5$, hence has edge-to-vertex ratio at most $4/5$, while all cyclic components together contribute at most $5$ edges. Using $\delta(H) \ge n/6$:
$$
\frac{n}{6} - 1 \le d(a) - 1 \le \frac{4}{5}(n - 3 - 5B_f) + 5.
$$
Rearranging gives $4B_f \le \left(\frac{4}{5} - \frac{1}{6}\right)n + O(1) = \frac{19}{30}n + O(1)$, i.e.,
$$
B_f \le \frac{19}{120}\,n + O(1).
$$
Since $\frac{19}{120} < \frac{20}{120} = \frac{1}{6}$, it follows that $d(a) - 1 \ge B_f - O(1)$. Summing over all triples $f$ that appear as non-full roots of double families (each double family contributes $4$ such roots, counted with multiplicity in $\sum_f B_f = 4B$), the total number $M$ of marks satisfies
$$
M \ge 4B - O(m).
$$

Finally, we verify that every mark (outside the $O(m)$ marks belonging to discarded cyclic components/families) can safely receive **$1/2$ unit** of surplus without touching the prism reserve (which uses only isolated vertices) or any critical family:
- **Unloaded tree of size $2 \le s \le 5$:** has balance $37 - 7s \ge 2$ and at most $s - 1 \le 4$ edges, so $2 \ge \frac{1}{2}(s - 1)$ easily pays $1/2$ per edge.
- **Non-discarded family $D$ loading at least one mark at a root $f$:** since $f$ has a repeated pair, $f$ is non-full in $D$. By sealing of $D$, the twin $g$ (which shares a pair with $f$) belongs to $D$ and is also non-full in $D$ (since it shares a pair with $f$). Moreover, the triple $h$ generating the mark lies in $D$ (its edge lies in the loaded component of $P_f$). Now look at the projection $P_g$: neither $f$ (shares $2$ vertices with $g$) nor $h$ (avoids $g$ completely by sealing of the double family!) projects an edge in $P_g$. Hence at most $3$ triples of $D$ project edges in $P_g$, so the loaded tree at $g$ has size **at most $4$**! In particular, $D$ is **not critical**.

  Furthermore, distinct marked roots $f_1 \ne f_2$ in $D$ have **distinct** twins $g_1 \ne g_2$ in $D$, because the repeated pair of each is uniquely determined by sealing (so $g_1 = g_2$ would imply $f_1 = f_2$). If $D$ has $j \ge 1$ roots containing marks, those $j$ roots carry at most $4j$ marks total (at most $4$ edges per non-full tree of size $\le 5$), while the $j$ distinct twins $g_1, \ldots, g_j$ are non-full roots of $D$ with loaded trees of size $\le 4$:
  - If $u(D) \in \{1, 2\}$, each such twin adds $+7$ over the minimum $-2$, giving family balance at least $-2 + 7j \ge 2j = \frac{1}{2}(4j)$.
  - If $u(D) = 3$, there are only $3$ non-full roots in $D$, each of loaded tree size $4$ ($3$ edges), so at most $9$ marks total, and the family balance $+12 \ge \frac{9}{2}$ covers all of them.

Thus the marks provide at least $M/2 - O(m) \ge 2B - O(m)$ units of surplus, completely cancelling the $-2B$ deficit of all double families. This proves (1) and completes the proof of the Theorem. $\square$
