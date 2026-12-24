# Global Density Threshold $e(G) \ge 0.1985\,n^2$, Pentagon Criterion, $n^2/2000$ $C_5$-Deletion Radius, and Petersen Local Stability (Erdős #128)

Throughout, let $G = (V, E)$ be a simple finite triangle-free graph equipped with positive vertex weights $w_v > 0$ summing to $1$. For a vertex subset $Z \subseteq V$, write $w(Z) = \sum_{v \in Z} w_v$, and denote the weighted degree of $v$ in $Z$ by $d_Z(v) = \sum_{u \in N(v) \cap Z} w_u$ (and $d(v) = d_V(v)$). Each unordered edge $uv \in E$ has weight $w_u w_v$, and $e = \sum_{uv \in E} w_u w_v$.

A **fractional half** is a vector $f : V \to [0, 1]$ with $\sum_{v \in V} w_v f_v = \frac{1}{2}$, of cost
$$C(f) = \sum_{uv \in E} w_u w_v f_u f_v, \qquad \beta = \min_f C(f).$$

**Passage from fractional halves to discrete $\lfloor n/2 \rfloor$-vertex sets (uniform weights $w_v = 1/n$).** For any two fractional vertices $u, v$ with $f_u, f_v \in (0, 1)$, shifting mass $\pm \delta$ between $f_u$ and $f_v$ changes $C(f)$ by a quadratic function of $\delta$ whose leading coefficient is $-w_u w_v \le 0$ (if $uv \in E$) or $0$ (if $uv \notin E$). By concavity, an optimal fractional half has at most one strictly fractional vertex. When $w_v = 1/n$:
- If $n$ is even, $\sum f_v = n/2$ is an integer, so the optimal half is integral ($|S| = n/2$, $e(G[S]) \le \beta n^2$).
- If $n$ is odd, the unique fractional vertex has weight $1/2$; dropping it leaves $|S| = \lfloor n/2 \rfloor$ vertices with $e(G[S]) \le \beta n^2$.

Thus $\beta \le \frac{1}{50}$ in the weighted fractional setting immediately implies the discrete bound $e(G[S]) \le n^2/50$ for some $S \subseteq V$ with $|S| = \lfloor n/2 \rfloor$ for **every** $n \ge 1$.

---

## 1. Theorem C: $C_5$-Homomorphism Deletion Radius $1/2000$

**Theorem C.** Let $G$ be a weighted simple triangle-free graph. If deleting edges of total weight $B \le \frac{1}{2000} = 0.0005$ makes $G$ homomorphic to $C_5$ (with arbitrary, possibly empty class weights), then $\beta \le \frac{1}{50}$. Equality $\beta = \frac{1}{50}$ forces $G$ to be a balanced complete blow-up of $C_5$.

### Proof of Theorem C

Choose a 5-partition $V_0, \dots, V_4$ (indexed by $\mathbb{Z}/5\mathbb{Z}$) minimizing the total weight $B$ of **extra** edges (internal or distance-2 edges). Let $w_i = w(V_i)$ and let $M$ be the total weight of missing pairs between consecutive classes. Assume for contradiction (or equality analysis) that $\beta \ge \frac{1}{50}$.

**Step 1 (Reduction to small $M$ and narrow class weights).** Set $s_i = w_{i-1} + w_{i+1} = 0.4 + d_i$ and $D = \max_i d_i \ge 0$. If $s_i \ge 0.5$ for some $i$, then $V_{i-1} \cup V_{i+1}$ has mass $\ge 0.5$ and contains only extra edges, giving a fractional half of cost $\le B \le 0.0005 < 0.02$, contradiction. Hence $\max_i s_i < 0.5$, and for every $i$ and both signs $\sigma \in \{+1,-1\}$, the remaining mass outside $V_{i-1} \cup V_{i+1} \cup V_{i+2\sigma}$ is $s_{i+\sigma} < 0.5$, so $V_{i+2\sigma}$ has sufficient mass to complete $V_{i-1} \cup V_{i+1}$ to a fractional half with partial ratio $\rho_{i,\sigma} = (0.5 - s_i)/w_{i+2\sigma} \in (0, 1)$.

Picking $i$ with $d_i = D$ and filling from the side whose adjacent full class is smaller (mass $\le s_i/2$) gives
$$0.02 \le \beta \le B + \frac{1}{2}(0.5 - s_i)s_i = B + 0.02 - 0.15\,D - \frac{D^2}{2}.$$
Thus $0.15\,D \le B \le 0.0005$, so $D \le \frac{1}{300}$. Using $w_i - 0.2 = d_{i-1} + d_i + d_{i+1}$ and $\sum d_i = 0$, we obtain $-2D \le w_i - 0.2 \le 3D$, hence $w_i \in [0.1933, 0.21]$ (in particular $w_i \ge 0.193$). Consequently $\rho_{i,\sigma} \in [0.46, 0.588]$.

Averaging the 10 fractional halves $(i, \sigma)$ yields complete-$C_5$ average $\frac{1}{10}\sum s_i(0.5 - s_i) = 0.02 - \frac{1}{10}\sum d_i^2 \le 0.02$. Each missing consecutive pair appears in 2 choices with one full and one partial endpoint (saving $\ge 2 \rho_{\min} \ge 0.92$); each internal pair costs $\le 4 + 2\rho_{\max}^2$; each distance-2 pair costs $\le 2 + 2\rho_{\max} \le 4 + 2\rho_{\max}^2$. Since $\beta \ge 0.02$:
$$0.92\,M \le (4 + 2(0.588)^2) B \implies M \le 5.11\,B \le 0.002555.$$
If $B = 0$, then $M = D = 0$ and $G$ is a balanced complete blow-up of $C_5$. Assume now $B > 0$.

**Step 2 (Simultaneous reassignment).** Let $H$ be the set of vertices missing neighbor mass at least $0.0965$ across their two consecutive classes, with total mass $h = w(H)$, and let $L = V \setminus H$. Let $T$ be the missing consecutive-pair weight inside $L$, and $U = M - T$.
- Since $w_i \ge 0.1933 > 2(0.0965) = 0.193$, any two vertices of $L$ in the same class or at distance 2 share a common neighbor in a common consecutive class; by triangle-freeness, **there are no extra edges inside $L$**.
- Double-counting missing consecutive edges incident to $H$ gives $0.0965\,h \le 2U \le 2M \le 0.00511$, hence $h < 0.054$ and $\sqrt{T} \le \sqrt{M} < 0.051$. More sharply, the only pairs double-counted in $0.0965\,h$ are missing consecutive pairs inside $H$, which form a subgraph of a $C_5$ blow-up (hence triangle-free!). By weighted Mantel's theorem ($\sum_{uv \in E'} w_u w_v \le w(H)^2/4$ for any triangle-free graph on $H$, proved by summing $d_{H}(u) + d_H(v) \le h$ over edges and applying Cauchy–Schwarz),
  $$0.0965\,h \le U + \frac{h^2}{4}.$$

Reassign each $v \in H$ to the class maximizing its neighbor mass in the two consecutive classes of $L$. Rotate/reflect $\mathbb{Z}/5\mathbb{Z}$ so the five neighbor masses of $v$ in $L$ are $(x, p, y, q, r)$ in cyclic order, assigned to the $p$-class, with $x+y$ maximal, $q \le y$, $r \le x$, $p + \max(q,r) \le x+y$. Let $m$ be the missing mass of $v$ towards its two **original** permitted classes in $L$, and let $b = p + q + r$ be its new extra mass towards $L$. By triangle-freeness, $N(v) \cap L$ is independent, so $T \ge P = p(x+y) + yq + qr + rx$. By the sharp five-mass inequality (`PROOF.md`, Section 4), $P \ge \frac{5}{9} b^2$.

Checking the cases for $(p, q, r)$:
- If $p > 0$: a neighbor of $v$ in $L$ in the $p$-class misses all of $N(v) \cap (L_x \cup L_y)$, so $x + y \le 0.0965$. Since the original permitted classes in $L$ have combined mass $\ge 0.386 - h$ and neighbor mass $\le x + y$ (by maximality of $x+y$), we get $m \ge 0.2895 - h \ge 0.281 - h$, while $b \le \sqrt{9/5}\sqrt{T} < 1.342\sqrt{T}$.
- If $p = 0$ and $qr > 0$: good neighbors in the $q$- and $r$-classes force $y, x \le 0.0965$, so $m \ge 0.193 - h$, while $P \ge q^2 + qr + r^2 \ge \frac{3}{4} b^2$, giving $b \le 1.155\sqrt{T}$.
- If only $q > 0$ (or by symmetry only $r > 0$): then $q \le y \le 0.0965$ and $yq \le T$, so $b = q \le \min(y, T/y)$. Among the two original permitted classes, at least one differs from the $x$-class and has neighbor mass $\le y$, so $m \ge 0.193 - h - y$. The ratio $\min(y, T/y)/(0.193 - h - y)$ is maximized at $y = \sqrt{T}$ or $y = 0.0965$ (increasing for $y \le \sqrt{T}$, and denominator $y(0.193 - h - y)$ concave for $y \ge \sqrt{T}$).

Hence $b \le C\sqrt{T}\,m$ in all cases (including $b = 0$), where
$$C = \max\!\left\{\frac{1.342}{0.281 - h},\; \frac{1.155}{0.193 - h},\; \frac{1}{0.193 - h - \sqrt{T}},\; \frac{2\sqrt{T}}{0.193(0.0965 - h)}\right\}.$$
Summing over $v \in H$ (using $\sum_{v \in H} w_v m_v \le U$) and applying weighted Mantel to internal edges of $H$, minimality of $B$ yields
$$B \le \frac{h^2}{4} + C\sqrt{T}\,U.$$

**Step 3 (Scalar contradiction).** Put $\lambda = B/0.0005 \in (0, 1]$ and $t = T/(0.002555\,\lambda) \in [0, 1]$, so $U \le 0.002555\,\lambda(1-t)$ and $\sqrt{T} \le 0.051\sqrt{\lambda t}$. On $[0, 0.054]$, $z \mapsto 0.0965z - z^2/4$ is strictly increasing and concave, and at $z = 0.029$ equals $0.002588 > 0.002555$; hence $h \le 0.029\,\lambda(1-t)$. Using $h + \sqrt{T} \le 0.029(1-t) + 0.051\sqrt{t} < 0.052$ and monotonicity of $\sqrt{t}/(0.0675 + 0.029t)$ on $[0, 1]$, all four terms in $C$ are strictly below $7.1$ (worst term $7.093$). Dividing $B \le h^2/4 + C\sqrt{T}\,U$ by $\lambda$ and multiplying by $1000$ gives
$$0.5 \le 0.211(1-t)^2 + 0.926\sqrt{t}(1-t) \le 0.211(1-t)^2 + 0.926(0.25 + t)(1-t) = 0.4425 + 0.2725\,t - 0.715\,t^2 < 0.47,$$
a contradiction. $\square$

---

## 2. Elementary Proof of the $\alpha \ge 2/5$ Independence Case

*(Included for self-containment; for unweighted graphs this is Corollary 3.7 of Razborov, Sbornik Math. 2022, and we do not claim priority for this lemma.)*

**Lemma I.** If a weighted simple triangle-free graph has an independent set $A$ of maximum mass $a \ge 0.4$, then $\beta \le \frac{1}{2}a(0.5 - a) \le \frac{1}{50}$.

*Proof.* If $a \ge 0.5$, choose a fractional half inside $A$ of cost $0$. Otherwise $0.4 \le a < 0.5$; set $t = 0.5 - a \in (0, 0.1]$. Let $H = \{v \notin A : d_A(v) > a/2\}$. Any two vertices in $H$ share a neighbor in $A$, so $H$ is independent and $w(H) \le a$ by maximality of $A$. Thus $L = V \setminus (A \cup H)$ has mass $\ell \ge 1 - 2a = 2t$. For $v \in L$, define the deficit $\delta_v = a/2 - d_A(v) \ge 0$. Selecting $A$ together with a fractional mass $t$ inside $L$ (weights $f_v \in [0, 1]$ with $\sum_{v \in L} w_v f_v = t$) has cost
$$\sum_{v \in L} w_v f_v d_A(v) + \sum_{uv \in E(L)} w_u w_v f_u f_v = \frac{at}{2} - \sum_{v \in L} w_v f_v \delta_v + \sum_{uv \in E(L)} w_u w_v f_u f_v,$$
so it suffices that the internal $L$-edge cost does not exceed $\sum_{v \in L} w_v f_v \delta_v$.

If $L$ contains an independent set of mass $\ge t$, choose mass $t$ inside it (zero internal cost). Otherwise every neighborhood in $L$ is independent of mass $< t$, so $d_L(v) < t$ for all $v \in L$. Set $U = \{v \in L : \delta_v \ge t\}$ with mass $u = w(U)$. For any selection inside $U$, every edge touching $U$ has cost bounded by $\sum_{v \in U} w_v f_v d_L(v) \le \sum_{v \in U} w_v f_v \delta_v$. If $u \ge t$, take mass $t$ from $U$ and stop.

Otherwise $u < t$: select all of $U$ and set $V' = L \setminus U$, $D = \sum_{v \in V'} w_v \delta_v$. For each $x \in A$, let $I_x = N(x) \cap V'$ (independent). If $w(I_x) \ge t - u$ for some $x$, complete $U$ from $I_x$ (all new internal edges touch $U$ and are already paid for). Otherwise pick $x \in A$ with probability $w_x/a$, take all of $I_x$, and fill the remaining mass $r_x = t - u - w(I_x) > 0$ arbitrarily from $V' \setminus I_x$ (feasible since $w(V') = \ell - u \ge 2t - u > t - u$). Every internal edge in $V'$ selected touches the filler (since $I_x$ is independent), costing at most $t r_x$. By double-counting:
$$\mathbb{E}[w(I_x)] = \sum_{v \in V'} w_v \frac{d_A(v)}{a} = \frac{\ell - u}{2} - \frac{D}{a} \ge t - \frac{u}{2} - \frac{D}{a} \implies \mathbb{E}[r_x] \le \frac{D}{a}.$$
Meanwhile, for every $v \in V'$ we have $\delta_v < t$, so $d_A(v) > a/2 - t \ge t$ (using $a \ge 0.4 \iff a/2 \ge 2t$). Therefore
$$\mathbb{E}\!\left[\sum_{v \in I_x} w_v \delta_v\right] = \sum_{v \in V'} w_v \delta_v \frac{d_A(v)}{a} \ge \frac{t D}{a} \ge t\,\mathbb{E}[r_x].$$
Thus some $x \in A$ yields total cost $\le at/2 \le 0.02$. $\square$

---

## 3. Theorems A and B: Pentagon Degree-Sum $\ge 1.991$ and Global Density $e \ge 0.1985$

**Theorem B (Pentagon criterion).** If a weighted simple triangle-free graph $G$ contains a 5-cycle $v_0 v_1 v_2 v_3 v_4$ with $\sum_{i=0}^{4} d(v_i) \ge 1.991$, then $\beta \le \frac{1}{50}$.

**Theorem A (Global density criterion).** If a weighted simple triangle-free graph $G$ satisfies $e \ge \frac{397}{2000} = 0.1985$, then $\beta \le \frac{1}{50}$. In particular, every simple triangle-free graph on $n \ge 1$ vertices with $e(G) \ge 0.1985\,n^2$ has an induced subgraph on $\lfloor n/2 \rfloor$ vertices with at most $n^2/50$ edges.

### Common Pentagon-Clone Assignment

Assume $\beta > 0.02$ (hence maximum independent mass $\alpha < 0.5$). Given a 5-cycle $v_0, \dots, v_4$, set $q = 2 - \sum_{i=0}^{4} d(v_i)$. Since $G$ is triangle-free, every vertex $u \in V$ touches at most two vertices of the cycle, and if it touches two they must be non-consecutive $v_{i-1}, v_{i+1}$ for a unique $i \in \mathbb{Z}/5\mathbb{Z}$; call $u$ a *clone* of $i$ (each $v_i$ itself is a clone of $i$). Two clones of the same type or at distance 2 share a common neighbor on the cycle, so **there are no extra edges between clones**. Let $x, y$ be the masses of vertices with 1 and 0 contacts on the cycle, respectively; double-counting edges to the cycle yields $\sum d(v_i) = 2(1 - x - y) + x$, so $q = x + 2y$.

Extend the clone labels to a full 5-partition as follows:
- If $u$ touches only $v_i$, it has no clone neighbors in types $i \pm 1$; its clone neighbors lie in types $i, i \pm 2$. Assign $u$ to $i+1$ or $i-1$, keeping type $i$ and the larger of its two neighbor masses in $i \pm 2$. Because $i+2$ and $i-2$ are consecutive and $N(u)$ is independent, its lost (extra) clone-neighbor mass is $\min(a,b) \le \min(0.25, \sqrt{M})$, where $M$ is the missing consecutive-edge weight of the **full** assignment.
- If $u$ touches 0 cycle vertices, assign $u$ to maximize its permitted clone-neighbor mass. Its extra clone-neighbor mass is at most $\min(0.5, \sqrt{1.8 M})$ (in fact $\le 0.3$ and $\le \sqrt{1.8 M}$ by the sharp five-mass inequality).

Adding weighted Mantel's bound $(x+y)^2/4 \le q^2/4$ for edges among non-clones yields
$$B \le \min(0.25\,q,\; q\sqrt{M}) + \frac{q^2}{4}.$$

### Proof of Theorem B ($q \le 0.009$)

For **any** 5-partition with $B \le b < 0.02$, the reduction of Theorem C (Step 1, under $\beta > 0.02$) gives
$$D \le \frac{b}{0.15}, \qquad 0.2 - 2D \le w_i \le 0.2 + 3D, \qquad 2\rho_{\min} M \le (4 + 2\rho_{\max}^2) B,$$
with $\rho_{\min} \ge (0.1 - D)/(0.2 + 3D)$ and $\rho_{\max} \le \min(1, (0.1 + 4D)/(0.2 - 2D))$ whenever $D < 0.1$.

Whenever $M \le K B$, combining $B \le q\sqrt{K B} + q^2/4$ with $q\sqrt{KB} \le (B + K q^2)/2$ gives $B \le (K + 0.5) q^2$.
- Starting from $q \le 0.009$: $B \le 0.25(0.009) + (0.009)^2/4 < 0.0023$. Then $D \le 0.01534$, $\rho \in [0.34, 1]$, so $M \le 9B$ and $B \le 9.5(0.009)^2 < 0.0008$.
- Second pass with $b = 0.0008$: $D \le 0.00534$, $\rho \in [0.438, 0.642]$, so $M \le 5.6 B$ and $B \le 6.1(0.009)^2 = 0.0004941 < 0.0005$, contradicting Theorem C. $\square$

### Proof of Theorem A ($e \ge 0.1985$)

If $\alpha \ge 0.4$, Lemma I gives $\beta \le 0.02$. Assume henceforth $\alpha < 0.4$ and $\beta > 0.02$.

**Step 1 (Existence of a low-deficit pentagon).** Since $\alpha < 0.4$, every vertex has positive deficit $0.4 - d(v) > 0$, and $\sum_v w_v(0.4 - d(v)) = 0.4 - 2e \le 0.003$. Temporarily delete the set of vertices with deficit $> 0.025$; its mass $u$ satisfies $u < 0.003/0.025 = 0.12$. The remaining induced subgraph $G'$ has mass $1 - u > 0.88$ and cannot be bipartite (else a bipartition class would have mass $> 0.44 > \alpha$). Every vertex in $G'$ has internal degree at least $0.375 - u > \frac{2}{7}(1 - u)$ (margin $> 0.00357$ at $u = 0.12$). Let $g$ be the odd girth of $G'$; if $g \ge 7$, a shortest odd cycle $C$ is induced and no vertex of $G'$ can touch $\ge 3$ vertices of $C$ (otherwise consecutive contacts on $C$ would split $C$ into arcs of length $\ge 2$, at least one odd of length $\le g - 4$, forming a shorter odd cycle). Summing internal degrees over $C$ gives $g \cdot \frac{2}{7}(1-u) < \sum_{v \in C} d_{G'}(v) \le 2(1-u)$, impossible for $g \ge 7$. Thus $G'$ contains a pentagon $C_5$ with deficit $\le 5(0.025) = 0.125$.

**Step 2 (Bounding $q$ and $M$).** In $G$, choose a pentagon minimizing $q$, so $q \le 0.125$. Replacing $v_i$ by any clone of $i$ produces another pentagon, so every clone of $i$ has deficit at least that of $v_i$. Each clone class $C_i$ has mass at least $0.2 - q$: indeed total clone mass is $\ge 1 - q$, while the other four clone classes split into two non-consecutive (hence independent) pairs, each of mass $< 0.4$, leaving $w(C_i) \ge (1 - q) - 0.8 = 0.2 - q$. Summing deficits over the five clone classes yields
$$(0.2 - q) q \le \sum_{i=0}^{4} w(C_i)(0.4 - d(v_i)) \le 0.003.$$
Since $q \mapsto (0.2 - q)q$ is concave and exceeds $0.003$ at both $q = 0.0164$ (`0.003011`) and $q = 0.125$ (`0.009375`), we obtain **$q < 0.0164$**.

In the common clone assignment, every class has $w_i \ge 0.2 - q > 0.1836$. In general, whenever $w_i \ge 0.2 - a$ with $a \ge 0$, writing $w_i = (0.2 - a) + r_i$ with $\sum r_i = 5a$ gives $\sum w_i w_{i+1} = 5(0.2 - a)^2 + 2(0.2 - a)(5a) + \sum r_i r_{i+1} \le 0.2 - 5a^2 + (5a)^2/4 = 0.2 + 1.25 a^2$ (by Mantel on $C_5$). Using $e = \sum w_i w_{i+1} - M + B$, $e \ge 0.1985$, and $B \le q\sqrt{M} + q^2/4$:
$$M \le (0.2 - 0.1985) + 1.5 q^2 + q\sqrt{M} = 0.0015 + 1.5(0.0164)^2 + 0.0164\sqrt{M} \implies M < 0.0028.$$

**Step 3 (Two reassignments).** We establish the following reassignment lemma: from **any** 5-partition satisfying columns 1–2 of either row below, one simultaneous reassignment yields a new 5-partition with extra-edge weight $B'$ satisfying the last column:

| Row | $w_i \ge A$ | $M \le M_0$ | $H_0$ | $J$ | $C_0$ | $B' \le$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | `0.18` | `0.0028` | `0.035` | `0.053` | `8.1` | `0.00065` |
| 2 | `0.19` | `0.0023` | `0.027` | `0.048` | `7.2` | `0.00050` |

*Proof of the table.* Apply the simultaneous reassignment of Theorem C (Step 2) with missing-mass threshold $A/2$. Set $t = T/M_0 \in [0, 1]$ and $U = M - T \le M_0(1-t)$. Double-counting gives $h \le 4U/A \le 4M_0/A < A$ and $\frac{A}{2}h - \frac{h^2}{4} \le U$. In both rows $\frac{A}{2} H_0 - \frac{H_0^2}{4} > M_0$, so by concavity and monotonicity on $[0, 4M_0/A]$ we get $h \le H_0(1-t)$, while $\sqrt{T} \le J\sqrt{t} < A/2$ and $h < A/2$.

For each $v \in H$, the three neighbor-mass cases of Theorem C give $b \le C_0 \sqrt{T}\,m$ because
$$\max\!\left(\frac{1.342}{1.5A - h},\; \frac{1.155}{A - h},\; \frac{1}{A - h - \sqrt{T}},\; \frac{2\sqrt{T}}{A(A/2 - h)}\right) \le C_0$$
(verified exactly in `checks/check_density_c3.py`: $8.004 < 8.1$ in Row 1, $7.086 < 7.2$ in Row 2, using $h + \sqrt{T} \le H_0 + J^2/(4H_0)$ and monotonicity of $\sqrt{t}/(A/2 - H_0 + H_0 t)$ since $2H_0 < A/2$). By weighted Mantel on $H$,
$$B' \le \frac{h^2}{4} + C_0\sqrt{T}\,U \le \frac{H_0^2}{4}(1-t)^2 + C_0 J M_0 (0.25 + t)(1-t),$$
whose exact maxima on $[0, 1]$ are $0.0006301 < 0.00065$ (Row 1) and $0.0004029 < 0.00050$ (Row 2).

**Step 4 (Chaining the two rows).** Apply Row 1 to the common clone assignment ($w_i > 0.18$, $M < 0.0028$), obtaining a partition with $B' \le 0.00065$. Under $\beta > 0.02$, the reduction of Theorem B gives $w'_i \ge 0.2 - 2(0.00065)/0.15 > 0.1913 > 0.19$. Applying the Mantel bound with $a = 0.01$ gives $M' \le 0.0015 + 1.25(0.01)^2 + 0.00065 = 0.002275 < 0.0023$. Now apply Row 2 to obtain a partition with $B'' \le 0.0005$, contradicting Theorem C. $\square$

---

## 4. Theorem D: Unilateral Local Stability Around the Petersen Graph

**Theorem D.** Let $G$ be a weighted simple triangle-free graph admitting a 10-partition indexed by the 2-subsets of $\{1,2,3,4,5\}$ with class masses in $[0.099, 0.101]$, where pairs between **disjoint** 2-subsets are permitted (Petersen edges) and all other pairs (same or intersecting 2-subsets) are extra. If the total weight $M$ of missing permitted pairs satisfies $M \le \frac{1}{50000} = 0.00002$ (with **no prior bound on extra edges**), then $\beta \le \frac{1}{50}$. Equality $\beta = \frac{1}{50}$ forces $G$ to be a balanced complete blow-up of the Petersen graph.

### Proof of Theorem D

**Step 1 (Good core and vertex classification).** Let $H$ be the set of vertices missing permitted neighbor mass $\ge 0.045$, of total mass $h \le 2M/0.045 < 0.0009$, and let $L = V \setminus H$. Every class in $L$ keeps mass $> 0.098$. Any two vertices of $L$ in the same or intersecting 2-subsets share a common disjoint 2-subset (mass $> 0.098 > 2(0.045)$), hence share a common neighbor; thus **there are no extra edges inside $L$**.

For each $v \in H$, call a Petersen type *strong* if $v$ has neighbor mass $\ge 0.0045$ in that class of $L$. Since $(0.0045)^2 = 2.025 \times 10^{-5} > M$ and $N(v) \cap L$ is independent, all strong types of $v$ pairwise intersect. Any type disjoint from some strong type contributes a weak–strong missing product; summing without repetition shows that the total neighbor mass of $v$ in all types disjoint from at least one strong type is at most $M/0.0045 < 0.00445$.

By Erdős–Ko–Rado / elementary case check on 2-subsets of $\{1,\dots,5\}$, a family of $\ge 3$ pairwise intersecting 2-subsets is either a **star** centered at some letter $i \in \{1,\dots,5\}$ or the **triangle** of three pairs inside some 3-subset $T$.
- If the strong types of $v$ form a star of size $\ge 3$ at letter $i$, place $v$ in a special set $S_i$ (outside the 4-pair star at $i$, every pair is disjoint from at least one strong pair, so $v$'s neighbor mass in $L$ outside the $i$-star is $< 0.00445$).
- Otherwise, pick a 3-subset $T$ containing all strong types of $v$, and reassign $v$ to the complementary 2-subset $\{1,\dots,5\} \setminus T$ (whose three permitted neighbors in Petersen are the three pairs of $T$). Call the resulting 10 classes (excluding $\bigcup_i S_i$) the *ordinary* classes.

For a reassigned ordinary vertex $v \in H$, let $m, b$ be its missing permitted mass and extra mass towards $L$ in the **new** partition. Counting strong types $k \in \{0,1,2,3\}$:
- $k \in \{0, 1, 2\}$: $m \ge (3-k)(0.098 - 0.0045)$, while $b \le 7(0.0045)$ ($k=0$), $b \le 6(0.0045) + 0.00445$ ($k=1$), and $b \le 2(0.0045) + 0.00445$ ($k=2$; among the 5 pairs meeting two strong pairs $ab, ac$, three are the permitted triangle).
- $k = 3$: all 7 non-permitted types are disjoint from some strong pair, so $b \le 0.00445$; if $b > 0$, a good neighbor outside $T$ forces some permitted type to have neighbor mass $< 0.045$, giving $m \ge 0.098 - 0.045 = 0.053$.

Every extra edge between two reassigned ordinary vertices connects two classes sharing a common permitted good class of mass $> 0.098$; their neighborhoods there are disjoint, so their $m$-values sum to $\ge 0.098$. Charge the edge to an endpoint with $m \ge 0.049$ (total charged mass $c \le h < 0.0009$ per vertex). In all cases,
$$3(b + c) \le 0.61\,m,$$
strictly whenever $m > 0$.

**Step 2 (Five fractional halves).** Let $s_i = w(S_i)$, $S = \sum_{i=1}^{5} s_i \le h < 0.0009$, and let $w_a = 0.1 + \delta_a \in [0.098, 0.102]$ be the ordinary class weights. For each letter $i \in \{1,\dots,5\}$, select $S_i$ together with the 6 ordinary classes avoiding $i$ (which induce a perfect matching of 3 Petersen edges). Set $z_i = \sum_{a \not\ni i} \delta_a$ and $r_i = 0.1 + z_i + s_i \in [0.088, 0.113]$. From each of the 3 matched Petersen edges, proportionally remove mass $r_i/3$ from its smaller endpoint class (feasible since $r_i/3 < 0.038 < 0.098$), leaving total selected mass exactly $0.5$.

Across the 5 choices:
- Each permitted ordinary pair appears in **exactly one** choice, retaining weight factor at least $1 - 0.113/(3 \cdot 0.098) > 0.615 > 0.61$.
- Each extra ordinary pair appears in at most 3 choices (3 if same class, 2 if intersecting). Summing the 5 costs, every ordinary extra edge is absorbed by the reassigned–good missing edges via $3(b+c) \le 0.61\,m$, leaving good–good and reassigned–reassigned missing edges intact.
- Edges incident to $S_i$ in choice $i$ cost at most $s_i(0.00445 + h) < 0.00535\,s_i$.

In the complete Petersen blow-up on ordinary classes, let $Q_i$ be the sum of the 3 products $\delta_a \delta_b$ and $L_i$ the sum of the 3 absolute differences $|w_a - w_b|$ over the matching avoiding $i$. Expanding choice $i$'s ideal cost gives
$$0.03 + 0.1 z_i + Q_i - r_i\!\left(0.1 + \frac{z_i + L_i}{6}\right) = 0.02 - \frac{z_i}{60} - 0.1 s_i + Q_i - \frac{z_i^2}{6} - \frac{s_i z_i}{6} - \frac{r_i L_i}{6}.$$
Since $\sum_{i=1}^5 z_i = -3S$ and $|z_i| \le 0.012$, summing the linear and $s_i z_i$ terms over $i = 1, \dots, 5$ yields at most $(0.05 - 0.1 + 0.002)S = -0.048\,S$.

Let $R = \max_a w_a - \min_a w_a \le 0.004$. Because every proper cut of the Petersen graph has at least 3 edges (on the smaller side of size $j \le 5$, Mantel gives $\le \lfloor j^2/4 \rfloor$ internal edges, so cut size $\ge 3j - 2\lfloor j^2/4 \rfloor \ge 3$), level-set integration yields $\sum_i L_i \ge 3R$, and thus $\sum r_i L_i / 6 \ge 0.044\,R$. Since Petersen is 3-regular and the variance of 10 numbers in an interval of length $R$ is at most $R^2/4$:
$$\sum_{i=1}^{5} Q_i \le \frac{3}{2} \sum_a \delta_a^2 \le \frac{3}{2}\!\left(10\frac{R^2}{4} + 10\left(\frac{S}{10}\right)^2\right) = 3.75 R^2 + 0.15 S^2 \le 0.015 R + 0.000135 S.$$
Summing all 5 halves gives
$$\sum_{i=1}^{5} C(f_i) \le 0.1 + (0.015 - 0.044)R + (0.000135 + 0.00535 - 0.048)S \le 0.1,$$
so $\beta \le \frac{1}{50}$. Equality forces $R = S = 0$, no missing permitted edges between good or reassigned vertices, and $m = 0$ for every reassigned vertex (hence $b = c = 0$), leaving a balanced complete blow-up of the Petersen graph. $\square$
