# Proofs of Explicit Local and Deletion-Distance Stability Around $C_5$ (Erdős #128)

Throughout, let $G = (V, E)$ be a simple triangle-free graph on $n \ge 1$ vertices. Vertex-set masses are normalized by $n$, and unordered edge counts are normalized by $n^2$. Let
$$\beta(G) = \frac{1}{n^2} \min_{\substack{S \subseteq V \\ |S| = \lfloor n/2 \rfloor}} e(G[S]).$$

---

## 1. The Ten-Halves Averaging Identity

Let $V_0, \dots, V_4$ be a partition of $V$ indexed by $\mathbb{Z}/5\mathbb{Z}$ with class proportions $w_i = |V_i|/n$. Denote by $M$ the normalized number of **missing** edges between consecutive classes $(V_i, V_{i+1})$ and by $B$ the normalized number of **extra** edges not between consecutive classes (both internal edges within a class $V_i$ and distance-2 edges between $V_i$ and $V_{i+2}$).

Set $s_i = w_{i-1} + w_{i+1}$ and $t_i = \frac{1}{2} - s_i$. Whenever $\max_i s_i < \frac{1}{2}$, we have $1 - s_i - w_{i \pm 2} = w_i + w_{i \mp 2} = s_{i \pm 1} < \frac{1}{2}$, so $t_i < w_{i \pm 2}$ for every $i$ and both signs $\pm$.

For each of the 10 pairs $(i, \sigma) \in (\mathbb{Z}/5\mathbb{Z}) \times \{+1, -1\}$, form a random vertex subset $S_{i,\sigma}$ of size **exactly** $\lfloor n/2 \rfloor$ by taking $V_{i-1} \cup V_{i+1}$ in full (exact integer size $n s_i$) together with a uniformly random subset of $\lfloor n t_i \rfloor$ vertices from $V_{i + 2\sigma}$. Since $n s_i$ is an integer, $|S_{i,\sigma}| = n s_i + \lfloor n t_i \rfloor = \lfloor n/2 \rfloor$.

Let $\rho_{i,\sigma} = t_i / w_{i + 2\sigma} \in (0, 1)$, and let $k = \lfloor n t_i \rfloor$, $N = n w_{i + 2\sigma}$. Under uniform random sampling of $k$ vertices from $N$:
- Every vertex in $V_{i + 2\sigma}$ is included with probability $k/N \le \rho_{i,\sigma}$.
- Every pair of distinct vertices in $V_{i + 2\sigma}$ is included with probability $\frac{k(k-1)}{N(N-1)} \le \left(\frac{k}{N}\right)^2 \le \rho_{i,\sigma}^2$ (and $0$ if $k \le 1$).

Because every **present** edge has nonnegative inclusion probability bounded above by its fractional value (with $\rho_{i,\sigma}$ replacing $k/N$), the expected discrete cost $\mathbb{E}[e(G[S_{i,\sigma}])]/n^2$ is at most the fractional cost in $G$, for every $n \ge 1$ (odd or even). In the complete $C_5$ blow-up, the fractional average over all 10 choices equals
$$\frac{1}{10} \sum_{i=0}^{4} s_i t_i = \frac{1}{10} \sum_{i=0}^{4} \left(\frac{2}{5} + d_i\right)\left(\frac{1}{10} - d_i\right) = \frac{1}{50} - \frac{1}{10} \sum_{i=0}^{4} d_i^2,$$
where $d_i = s_i - \frac{2}{5}$ satisfies $\sum_i d_i = 0$.

Across the 10 choices:
- Each **consecutive** pair $(u, v) \in V_j \times V_{j+1}$ is included in exactly 2 choices (namely $(j-1, +1)$ and $(j+2, -1)$), with one endpoint full and one partial; each missing consecutive edge saves $\frac{1}{10}(\rho_{j-1,+1} + \rho_{j+2,-1})$.
- Each **internal** pair inside $V_j$ is included in 4 choices as a full–full pair and in 2 choices as a partial–partial pair, costing at most $\frac{1}{10}(4 + \rho_{j-2,+1}^2 + \rho_{j+2,-1}^2)$.
- Each **distance-2** pair between $V_j$ and $V_{j+2}$ is included in 2 choices as a full–full pair and in 2 choices as a full–partial pair, costing at most $\frac{1}{10}(2 + \rho_{j,+1} + \rho_{j+2,-1})$.

*(Remark: If we only require a fractional half-weight vector $x \in [0,1]^V$ with $\sum_v x_v = n/2$, no rounding is needed and every proof below holds identically for finite weighted triangle-free graphs.)*

---

## 2. Theorem 1: Unilateral Local Stability and Linear Margin

**Theorem 1.** Let $G$ be a simple triangle-free graph on $n \ge 1$ vertices admitting a 5-partition $V_0, \dots, V_4$ with $w_i = |V_i|/n \in [0.19, 0.21]$ for all $i$ and $M \le \frac{1}{5000}$ (with no prior assumption on $B$). Then there exists a reassigned 5-partition $V'_0, \dots, V'_4$ with defects $M', B'$ and class spread $R' = \max_i w'_i - \min_i w'_i$ such that
$$\beta(G) \le \frac{1}{50} - 0.001\,M' - 0.00009\,R' \le \frac{1}{50}.$$
In particular, if $\beta(G) \ge \frac{1}{50} - \varepsilon$, then editing at most $1140\,\varepsilon n^2$ pairs while preserving the reassigned partition produces a complete $C_5$ blow-up whose class sizes differ by at most $(\varepsilon/0.00009)n$; exact equality $\beta(G) = \frac{1}{50}$ forces $G$ to be a balanced complete blow-up of $C_5$ (in particular $5 \mid n$).

### Proof of Theorem 1

**Step 1 (Good core).** Call a vertex $v \in V_i$ *exceptional* if it misses more than $0.04\,n$ neighbors in the union $V_{i-1} \cup V_{i+1}$ of its two consecutive classes, and let $E \subseteq V$ be the set of exceptional vertices with normalized mass $D = |E|/n$. Double-counting missing consecutive edges gives $0.04\,D \le 2M \le 0.0004$, so $D \le 0.01$. More tightly, summing missing consecutive degrees over $v \in E$ counts pairs with one endpoint in $E$ once and pairs inside $E$ at most twice, so
$$0.04\,D \le M + \frac{D^2}{2}.$$
The function $f(z) = 0.04z - z^2/2$ is strictly increasing on $[0, 0.01]$ and satisfies $f(0.006) = 0.000222 > 0.0002 \ge M$, hence $D < 0.006$.

Define the five good core classes $U_i = V_i \setminus E$. Each has mass $|U_i|/n \ge 0.19 - D > 0.184$. Any two good vertices $u, v$ in the same class or at distance 2 share a common consecutive class $U_j$; since each misses at most $0.04\,n$ vertices in $U_j$ and $|U_j| > 0.184\,n > 0.08\,n$, they share a common neighbor in $U_j$. Because $G$ is triangle-free, **there are no extra edges between good vertices**.

**Step 2 (Reassignment of $E$).** Keep every good vertex in its original class. For each $v \in E$, let $a_i = |N(v) \cap U_i|/n$, and assign $v$ to a class $j$ maximizing $a_{j-1} + a_{j+1}$. The resulting reassigned partition $V'_0, \dots, V'_4$ has proportions $w'_i \in [0.184, 0.216]$ (so $|w'_i - 0.2| \le 0.016$).

Fix $v \in E$. Rotate and reflect $\mathbb{Z}/5\mathbb{Z}$ so the five neighborhood masses in cyclic order are $(x, p, y, q, r)$, where $v$ is assigned to the class of $p$, the sum $x + y$ is maximal among non-consecutive pairs, and $x \ge y$. By maximality of $x + y$,
$$q \le y, \qquad r \le x, \qquad p + q \le x + y, \qquad p + r \le x + y.$$
Since $G$ is triangle-free, $N(v)$ is an independent set, so all pairs between $N(v) \cap U_i$ and $N(v) \cap U_{i+1}$ are missing consecutive edges of the **original** partition (since good vertices keep their original classes). Therefore
$$M \ge p(x + y) + yq + qr + rx.$$
Let $\mu = \min(q, r)$ and $b = p + q + r$ (the mass of good neighbors of $v$ outside its two permitted consecutive classes). Using $x \ge r$, $y \ge q$, and $x + y \ge p + \mu$:
$$p(x+y) + yq + qr + rx - \frac{(p+q+r)^2}{2} \ge \frac{p^2}{2} - p\mu + \frac{q^2 + r^2}{2} = \frac{(p - \mu)^2 + \mu^2 + (\max(q,r) - \mu)^2 + 2\mu(\max(q,r)-\mu)}{2} \ge 0.$$
Hence $b^2 \le 2M \le 0.0004$, so **$b \le 0.02$**.

**Step 3 (Charging extra edges to $E$–good missing edges).** For each $v \in E$, let $m_v$ be the normalized mass of missing edges between $v$ and its two permitted consecutive good classes (those corresponding to $x$ and $y$).
- Every extra edge inside $E$ connects two vertices whose reassigned classes are identical or at distance 2, hence share a common consecutive good class $U_j$ of mass $> 0.184$. Since $G$ is triangle-free, the two endpoints have no common neighbor in $U_j$, so $m_u + m_v \ge 0.184$. Charge each extra $E$–$E$ edge to an endpoint with $m_v \ge 0.092$; the total extra $E$–$E$ mass charged to any $v \in E$ is at most $D \le 0.006$.
- Every extra $E$–good edge incident to $v$ has total mass $b = p + q + r \le 0.02$.

In the ten-halves scheme on the reassigned partition $V'_0, \dots, V'_4$, we have $w'_i \in [0.184, 0.216]$ and $t'_i \in [0.068, 0.132]$, so $\rho'_{i,\sigma} \in [0.068/0.216,\; 0.132/0.184]$. Consequently:
- Each missing consecutive edge saves at least $2(0.068/0.216)/10 > 0.06296 > 0.062$.
- Each extra internal edge costs at most $(4 + 2 \cdot 1)/10 = 0.6$.
- Each extra distance-2 edge costs at most $(2 + 2(0.132/0.184))/10 < 0.3435 < 0.344$.

We now check that for every $v \in E$, the total extra edge cost charged to $v$ is strictly below $0.059\,m_v$ (leaving at least $0.003\,m_v$ of unused savings) and the unweighted extra mass charged to $v$ is at most $0.14\,m_v$:
1. **Case $b = 0$:** either no extra edge is charged to $v$, or $m_v \ge 0.092$ and extra mass $\le 0.006$, giving
   $$0.6(0.006) = 0.0036 < 0.059(0.092) = 0.005428, \qquad 0.006 \le 0.14(0.092) = 0.01288.$$
2. **Case $b > 0$ and $x \le 0.04$:** then $y \le x \le 0.04$, so $m_v \ge 2(0.184 - 0.04) = 0.288$, while total extra mass $\le b + 0.006 \le 0.026$, giving
   $$0.6(0.026) = 0.0156 < 0.059(0.288) = 0.016992, \qquad 0.026 \le 0.14(0.288) = 0.04032.$$
3. **Case $b > 0$ and $x > 0.04$:** in cyclic order $(x, p, y, q, r)$, both the $p$-class and $r$-class are consecutive to the $x$-class. Any good neighbor of $v$ in either class would miss the entire set $N(v) \cap U_x$ of mass $x > 0.04$ (triangle-freeness), contradicting that it is a good vertex. Thus $p = r = 0$, so $b = q > 0$. A good neighbor of $v$ in the $q$-class similarly misses $N(v) \cap U_y$, forcing $y \le 0.04$ and hence $m_v \ge 0.184 - 0.04 = 0.144$. Moreover $q \le y$ and $yq \le M \le 0.0002$ imply $q \le \sqrt{0.0002} < 0.01415$. Because $v$ is assigned to the $p$-class, edges to the $q$-class are at **distance 2** (cost $\le 0.344$), while charged $E$–$E$ edges have mass $\le 0.006$ (cost $\le 0.6$). Thus
   $$0.344(0.01415) + 0.6(0.006) = 0.0084676 < 0.059(0.144) = 0.008496, \qquad 0.01415 + 0.006 = 0.02015 \le 0.14(0.144) = 0.02016.$$

Summing over $v \in E$ with weight $1/n$ uses each $E$–good missing edge at most once (since it has a unique endpoint in $E$), leaves all good–good and $E$–$E$ missing edges untouched, and charges every extra edge at least once. Therefore:
$$B' \le 0.14\,M' \qquad \text{and} \qquad \beta(G) \le \frac{1}{50} - 0.003\,M'.$$

**Step 4 (Linear stability margin in $R'$).** Set $z_i = w'_i - 0.2$ (so $|z_i| \le 0.016$ and $\sum z_i = 0$) and $d_i = s'_i - 0.4 = z_{i-1} + z_{i+1}$. For each of the 10 choices $(i, \sigma)$, the fill class is $i + 2\sigma$, and the unique full class adjacent to it in $C_5$ is $j = i + \sigma$. Define $L_{i,\sigma} = z_{i+\sigma} - 2 d_i$. The exact fractional cost of choice $(i, \sigma)$ in the complete $C_5$ blow-up is
$$t'_i w'_{i+\sigma} = (0.1 - d_i)(0.2 + z_{i+\sigma}) = 0.02 + \left(0.1 + \frac{z_{i+\sigma}}{2}\right) L_{i,\sigma} - \frac{z_{i+\sigma}^2}{2}.$$
Observe that $\sum_{i,\sigma} L_{i,\sigma} = 0$. Pairing $(i,+1)$ and $(i,-1)$ gives $|L_{i,+1}| + |L_{i,-1}| \ge |L_{i,+1} - L_{i,-1}| = |z_{i+1} - z_{i-1}|$. Since the pairs $\{i-1, i+1\}$ form a 5-cycle visiting both $\max z$ and $\min z$,
$$\sum_{i,\sigma} |L_{i,\sigma}| \ge \sum_{i=0}^{4} |z_{i+1} - z_{i-1}| \ge 2 R'.$$
Because $\sum L_{i,\sigma} = 0$, the negative entries sum to at most $-R'$, so some choice $(i^*, \sigma^*)$ satisfies $L_{i^*,\sigma^*} \le -R'/10$. Using $0.1 + z_{i^*+\sigma^*}/2 \ge 0.092$, its complete-$C_5$ cost is at most $0.02 - 0.0092 R'$. Adding all extra edges $B' \le 0.14 M'$ and discarding missing-edge savings gives
$$\beta(G) \le \frac{1}{50} - 0.0092\,R' + 0.14\,M'.$$
Taking $0.99$ times $\beta \le \frac{1}{50} - 0.003\,M'$ plus $0.01$ times $\beta \le \frac{1}{50} - 0.0092\,R' + 0.14\,M'$ yields
$$\beta(G) \le \frac{1}{50} - 0.00157\,M' - 0.000092\,R' \le \frac{1}{50} - 0.001\,M' - 0.00009\,R'.$$
If $\beta(G) \ge \frac{1}{50} - \varepsilon$, then $M' \le 1000\varepsilon$, $B' \le 0.14 M' \le 140\varepsilon$ (total edits $\le 1140\varepsilon n^2$), and $R' \le \varepsilon/0.00009$. When $\varepsilon = 0$, we obtain $M' = B' = R' = 0$. $\square$

---

## 3. Theorem 2: Deletion-Distance Stability Without Balance or Density Hypotheses

**Theorem 2.** Let $G$ be a simple triangle-free graph on $n \ge 1$ vertices. If there exists an arbitrary 5-partition $V_0, \dots, V_4$ (allowing empty classes) whose normalized extra-edge density satisfies $B \le \frac{3}{100000}$ — equivalently, if deleting at most $3n^2/100000$ edges makes $G$ homomorphic to $C_5$ — then $\beta(G) \le \frac{1}{50}$. Equality holds only if $G$ is a balanced complete blow-up of $C_5$.

### Proof of Theorem 2

Let $w_i = |V_i|/n$, $s_i = w_{i-1} + w_{i+1}$, $d_i = s_i - 0.4$, and $D = \max_i d_i \ge 0$.

1. **Case $\max_i s_i \ge 0.5$:** Then $|V_{i-1} \cup V_{i+1}| = n s_i \ge n/2 \ge \lfloor n/2 \rfloor$. Any subset of $\lfloor n/2 \rfloor$ vertices inside $V_{i-1} \cup V_{i+1}$ spans only extra edges, so $\beta(G) \le B \le 0.00003 < 0.02$.
2. **Case $\max_i s_i < 0.5$ and some $w_j \notin [0.19, 0.21]$:** Writing $z_i = w_i - 0.2$, we have $\sum z_i = 0$ and hence $z_i = d_{i-1} + d_i + d_{i+1}$. Since $\sum d_i = 0$ and every $d_k \le D$, we get $-2D \le z_i \le 3D$ for every $i$. Thus $|z_j| > 0.01$ implies $D > 1/300$. Choose $i$ with $s_i = 0.4 + D$, and take $V_{i-1} \cup V_{i+1}$ plus $\lfloor (0.5 - s_i) n \rfloor$ vertices from the side $V_{i \pm 2}$ whose adjacent full class ($V_{i \pm 1}$) is smaller (size $\le \frac{1}{2} s_i n$). The complete-$C_5$ edges inside this $\lfloor n/2 \rfloor$-set number at most $\lfloor (0.5 - s_i) n \rfloor \cdot \frac{1}{2} s_i n \le \frac{1}{2}(0.5 - s_i)s_i n^2$. Adding all $B n^2$ extra edges yields
   $$\beta(G) \le \frac{1}{2}(0.5 - s_i)s_i + B = 0.02 - 0.15\,D - \frac{D^2}{2} + B < 0.02 - 0.0005 + 0.00003 < 0.02.$$
3. **Case $w_i \in [0.19, 0.21]$ for all $i$ and $M \le 0.0002$:** Theorem 1 applies directly (and characterizes equality).
4. **Case $w_i \in [0.19, 0.21]$ for all $i$ and $M > 0.0002$:** Apply the ten-halves uniform random scheme of Section 1 to $V_0, \dots, V_4$. The unrounded partial ratios satisfy $\rho_{i,\sigma} = t_i / w_{i + 2\sigma} \in [0.08/0.21,\; 0.12/0.19] = [8/21,\; 12/19]$. In the fractional upper bound (which dominates the expected discrete cost $\mathbb{E}[e(G[S_{i,\sigma}])]/n^2$):
   - Every missing consecutive edge saves at least $(2/10)(8/21) = 8/105$.
   - Every internal edge costs at most $0.4 + 0.2(12/19)^2 < 0.4798 < 0.48$.
   - Every distance-2 edge costs at most $0.2 + 0.2(12/19) < 0.3264 < 0.48$.

   Since the complete-$C_5$ average is $0.02 - \frac{1}{10}\sum d_i^2 \le 0.02$,
   $$\beta(G) \le 0.02 - \frac{8}{105}\,M + 0.48\,B < 0.02 - \frac{8}{105}(0.0002) + 0.48(0.00003) = 0.02 - \frac{16}{1050000} + \frac{14.4}{1000000} < 0.02.$$

All four cases are exhaustive, and cases 1, 2, 4 give strict inequality $\beta(G) < \frac{1}{50}$. $\square$

---

## 4. Auxiliary Lemma: Sharp Constant $9/5$ in the Five-Mass Inequality

**Lemma.** For any five nonnegative reals $a_0, \dots, a_4$ in cyclic order, let $P = \sum_{i=0}^{4} a_i a_{i+1}$ and $b = \sum_{i=0}^{4} a_i - \max_i (a_{i-1} + a_{i+1})$. Then
$$b^2 \le \frac{9}{5}\,P,$$
with equality at $a_0 = a_1 = a_2 = a_3 = a_4 = 1$.

*Proof.* Rotate the cycle to $(x, p, y, q, r)$ with $x + y$ maximal among non-consecutive pairs, so $b = p + q + r$, $x \ge r$, $y \ge q$, and $x + y \ge p + \max(q, r)$. Put $u = \min(q, r)$ and $v = \max(q, r)$. Then
$$P = p(x+y) + q^2 + r^2 + qr + q(y-q) + r(x-r).$$
Using $q(y-q) + r(x-r) \ge u(x+y-q-r)$ and subtracting $b^2/2$ yields
$$P - \frac{b^2}{2} \ge (p + u)(x + y - q - r) + \frac{u^2 + v^2 - p^2}{2}.$$
The excess $x + y - q - r$ is at least $\max(0, p - u)$. If $p \le u$, the right-hand side is at least $v^2/2 = \max(p, v)^2/2$ (since $u^2 - p^2 \ge 0$). If $p \ge u$, substituting $x + y - q - r \ge p - u$ gives $(p^2 - u^2) + (u^2 + v^2 - p^2)/2 = (p^2 + v^2 - u^2)/2 \ge \max(p, v)^2/2$. In both cases,
$$P - \frac{b^2}{2} \ge \frac{\max(p, q, r)^2}{2} \ge \frac{(b/3)^2}{2} = \frac{b^2}{18},$$
so $P \ge \frac{5}{9} b^2$, i.e., $b^2 \le \frac{9}{5} P$. $\square$

---

## 5. Hypothesis Separation Example

Let $F = M^2(C_5)$ be the iterated Mycielski graph of $C_5$ (triangle-free, $23$ vertices, $71$ edges, chromatic number $\chi(F) = 5$). For $n$ a multiple of $5 \cdot 2500 \cdot 23$ and $d = 1/2500$, take a balanced complete $C_5$ blow-up on $(1-d)n$ vertices disjoint from a balanced blow-up of $F$ on $dn$ vertices (optionally joined by a bridge edge). Placing the $F$-component inside the first class of $C_5$ yields class weights in $[(1-d)/5,\; (1-d)/5 + d] \subset [0.19, 0.21]$ and $M \le 2d(1-d)/5 < 0.0002$, so **Theorem 1 applies** (and deleting the edges on the $F$-component plus any bridge costs at most $71 d^2 / 529 + 1/n^2 < 3 \times 10^{-5}$, so **Theorem 2 also applies**). Yet:
- The global edge density satisfies $e(G)/n^2 \le (1-d)^2/5 + d^2/2 + 1/n^2 < 0.1999$.
- Vertices in the $F$-component have degree $< n/3$.
- The 16-vertex Clebsch graph is 4-colorable, whereas $\chi(F) = 5$; under any map $V(G) \to V(\text{Clebsch})$, sampling one independent uniform representative from each blow-up part of $F$ always yields at least one incompatible edge, so every map to Clebsch has deletion defect at least $d^2/529 \approx 3.02 \times 10^{-10} \gg 10^{-15}$.
