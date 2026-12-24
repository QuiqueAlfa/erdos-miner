# Cost of Sparse Prefixes of the Parabola Over a Field

Complete proof for Erdős Problem #39 (structural barrier).

## 1. Statement

Let $F$ be any field of odd prime characteristic $p$. Write $P(x) = (x, x^2) \in F^2$. For a finite subset $X \subset F$ with $|X| > 1$, set
$$
a = \log_p |X|, \qquad v = \dim_{\mathbb{F}_p} \operatorname{aff}(X), \qquad d = \dim_{\mathbb{F}_p} \operatorname{aff}(P(X)).
$$
Affine dimensions are computed as the $\mathbb{F}_p$-vector-space dimensions of the spans of differences. The points of $P(X)$ form an additive Sidon set: since $p$ is odd, knowing $x + y$ and $x^2 + y^2$ determines $xy = \frac{1}{2}((x+y)^2 - (x^2+y^2))$, and hence the unordered pair $\{x, y\}$ (including $x = y$). In particular, all ordered nonzero differences in $P(X)$ are distinct, so $p^d \ge |X|^2 - |X| + 1$, giving $d \ge 2a - o(a)$ uniformly as $a \to \infty$.

**Theorem 1.** *For any nested finite subsets $X_j \subseteq X_{j+1} \subset F$ with $a_j \to \infty$ and $a_{j+1}/a_j \to 1$,*
$$
\limsup_j \frac{7v_j + 2d_j}{a_j} \ge 12.
$$
*The finite-horizon version also holds: given $\varepsilon > 0$, it is impossible to have $7v_j + 2d_j \le (12 - \varepsilon)a_j$ along an entire chain spanning from $a_1$ to $a_s \ge 2a_1$ whenever $a_1$ is sufficiently large and all consecutive ratios $a_{j+1}/a_j$ are sufficiently close to $1$, with thresholds depending only on $\varepsilon$. Different chains may use different fields and characteristics, provided each chain uses a single compatible realization of its points.*

The joint affine dimension $d$ allows arbitrary $\mathbb{F}_p$-linear mixing of the coordinates of $(x, x^2)$. No subspace structure or positive density of $X_j$ inside $\operatorname{aff}(X_j)$ is assumed.

---

## 2. Proof of Theorem 1

Suppose the finite-horizon statement fails for some $\varepsilon > 0$. Take a sequence of violating chains with $a_1 \to \infty$ and $\max_j (a_{j+1}/a_j) \to 1$. Truncate each chain at the first index $s$ with $a_s \ge 2a_1$. All $o(a)$ error terms below are uniform across these chains (and uniform in odd primes $p \ge 3$). The infinite-chain statement follows immediately by applying the finite-horizon statement to sufficiently late tails.

### Step 1. Differences with high multiplicity

Fix a prefix $X$ in a violating chain and drop the index $j$. Let $U \subseteq F^2$ be the direction space of $\operatorname{aff}(P(X))$ (so $\dim_{\mathbb{F}_p} U = d$), let $V \subseteq F$ be its horizontal projection (the direction space of $\operatorname{aff}(X)$, so $\dim_{\mathbb{F}_p} V = v$), and let
$$
W = \{y \in F : (0, y) \in U\}
$$
be the vertical kernel, of dimension $w = d - v$. We have $v \ge a$ and $d \ge 2a - o(a)$. Combined with $7v + 2d \le (12 - \varepsilon)a$, this gives
$$
v \le \left(\frac{8}{7} - \frac{\varepsilon}{7}\right)a + o(a).
$$

For each $h \in F \setminus \{0\}$, write $m_h = |\{x \in X : x + h \in X\}|$. We claim there exists a subset $H \subset V \setminus \{0\}$ of size $|H| = p^b$ such that
$$
a - o(a) \le b \le v \qquad \text{and} \qquad m_h \ge p^{2a - b - o(a)} \quad \text{for all } h \in H.
$$
Indeed, $\sum_{h \in V \setminus \{0\}} m_h = |X|^2 - |X|$. Partitioning the nonzero $m_h \in [1, |X|]$ into $\lceil \log_2 |X| \rceil + 1 = O(1 + a \log p)$ dyadic intervals $[2^{t-1}, 2^t)$ and choosing a dyadic bucket maximizing $\sum m_h$ gives a set $H \subset V \setminus \{0\}$ with $m_h \in [2^{t-1}, 2^t)$ for all $h \in H$ and $|H| \cdot 2^t \ge (|X|^2 - |X|) / O(1 + a \log p)$. Taking $\log_p$ incurs a loss of at most $O(1 + \log_p(1 + a \log p)) = o(a)$, uniformly over all odd primes $p \ge 3$ as $a \to \infty$. Since $m_h \le |X| = p^a$, we immediately get $b \ge a - o(a)$, while $H \subset V$ gives $b \le v$.

Now fix $h \in H$. For every $x \in X$ with $x + h \in X$, we have
$$
P(x + h) - P(x) = (h, 2hx + h^2) \in U.
$$
Subtracting this relation for two such elements $x, x' \in X$ yields $(0, 2h(x - x')) \in U$, and because $2$ is invertible in $F$, $h(x - x') \in W$. Hence all $m_h$ choices of $x$ lie in a single coset of $V \cap h^{-1}W$. Therefore $m_h \le p^{\dim_{\mathbb{F}_p}(V \cap h^{-1}W)}$, which implies
$$
\dim_{\mathbb{F}_p}\!\left(\frac{hV + W}{W}\right) = v - \dim_{\mathbb{F}_p}(V \cap h^{-1}W) \le r, \qquad r := v + b - 2a + o(a),
$$
choosing the positive $o(a)$ error term uniformly so that this bound holds simultaneously for all $h \in H$.

### Step 2. Extracting a finite subfield

For $z \in F$, define the dimension-growth function
$$
\rho(z) = \dim_{\mathbb{F}_p}(V + zV) - v.
$$
Clearly $\rho(z + 1) = \rho(z)$ (since $V + (z+1)V = V + zV$), and $\rho$ is subadditive under multiplication:
$$
\rho(zt) \le \rho(z) + \rho(t),
$$
because for $z \ne 0$, inserting $zV$ gives $\dim(V + ztV) - v \le \dim(V + zV + ztV) - v = (\dim(V + zV) - v) + (\dim(V + zV + ztV) - \dim(V + zV)) \le \rho(z) + (\dim(zV + ztV) - \dim(zV)) = \rho(z) + \rho(t)$, while $z = 0$ is trivial.

Define the ratio set and parameters
$$
R = \left\{\frac{h_1 - h_2}{h_3 - h_4} : h_1, h_2, h_3, h_4 \in H,\ h_3 \ne h_4\right\}, \qquad M = w - v + 2r, \qquad L = w - v + 4r.
$$
For any $h, k \in H$, the sum $hV + kV$ is contained in $W$ plus two subspaces of dimension at most $r$ each (namely complements of $W$ in $hV + W$ and $kV + W$), so
$$
\dim(V + (h/k)V) = \dim(kV + hV) \le w + 2r \implies \rho(h/k) \le M.
$$
Similarly, for any $z = (h_1 - h_2)/(h_3 - h_4) \in R$, multiplying by $h_3 - h_4 \ne 0$ shows $(h_3 - h_4)V + (h_1 - h_2)V \subseteq h_1 V + h_2 V + h_3 V + h_4 V$, which is contained in $W$ plus at most four subspaces of dimension at most $r$, giving
$$
\rho(z) \le L \qquad \text{for all } z \in R.
$$

Observe that if any $y \in F$ satisfies $v + \rho(y) < 2b$, then the map $(h, k) \mapsto h + yk$ from $H \times H$ (size $p^{2b}$) into $V + yV$ (size $p^{v + \rho(y)}$) cannot be injective; any distinct colliding pair $(h_1, k_1) \ne (h_2, k_2)$ must have $k_1 \ne k_2$, so $y = (h_1 - h_2)/(k_2 - k_1) \in R$.

Using $w = d - v$, $r = v + b - 2a + o(a)$, $b \le v$, and $7v + 2d \le (12 - \varepsilon)a$, we compute:
$$
v + L + M - 2b = 2w + 5v + 4b - 12a + o(a) = 2d + 3v + 4b - 12a + o(a) \le 2d + 7v - 12a + o(a) \le -\varepsilon a + o(a) < 0
$$
for $a$ sufficiently large. Therefore, for every $z \in R$ and every $h, k \in H$:
- $\rho(z + 1) = \rho(z) \le L \le L + M$ (note $M \ge \rho(1) = 0$), so $v + \rho(z + 1) < 2b$, giving $z + 1 \in R$;
- $\rho((h/k)z) \le \rho(h/k) + \rho(z) \le M + L$, so $v + \rho((h/k)z) < 2b$, giving $(h/k)z \in R$.

Thus $R + 1 \subseteq R$ and $(h/k)R \subseteq R$ for all $h, k \in H$; by finiteness of $R$, both inclusions are equalities. Let $G \le F^\times$ be the multiplicative subgroup generated by $H/H$. Since $1 \in R$, we have $G \subseteq R$. Conjugating the translation $R + 1 = R$ by any $g \in G$ gives $R + g = g(R + 1) = gR = R$. Because $0 \in R$, the additive span of $G$ lies inside $R$. That additive span is a finite nonzero subring of the field $F$ with unity and no zero divisors, hence a finite subfield $K \subseteq F$. Conversely, fixing any $\alpha \in H$, every $h \in H$ satisfies $h/\alpha \in G \subseteq K$, so $H \subseteq \alpha K$ and hence $R = (H - H)/(H - H) \subseteq K$. We conclude **$R = K$**.

Let $k = \log_p |K| = [K : \mathbb{F}_p]$. Since $H \subseteq \alpha K$, we have $k \ge b$. For the upper bound, note that for every $z \in K^\times$, $\dim(V \cap zV) = v - \rho(z) \ge v - L$, so there are at least $p^{v - L} - 1$ pairs $(u, t) \in (V \setminus \{0\})^2$ with $u = zt$. Each pair uniquely determines $z = u/t$, so $(p^k - 1)(p^{v - L} - 1) \le (p^v - 1)^2$. Since $v + L + M \le 2b - \varepsilon a + o(a)$, $b \le v$, and $M \ge 0$, we have $v - L \ge \varepsilon a - o(a) \to \infty$, and hence
$$
b \le k \le v + L + o(a) = d + 3v + 4b - 8a + o(a) \le d + 7v - 8a + o(a).
$$
Finally, since $d \ge 2a - o(a)$ and $7v + 2d \le (12 - \varepsilon)a$, we obtain
$$
d + 7v - 8a = (7v + 2d) - d - 8a \le (12 - \varepsilon)a - 2a - 8a + o(a) = (2 - \varepsilon)a + o(a),
$$
so
$$
b \le k \le (2 - \varepsilon)a + o(a).
$$

### Step 3. Rigidity across consecutive scales

Consider any two consecutive indices $i, j = i + 1$ in the chain, and set $a = a_i$, so $a_j = a + o(a)$. Let $D_t = \operatorname{span}_{\mathbb{F}_p} H_t$ for $t \in \{i, j\}$. By nesting $X_i \subseteq X_j$, both $D_i$ and $D_j$ are $\mathbb{F}_p$-subspaces of $V_j$, with $\dim D_t \ge b_t$. Therefore their intersection has dimension
$$
I := \dim_{\mathbb{F}_p}(D_i \cap D_j) \ge b_i + b_j - v_j \ge b_t + a - \frac{8}{7}a - o(a) = b_t - \frac{1}{7}a - o(a)
$$
for each $t \in \{i, j\}$, using $b_{t'} \ge a - o(a)$ and $v_j \le (8/7)a + o(a)$. In particular $I \ge (6/7)a - o(a) > 0$.

Furthermore, for each $t \in \{i, j\}$, using $k_t \le d_t + 3v_t + 4b_t - 8a + o(a)$:
$$
2I - k_t \ge 2\left(b_t - \frac{1}{7}a\right) - (d_t + 3v_t + 4b_t - 8a) - o(a) = \frac{54}{7}a - d_t - 3v_t - 2b_t - o(a).
$$
Since $b_t \le v_t$, we have $d_t + 3v_t + 2b_t \le d_t + 5v_t = \frac{1}{2}(7v_t + 2d_t) + \frac{3}{2}v_t \le (6 - \varepsilon/2)a + \frac{3}{2} \cdot \frac{8}{7}a + o(a) = \left(\frac{54}{7} - \frac{\varepsilon}{2}\right)a + o(a)$, and hence
$$
2I - k_t \ge \frac{\varepsilon}{2} a - o(a) > 0 \qquad (t \in \{i, j\}).
$$

Pick a nonzero element $\beta \in D_i \cap D_j$. Since $D_t \subseteq \alpha_t K_t$, we have $\beta^{-1}(D_i \cap D_j) \subseteq K_i \cap K_j$, whence
$$
[K_i \cap K_j : \mathbb{F}_p] \ge I > \frac{1}{2} k_t = \frac{1}{2}[K_t : \mathbb{F}_p] \qquad (t \in \{i, j\}).
$$
By the tower law for finite field extensions, any proper subfield of $K_t$ has degree over $\mathbb{F}_p$ at most $\frac{1}{2}[K_t : \mathbb{F}_p]$. Hence $K_i \cap K_j = K_i$ and $K_i \cap K_j = K_j$, so **$K_i = K_j$**.

By induction, every prefix in the chain shares the same subfield $K = K_1 = K_s$. This is impossible because
$$
k_1 \le (2 - \varepsilon)a_1 + o(a_1) \qquad \text{while} \qquad k_s \ge b_s \ge a_s - o(a_s) \ge 2a_1 - o(a_1).
$$
This contradiction completes the proof of Theorem 1. $\square$

---

## 3. Two Encoding Cost Measures and the $9/19$ Barrier

**Theorem 2.** *For each of the two cost measures $C(X)$ defined below, every nested chain $X_j \subseteq X_{j+1} \subset F$ with $a_j \to \infty$ and $a_{j+1}/a_j \to 1$ satisfies $\limsup_j C(X_j)/a_j \ge 19/9$. Likewise, for every $\delta > 0$, the finite-horizon version holds with $C(X_j) \ge (19/9 - \delta)a_j$ for some index $j$ in every sufficiently large chain reaching $a_s \ge 2a_1$ with consecutive scale ratios sufficiently close to $1$.*

### Model A. Separate coordinates

Let $u = \dim_{\mathbb{F}_p} \operatorname{aff}(\{x^2 : x \in X\})$ and $C(X) = v + u$. Because $x \mapsto x^2$ is at most $2$-to-$1$ on $F$, we have $p^u \ge |\{x^2 : x \in X\}| \ge |X|/2$, so $u \ge a - \log_p 2$. Moreover $d \le v + u = C(X)$. Hence
$$
7v + 2d = 7(C - u) + 2d \le 7(C - a + \log_p 2) + 2C = 9C - 7a + 7\log_p 2.
$$
Thus $C \le (19/9 - \delta)a$ implies $7v + 2d \le (12 - 9\delta)a + 7\log_p 2$. Applying Theorem 1 gives the result (since $\log_p 2 \le 1 = o(a)$ uniformly in $p \ge 3$).

### Model B. Mixed coordinates and the Frobenius fiber lemma

Set $t = \log_p(2p - 1)$ and $C(X) = t\,d$. We first establish the fiber bound.

**Lemma (Frobenius-Coordinate Fiber Bound).** *For every finite subset $X \subset F$ in odd prime characteristic $p$,*
$$
|X| \le 2^v \, p^{d-v}.
$$

*Proof.* Write $w = d - v$. If $v = 0$, then $|X| \le 1$ and the bound holds trivially. Otherwise, in the affine hull $\operatorname{aff}(P(X)) = (x_0, y_0) + U$, choose an $\mathbb{F}_p$-linear complement to the vertical kernel $\{0\} \times W$ inside $U$, projecting isomorphically onto $V$. This splits $\operatorname{aff}(P(X))$ into $p^w$ parallel fibers indexed by the $w$ vertical coordinates.

Fix one such fiber. On this fiber, for every $(x, x^2) \in P(X)$, the second coordinate $x^2$ is an $\mathbb{F}_p$-affine function of $x \in x_0 + V$. Choose an $\mathbb{F}_p$-basis $e_1, \ldots, e_v$ of $V$, and write $x = x_0 + \sum_{j=1}^v e_j z_j$ with $z_j \in \mathbb{F}_p$. Define the $v$ Frobenius coordinates
$$
Y_i = x^{p^i} = x_0^{p^i} + \sum_{j=1}^v e_j^{p^i} z_j \qquad (0 \le i < v).
$$
We claim the $v \times v$ Moore matrix $M_{ij} = e_j^{p^i}$ is invertible over $F$: any nontrivial $F$-linear relation $\sum_{i=0}^{v-1} c_i e_j^{p^i} = 0$ ($1 \le j \le v$) produces a nonzero additive polynomial $f(T) = \sum_{i=0}^{v-1} c_i T^{p^i} \in F[T]$ of degree at most $p^{v-1}$ vanishing on all $p^v$ elements of $V$, which is impossible.

Thus $z_1, \ldots, z_v$ are $F$-affine linear combinations of $Y_0, \ldots, Y_{v-1}$. Since $x^2$ is $\mathbb{F}_p$-affine in $z$ on our fiber, raising to the $p^i$-th power shows that each $Y_i^2 = (x^2)^{p^i}$ is an $F$-affine function of $z$, and therefore an $F$-affine linear function of $Y_0, \ldots, Y_{v-1}$ on the points of the fiber. Repeatedly substituting each $Y_i^2$ by its affine expression strictly reduces total degree, so every polynomial function in $F[Y_0, \ldots, Y_{v-1}]$ restricts on the fiber to a linear combination of the $2^v$ squarefree monomials $\prod_{i \in S} Y_i$ ($S \subseteq \{0, \ldots, v-1\}$). On the other hand, because the points of the fiber have distinct $Y$-tuples in $F^v$, Lagrange-type interpolation (multiplying separating affine forms for each other point) yields all $F$-valued functions on the fiber. Hence the fiber contains at most $2^v$ points. Summing over at most $p^w$ fibers yields $|X| \le 2^v p^w = 2^v p^{d-v}$. $\square$

Now set $\ell = \log_p 2$. Taking $\log_p$ of the lemma gives $a \le v\ell + d - v$, i.e.,
$$
v \le \frac{d - a}{1 - \ell}.
$$
We consider two ranges for the odd prime $p$:
- **Case $p < 256$ (all 53 odd primes $3 \le p \le 251$):** Direct exact arithmetic shows $(2p - 1)^{18} > p^{19}$, i.e., $t > 19/18$ (in fact $t \ge \log_{251}(501) > 1.124 > 19/18 \approx 1.0556$, and even $1 + \log_{256}(5/3) > 19/18$). Since $d \ge 2a - o(a)$, we immediately have $t\,d \ge 2t\,a - o(a) > (19/9)a$ with uniform margin.
- **Case $p \ge 256$:** Here $0 < \ell \le \log_{256} 2 = 1/8$, and $(2p - 1)^4 > 8p^4$ for all $p \ge 256$ (expanding in $q = p - 256 \ge 0$ gives $(2p-1)^4 - 8p^4 = 8q^4 + 8160q^3 + 3121176q^2 + 530591736q + 33824438273 > 0$), so $2 - 1/p > 2^{3/4}$ and $t = \log_p(2p-1) = 1 + \log_p(2 - 1/p) \ge 1 + \frac{3}{4}\ell$. Substituting $v \le (d - a)/(1 - \ell)$ yields
$$
7v + 2d \le \frac{(9 - 2\ell)d - 7a}{1 - \ell}.
$$
Meanwhile, using $t \ge 1 + \frac{3}{4}\ell$ and $\ell \in (0, 1/8]$,
$$
t \cdot \frac{19 - 12\ell}{9 - 2\ell} - \frac{19}{9} \ge \frac{(1 + \frac{3}{4}\ell)(19 - 12\ell) - \frac{19}{9}(9 - 2\ell)}{9 - 2\ell} = \frac{\frac{233}{36}\ell - 9\ell^2}{9 - 2\ell} > 0,
$$
since $\frac{233}{36} - 9\ell \ge \frac{233}{36} - \frac{9}{8} = \frac{385}{72} > 0$. Therefore $t\,d \le (19/9 - \delta)a$ implies $d \le \frac{19 - 12\ell}{9 - 2\ell}a - c\delta a$ for an absolute constant $c > 0$, whence $7v + 2d \le (12 - \varepsilon)a$ with $\varepsilon > 0$ depending only on $\delta$. Theorem 1 completes the proof. $\square$

---

## 4. Consequences for Integer Sidon Encodings

**Corollary.** *Let $A = \{n_1 < n_2 < \cdots\} \subset \mathbb{N}$ be an infinite sequence equipped with distinct labels $x_i \in F$ and prefixes $X_m = \{x_1, \ldots, x_m\}$. If for all sufficiently large $m$,*
$$
\log_p n_m \ge C(X_m) - o(\log_p m)
$$
*under either Model A or Model B, then*
$$
\liminf_{N \to \infty} \frac{\log |A \cap [1, N]|}{\log N} \le \frac{9}{19}.
$$

*Proof.* Set $a_m = \log_p m$; then $a_m \to \infty$ and $a_{m+1}/a_m \to 1$. By Theorem 2, there is an infinite subsequence of indices $m$ with $C(X_m) \ge (19/9 - o(1))\log_p m$, hence $\log_p n_m \ge (19/9 - o(1))\log_p m$. Taking $N = n_m$ gives $|A \cap [1, N]| = m$ and $(\log m)/(\log n_m) \le 9/19 + o(1)$. $\square$

### Concrete realizations and variable-horizon extension

- **Concrete Model B (carry-free base encoding with arbitrary linear mixing):** Fix an origin and an ordered $\mathbb{F}_p$-basis of $\operatorname{aff}(P(A))$ (arbitrarily mixing the $x$ and $x^2$ coordinates). Read each point's coordinate vector in $\{0, \ldots, p-1\}^d$ as digits in base $B \ge 2p - 1$, and add $1$. Sums of two encoded integers have no carries in base $B$, so reducing each digit modulo $p$ recovers sums in $F^2$; hence $A$ is an integer Sidon set. The first $m$ integers require at least $d(X_m)$ digit positions, so $n_m \ge (2p - 1)^{d(X_m) - 1}$, satisfying $\log_p n_m \ge t\,d(X_m) - t$. The same conclusion applies to any affine digit decoding respecting this coordinate budget.
- **Concrete Model A (separate coordinates):** Requires only separate coordinate budgets paying at least a factor $p$ per coordinate (up to subexponential loss), assuming the Sidon property is guaranteed independently.
- **Variable fields/bases across horizons:** By the finite-horizon version of Theorem 2, the bound $\liminf (\log |A \cap [1, N]|)/\log N \le 9/19$ remains valid even if the field $F$, prime $p$, basis, and labels are chosen afresh at an unbounded sequence of horizons $M$, provided that within each horizon $M$ the prefix budget holds uniformly for $\lfloor\sqrt{M}\rfloor \le m \le M$ with $\log_p M \to \infty$. (In that window, the ratio of endpoint scales is at least $2$ and consecutive ratios tend to $1$.)

### Scope Remarks

- At a **single scale**, a full finite subfield $X = \mathbb{F}_{p^a}$ achieves $v = a$ and $d = 2a$ (since $P(x)$ and $P(-x)$ separate the coordinates and squares span $\mathbb{F}_{p^a}$ additively), giving $7v + 2d = 11a < 12a$. Multi-scale nesting is therefore genuinely necessary for the $12a$ bound.
- This barrier does **not** cover rank-dropping projections that are only injective on a sparse set, non-carry-free encodings cheaper than the affine budgets above, general bilinear maps outside the parabola, or unrelated multi-block constructions without a shared realization.
