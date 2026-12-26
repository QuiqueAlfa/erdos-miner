# Distinct Distances on Non-Spherical Quadrics of Revolution in $\mathbb{R}^3$: An $\Omega_\varepsilon(n^{6/7 - \varepsilon})$ Lower Bound

- **Problem:** Erdős Problem #660 (Convex Polyhedra & Ruled/Non-Ruled Quadrics in $\mathbb{R}^3$)
- **Author:** `QuiqueAlfa`

---

## 1. Main Theorem

Let $P \subset \mathbb{R}^3$ be a finite point set, and let
$$d(P) := \big|\{\|p - q\| : p, q \in P,\; p \neq q\}\big|$$
denote the number of distinct Euclidean distances determined by $P$.

**Theorem 1.** Let $U \subset \mathbb{R}^3$ be one of the following five irreducible non-spherical quadric surfaces of revolution (up to Euclidean rigid motion and uniform scaling):
1. the **circular cylinder** $x^2 + y^2 = 1$ ($\lambda = 0, \mu = 0, \nu = -1$);
2. the **circular paraboloid** $x^2 + y^2 = z$ ($\lambda = 0, \mu = -1, \nu = 0$);
3. a **non-spherical ellipsoid of revolution (spheroid)** $x^2 + y^2 + \lambda z^2 = 1$ with $\lambda > 0, \lambda \neq 1$ ($\mu = 0, \nu = -1$);
4. a **circular cone** $x^2 + y^2 = c^2 z^2$ with $c > 0$ ($\lambda = -c^2, \mu = 0, \nu = 0$);
5. a **circular hyperboloid of one sheet** $x^2 + y^2 - c^2 z^2 = 1$ with $c > 0$ ($\lambda = -c^2, \mu = 0, \nu = -1$).

*(The spherical case $\lambda = 1$ already satisfies the stronger bound $d(P) = \Omega(n / \log n)$ via $SO(3)$ and Guth–Katz; see Tao / Mathialagan–Sheffer 2023, Theorem 1.1.)*

Let $P \subset U$ be a set of $n \ge 2$ distinct points.
- **(A) Unconditional bound for types (1)–(3):** If $U$ is a circular cylinder, circular paraboloid, or non-spherical spheroid, then for every $\varepsilon > 0$,
  $$d(P) = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon}\right),$$
  where the implicit constant depends only on $\varepsilon$ (and not on $\lambda$).
- **(B) Convex-position / no-three-collinear bound for types (4)–(5):** If $U$ is a circular cone or circular hyperboloid of one sheet and no three points of $P$ are collinear (in particular, if $P$ is the vertex set of a convex polyhedron inscribed in $U$), then for every $\varepsilon > 0$,
  $$d(P) = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon}\right),$$
  where the implicit constant depends only on $\varepsilon$ (and not on $c$).

**Remark (Context and Comparison).**
- For ruled quadrics (types (1), (4), (5)), the previous best published bound was $\Omega(n^{7/9 - \varepsilon})$ ($7/9 \approx 0.7778$) due to Sharir–Solomon (SODA 2017); Mathialagan–Sheffer (DCG 2023) excluded ruled surfaces from their $\Omega_k(n^{32/39 - \varepsilon})$ theorem ($32/39 \approx 0.8205$) and explicitly posed the extension to ruled surfaces as an open future direction.
- For non-ruled quadrics of revolution (types (2), (3)), the previous best published bound was $\Omega(n^{32/39 - \varepsilon})$ ($32/39 \approx 0.8205$) due to Mathialagan–Sheffer (DCG 2023).
- Theorem 1 establishes $\Omega_\varepsilon(n^{6/7 - \varepsilon})$ ($6/7 \approx 0.8571$) uniformly across all five surfaces, using only two peer-reviewed classical theorems: Sharir–Zahl (JCTA 2017, Theorem 1.3) and a self-contained multigraph Crossing Lemma (Székely 1997).

---

## 2. Preliminaries and External Theorems Cited

We use only **one** external deep theorem (peer-reviewed and published):

**Theorem A (Sharir–Zahl, *J. Combin. Theory Ser. A* 150 (2017), Theorem 1.3).**
Let $\mathcal{C}$ be a set of $M$ algebraic plane curves of degree at most $D$ belonging to an $s$-dimensional algebraic family $\mathcal{F} \subset \mathbb{PR}^{\binom{D+2}{2}-1}$ of degree (complexity) $K$, such that no two curves in $\mathcal{C}$ share a common irreducible component. Let $P_0 \subset \mathbb{R}^2$ be a set of $m$ points. Then for every $\eta > 0$,
$$I(P_0, \mathcal{C}) \le C_{s, D, K, \eta}\!\left( m^{\frac{2s}{5s-4}} M^{\frac{5s-6}{5s-4} + \eta} + m^{2/3} M^{2/3} + m + M \right).$$
For $D = 2$, $s = 3$, $K = 1$, this yields
$$I(P_0, \mathcal{C}) \le C_\eta\!\left( m^{6/11} M^{9/11 + \eta} + m^{2/3} M^{2/3} + m + M \right).$$

All other ingredients (the multigraph Crossing Lemma, the planar conic-branch bound, the reflection factorization, the stereographic incidence map, and the $z$-monotone arc decomposition) are proved completely below.

---

## 3. Elementary Self-Contained Lemmas

### Lemma 1 (Multigraph Crossing Lemma; Székely 1997)
Let $G = (V, E)$ be a loopless multigraph drawn in $\mathbb{R}^2$ with $|V| = N$, $|E| = e$, and maximum edge multiplicity at most $r \ge 1$. Let $\operatorname{cr}(G)$ be the number of crossings between edges of $G$ in this drawing (counting each intersection point between interiors of two edges). If $e \ge 4 r N$, then
$$\operatorname{cr}(G) \ge \frac{e^3}{64 \, r \, N^2}.$$

*Proof.* Let $\operatorname{cr}_{\min}(G) \le \operatorname{cr}(G)$ be the minimum number of edge crossings over all topological drawings of $G$ in $\mathbb{R}^2$. Fix a drawing achieving $\operatorname{cr}_{\min}(G)$. In such a crossing-minimal drawing, no two edges sharing an endpoint cross in their interiors: if $e_1 = uv$ and $e_2 = uw$ (possibly $v = w$) cross at an interior point $x$, swapping their sub-arcs between $u$ and $x$ and perturbing slightly near $x$ eliminates the crossing at $x$ without increasing crossings elsewhere, contradicting minimality. Hence every crossing in this drawing occurs between two edges having four distinct endpoints.

Form a random simple subgraph $H = (V_H, E_H)$ from this crossing-minimal drawing as follows:
1. Keep each vertex $v \in V$ independently with probability $p \in (0, 1]$.
2. Independently for each unordered pair $\{u, v\} \subset V$ having multiplicity $m_{uv} \in [1, r]$ in $G$, select one representative edge uniformly at random with total probability $m_{uv} / r$ (i.e., each of the $m_{uv}$ parallel copies is chosen with probability $1/r$, mutually exclusively), and include it in $E_H$ if both $u, v \in V_H$.

The induced drawing of $H$ is a drawing of a simple graph in $\mathbb{R}^2$. Deleting one edge for each crossing in $H$ yields a crossing-free planar simple graph, which has at most $3 |V_H|$ edges; thus $\operatorname{cr}(H) \ge |E_H| - 3 |V_H|$ deterministically. Taking expectations:
- $\mathbb{E}[|V_H|] = p N$;
- $\mathbb{E}[|E_H|] = p^2 \sum_{\{u,v\}} \frac{m_{uv}}{r} = \frac{p^2 e}{r}$;
- Each crossing in the crossing-minimal drawing of $G$ is between two edges with four distinct endpoints, hence distinct unordered endpoint pairs $\{u_1, v_1\} \neq \{u_2, v_2\}$; the probability that all four endpoints survive and both edges are selected is $p^4 \cdot \frac{1}{r} \cdot \frac{1}{r} = \frac{p^4}{r^2}$. Thus $\mathbb{E}[\operatorname{cr}(H)] = \frac{p^4}{r^2} \operatorname{cr}_{\min}(G)$.

Therefore,
$$\frac{p^4}{r^2} \operatorname{cr}_{\min}(G) \ge \frac{p^2 e}{r} - 3 p N \implies \operatorname{cr}_{\min}(G) \ge r^2 \!\left(\frac{e}{r p^2} - \frac{3 N}{p^3}\right).$$
Since $e \ge 4 r N$, we may set $p = \frac{4 r N}{e} \in (0, 1]$, giving
$$\operatorname{cr}(G) \ge \operatorname{cr}_{\min}(G) \ge r^2 \!\left(\frac{e^3}{16 r^3 N^2} - \frac{3 e^3}{64 r^3 N^2}\right) = \frac{e^3}{64 \, r \, N^2}. \qquad \square$$

---

### Lemma 2 (Distinct Distances on a Planar Non-Degenerate Conic)
Let $\Gamma \subset \mathbb{R}^2$ be a non-degenerate conic (circle, ellipse, parabola, or hyperbola), and let $S \subset \Gamma$ be a finite set of $m$ points. Then
$$m \le 3 \, d(S) + 1.$$

*Proof.* If $m \le 1$, then $m \le 3 d(S) + 1$ holds trivially. Assume $m \ge 2$, so $t_0 := d(S) \ge 1$. Count the set $T$ of triples $(p; \{q, q'\})$ with $p \in S$, $q, q' \in S \setminus \{p\}$ distinct, and $\|p - q\| = \|p - q'\|$.
- **Lower bound:** For each $p \in S$, the $m - 1$ points of $S \setminus \{p\}$ lie on at most $t_0$ concentric circles centered at $p$, with counts $c_1, \dots, c_{t_0}$ summing to $m - 1$. By convexity of $x \mapsto x(x - 1)/2$,
  $$|T| = \sum_{p \in S} \sum_{i=1}^{t_0} \binom{c_i}{2} \ge m \cdot t_0 \cdot \frac{\frac{m - 1}{t_0}\left(\frac{m - 1}{t_0} - 1\right)}{2} = \frac{m(m - 1)(m - 1 - t_0)}{2 t_0}.$$
- **Upper bound:** For each unordered pair $\{q, q'\} \subset S$, any $p \in S$ equidistant from $q$ and $q'$ lies on the perpendicular bisector line $B(q, q')$. Since $\Gamma$ is a non-degenerate conic (degree $2$, containing no line), every straight line intersects $\Gamma$ in at most $2$ points. Hence $|T| \le 2\binom{m}{2} = m(m - 1)$.

Comparing the two bounds and dividing by $m(m - 1) > 0$ gives
$$\frac{m - 1 - t_0}{2 t_0} \le 1 \implies m \le 3 t_0 + 1 = 3 \, d(S) + 1. \qquad \square$$

---

### Lemma 3 (Master Reflection Factorization and Injectivity of $H \mapsto H^*$)
Let $U = \{p = (x, y, z) \in \mathbb{R}^3 : Q(p) = 0\}$ be a non-spherical quadric of revolution, where
$$Q(x, y, z) = x^2 + y^2 + \lambda z^2 + \mu z + \nu, \qquad \lambda \neq 1.$$
Let $H = \{p \in \mathbb{R}^3 : n \cdot p = d\}$ be any plane in $\mathbb{R}^3$ with unit normal $n = (a, b, e)$ ($a^2 + b^2 + e^2 = 1$), and let $\rho_H(p) = p - 2(n \cdot p - d)n$ denote reflection across $H$. Set $\rho = \sqrt{a^2 + b^2} \in [0, 1]$ (so $\rho^2 + e^2 = 1$). Then:

1. **(Horizontal planes, $\rho = 0, e = \pm 1$):** Replacing $(n, d)$ by $(-n, -d)$ if needed so $e = 1$, we have
   $$Q(\rho_H(p)) - Q(p) = -2(z - d)\big(2\lambda d + \mu\big).$$
   Hence either $2\lambda d + \mu = 0$ (in which case $\rho_H(U) = U$, a horizontal symmetry plane of $U$), or $(U \cap \rho_H(U)) \setminus H = \emptyset$.
2. **(Vertical planes, $e = 0, \rho = 1$):** We have
   $$Q(\rho_H(p)) - Q(p) = -4 d \, (a x + b y - d).$$
   Hence either $d = 0$ (so $H$ contains the $z$-axis and $\rho_H(U) = U$, a vertical symmetry plane of $U$), or $(U \cap \rho_H(U)) \setminus H = \emptyset$.
3. **(Tilted planes, $\rho > 0$ and $e \neq 0$):** Writing $a = \rho \cos\theta_0$, $b = \rho \sin\theta_0$, and $X = x \cos\theta_0 + y \sin\theta_0$, $Y = -x \sin\theta_0 + y \cos\theta_0$, we have the exact identity
   $$Q(\rho_H(p)) - Q(p) = -4(\rho X + e z - d)\left[(1 - \lambda)\rho e\,(e X - \rho z) + \frac{\mu e}{2} + (\rho^2 + \lambda e^2) d\right]. \tag{$\star$}$$
   Thus $(U \cap \rho_H(U)) \setminus H \subset U \cap H^*$, where $H^*$ is the tilted plane
   $$H^* : \quad e X - \rho z = -\frac{\frac{\mu e}{2} + (\rho^2 + \lambda e^2) d}{(1 - \lambda)\rho e}.$$
4. **(Injectivity of $H \mapsto H^*$):**
   - Call a tilted plane $H$ **critical** if $\rho^2 + \lambda e^2 = 0$ (this can occur only when $\lambda = -c^2 < 0$, i.e., types (4) and (5), where $\rho = c |e|$).
   - On the set of all **non-critical** tilted planes ($\rho > 0$, $e \neq 0$, $\rho^2 + \lambda e^2 \neq 0$), the map $H \mapsto H^*$ is **injective**.
   - On a **critical** tilted plane $H$ for type (4) ($\lambda = -c^2, \mu = \nu = 0$) or type (5) ($\lambda = -c^2, \mu = 0, \nu = -1$), $H^*$ has equation $e X - \rho z = 0$ (i.e. $X = \pm c z$), whose intersection $U \cap H^*$ is a single ruling line (type (4)) or two parallel ruling lines (type (5)) parallel to the normal of $H$. Consequently, for any pair $\{u, v\} \subset U$ with perpendicular bisector $B(u, v) = H$, both $u$ and $v$ lie on the **same** ruling line of $U$.

*Proof.* Rotate the $(x, y)$-coordinates by $\theta_0$ so that $n = (\rho, 0, e)$ with $\rho \ge 0$, $\rho^2 + e^2 = 1$, $X = x\cos\theta_0 + y\sin\theta_0$, $Y = -x\sin\theta_0 + y\cos\theta_0$, preserving $x^2 + y^2 = X^2 + Y^2$ and $z$. Let $L = \rho X + e z - d$. Then $\rho_H(X, Y, z) = (X - 2\rho L,\; Y,\; z - 2 e L)$. Expanding:
$$\begin{aligned}
Q(\rho_H(p)) - Q(p) &= (X - 2\rho L)^2 - X^2 + \lambda\big((z - 2 e L)^2 - z^2\big) + \mu(-2 e L) \\
&= -4\rho L(X - \rho L) - 4\lambda e L(z - e L) - 2\mu e L \\
&= -2 L \Big[ 2\rho X + 2\lambda e z + \mu e - 2(\rho^2 + \lambda e^2)(\rho X + e z - d) \Big].
\end{aligned}$$
Using $1 - \rho^2 = e^2$ and $1 - e^2 = \rho^2$:
- Coefficient of $X$ inside brackets: $2\rho(1 - \rho^2 - \lambda e^2) = 2(1 - \lambda)\rho e^2$.
- Coefficient of $z$ inside brackets: $2 e(\lambda - \rho^2 - \lambda e^2) = 2 e\big(\lambda(1 - e^2) - \rho^2\big) = -2(1 - \lambda)\rho^2 e$.
- Constant term inside brackets: $\mu e + 2(\rho^2 + \lambda e^2) d$.

Factoring out $2$ from the bracket yields $(\star)$ identically for all $(\rho, e, d)$!
- Setting $\rho = 0, e = 1$ gives $-2(z - d)(\mu + 2\lambda d)$, proving (1).
- Setting $e = 0, \rho = 1$ gives $-4(X - d) \cdot d = -4 d (a x + b y - d)$, proving (2).
- When $\rho > 0, e \neq 0$, since $\lambda \neq 1$ we have $(1 - \lambda)\rho e \neq 0$, so $(\star)$ directly gives (3).
- For (4), represent any tilted plane $H$ by a unit normal $n = (\rho\cos\theta_0, \rho\sin\theta_0, e)$ with $\rho = \sqrt{a^2 + b^2} > 0$, $e \neq 0$, and offset $d \in \mathbb{R}$ (unique up to $(n, d) \mapsto (-n, -d)$, which keeps $\rho$ unchanged, shifts $\theta_0 \mapsto \theta_0 + \pi$, and negates $e$ and $d$). Define the unit normal $n^* := (e\cos\theta_0, e\sin\theta_0, -\rho)$ and offset
  $$d^* := -\frac{\frac{\mu e}{2} + (\rho^2 + \lambda e^2) d}{(1 - \lambda)\rho e},$$
  so $H^* = \{p : n^* \cdot p = d^*\}$. Notice that $(n^*, d^*)$ is invariant under $(n, d) \mapsto (-n, -d)$ and its third normal component $-\rho$ is strictly negative. Suppose two non-critical tilted planes $H_1, H_2$ satisfy $H_1^* = H_2^*$. Then $(n_2^*, d_2^*) = \sigma (n_1^*, d_1^*)$ for some $\sigma \in \{+1, -1\}$. Comparing third components gives $-\rho_2 = -\sigma \rho_1$; since $\rho_1, \rho_2 > 0$, this forces $\sigma = +1$ and $\rho_2 = \rho_1$. Hence $e_2(\cos\theta_2, \sin\theta_2) = e_1(\cos\theta_1, \sin\theta_1)$, so $|e_2| = |e_1|$. Replacing $(n_2, d_2)$ by $(-n_2, -d_2)$ if necessary so that $e_2 = e_1$, we obtain $(\cos\theta_2, \sin\theta_2) = (\cos\theta_1, \sin\theta_1)$, hence $n_2 = n_1$. Finally, $d_2^* = d_1^*$ together with $\rho_1^2 + \lambda e_1^2 \neq 0$ forces $d_2 = d_1$, so $H_2 = H_1$. Thus $H \mapsto H^*$ is injective.
- Finally, for a critical tilted plane ($\mu = 0, \lambda = -c^2, \rho = c|e|$), $d^* = 0$, so $H^* : e X - \rho z = 0 \iff X = (\rho/e) z = \pm c z$. Substituting into $X^2 + Y^2 - c^2 z^2 + \nu = 0$ gives $Y^2 = -\nu$:
  - for type (4) ($\nu = 0$): $Y = 0, X = \pm c z$, a single ruling line $\ell$ with direction vector $(\pm c, 0, 1) \parallel (\rho, 0, e) = n$;
  - for type (5) ($\nu = -1$): $Y = \pm 1, X = \pm c z$, two parallel ruling lines $\ell_+, \ell_-$ each with direction vector $(\pm c, 0, 1) \parallel n$.
  If $B(u, v) = H$ with $u, v \in U$, then $u, v \in (U \cap \rho_H(U)) \setminus H \subset U \cap H^*$, and $v - u \parallel n$, which is parallel to the ruling line(s), so $u$ and $v$ have the same $Y$-coordinate and hence lie on the **same** ruling line of $U$. $\qquad \square$

---

### Lemma 4 (Curve Decomposition, Embedding, and Intersection Bound)
Let $U = \{x^2 + y^2 = f(z)\}$ be any of the five non-spherical quadrics of revolution, where $f(z) = -(\lambda z^2 + \mu z + \nu)$ ($\lambda \neq 1$). Let $U' = U \setminus \{x = y = 0\}$ (removing the at most $2$ points of $U$ on the $z$-axis). Then:
1. The map $\psi : U' \to \mathbb{R}^2$ given in cylindrical coordinates by
   $$\psi\big(\sqrt{f(z)}\cos\theta,\; \sqrt{f(z)}\sin\theta,\; z\big) = (e^z \cos\theta,\; e^z \sin\theta)$$
   is a continuous injective map (a topological embedding of $U'$ into $\mathbb{R}^2$).
2. For every $p = (r_p \cos\theta_p, r_p \sin\theta_p, z_p) \in U'$ ($r_p > 0$) and every $d > 0$, the sphere section $C_{p, d} := U' \cap S(p, d)$ is the union of **at most $6$** continuous simple $z$-monotone arcs $\alpha_1, \dots, \alpha_k$ ($k \le 6$) and **at most $4$** isolated points, such that:
   - the open interiors of $\alpha_1, \dots, \alpha_k$ are pairwise disjoint;
   - each closed arc $\alpha_j$ is contained entirely in one of the two closed half-spaces $\{\sin(\theta - \theta_p) \ge 0\}$ or $\{\sin(\theta - \theta_p) \le 0\}$ bounded by the vertical plane $H_p := \{\sin(\theta - \theta_p) = 0\}$ through $p$ and the $z$-axis.
3. For any two distinct pairs $(p, d) \neq (p', d')$ with $p, p' \in U'$ and $d, d' > 0$,
   $$|C_{p, d} \cap C_{p', d'}| \le 4.$$

*Proof.*
1. On $U'$, $f(z) > 0$, so each point is uniquely determined by $(\theta \bmod 2\pi, z)$ with $e^z > 0$, and $(e^z \cos\theta, e^z \sin\theta)$ uniquely recovers $z = \ln\sqrt{u^2 + v^2}$ and $(\cos\theta, \sin\theta)$. Clearly $\psi$ and $\psi^{-1}$ on $\psi(U')$ are continuous.
2. For $q = (\sqrt{f(z)}\cos\theta, \sqrt{f(z)}\sin\theta, z) \in U'$, the condition $\|q - p\|^2 = d^2$ expands as
   $$f(z) + (z - z_p)^2 + r_p^2 - d^2 = 2 r_p \sqrt{f(z)}\cos(\theta - \theta_p).$$
   Let $g(z) := f(z) + (z - z_p)^2 + r_p^2 - d^2$. Since $f(z) = -\lambda z^2 - \mu z - \nu$, the leading term of $g(z)$ is $(1 - \lambda) z^2$ with $1 - \lambda \neq 0$. Thus $h(z) := g(z)^2 - 4 r_p^2 f(z)$ is a polynomial of degree $4$ with positive leading coefficient $(1 - \lambda)^2 > 0$. Consequently, $h$ has at most $4$ real roots counted with multiplicity, and the open set $\{z \in \mathbb{R} : h(z) < 0\}$ is a union of at most $2$ bounded open intervals (any bounded open component is bounded by two roots, and a double root between two components consumes multiplicity $2$, so $3$ components would require at least $6$ roots counted with multiplicity, impossible for degree $4$). Intersecting $\{z : h(z) < 0\}$ with $\{z \in \mathbb{R} : f(z) > 0\}$ — which is $\mathbb{R}$ for types (1) and (5), $(0, \infty)$ for type (2), $(-1/\sqrt{\lambda}, 1/\sqrt{\lambda})$ for type (3), and $\mathbb{R} \setminus \{0\}$ for type (4) — yields at most $3$ open intervals $J_1, \dots, J_m$ ($m \le 3$; removing $z = 0$ on the cone can split at most one interval into two).
   For each $J_j$, let $I_j := \overline{J_j} \cap \{z : f(z) > 0\}$. On $I_j$, the ratio $\frac{g(z)}{2 r_p \sqrt{f(z)}}$ takes values in $[-1, 1]$ (strictly in $(-1, 1)$ on $J_j$), defining two continuous $z$-monotone simple arcs:
   $$\theta_+(z) = \theta_p + \arccos\!\left(\frac{g(z)}{2 r_p \sqrt{f(z)}}\right) \in [\theta_p, \theta_p + \pi], \qquad \theta_-(z) = \theta_p - \arccos\!\left(\frac{g(z)}{2 r_p \sqrt{f(z)}}\right) \in [\theta_p - \pi, \theta_p].$$
   The open interiors of these $2 m \le 6$ arcs are pairwise disjoint (since the $J_j$ are disjoint and $\theta_+(z) \in (\theta_p, \theta_p + \pi)$ while $\theta_-(z) \in (\theta_p - \pi, \theta_p)$ on $J_j$). Moreover, every closed arc lies entirely in $\{\sin(\theta - \theta_p) \ge 0\}$ or in $\{\sin(\theta - \theta_p) \le 0\}$. Any point of $C_{p, d}$ not lying on these $\le 6$ arcs must satisfy $h(z) = 0$ with $z \notin \bigcup_{j=1}^m I_j$; at each such root $z$ of $h$ (at most $4$ roots), $\cos(\theta - \theta_p) = \pm 1$ determines a unique point on $U'$. Hence there are at most $4$ such isolated points.
3. If $p = p'$ and $d \neq d'$, then $S(p, d) \cap S(p, d') = \emptyset$. If $p \neq p'$, then $S(p, d) \cap S(p', d')$ lies in the radical plane $W = \{q : 2(p' - p)\cdot q = \|p'\|^2 - \|p\|^2 + d^2 - (d')^2\}$ and is empty, a single point, or a circle $K \subset W$ whose axis is the line $\ell_{pp'}$ through $p$ and $p'$.
   We claim $K \not\subset U$. Indeed, suppose $K \subset U \cap W$. Choose rotated coordinates so $W : \rho X + e z = d_W$ with $\rho^2 + e^2 = 1$, and let $u = e X - \rho z$ be an orthonormal coordinate in $W$ perpendicular to $Y$. Substituting $X = e u + \rho d_W$ and $z = -\rho u + e d_W$ into $X^2 + Y^2 + \lambda z^2 + \mu z + \nu = 0$ yields a quadratic in $(u, Y)$ whose quadratic homogeneous part is $(e^2 + \lambda \rho^2) u^2 + Y^2$. For $U \cap W$ to contain a circle, this must be proportional to $u^2 + Y^2$, so $e^2 + \lambda \rho^2 = 1$. Since $e^2 + \rho^2 = 1$ and $\lambda \neq 1$, this forces $\rho = 0$, i.e., $W$ is horizontal ($z = c$). Then $K = \{x^2 + y^2 = f(c), z = c\}$ is a horizontal circle whose axis is the $z$-axis. Hence $p, p' \in \ell_{pp'} = \{z\text{-axis}\}$, contradicting $p, p' \in U'$.
   Therefore $K \not\subset U \cap W$. Inside the plane $W$, $K$ is an irreducible conic (degree $2$) and $U \cap W$ is a conic (degree $2$) not containing $K$. By Bézout's theorem in $W$, $|K \cap (U \cap W)| \le 4$, so $|C_{p, d} \cap C_{p', d'}| \le 4$. $\qquad \square$

---

### Lemma 5 (Stereographic Incidence Bound for Non-Degenerate Planes on $U$)
Let $U$ be any of the five non-spherical quadrics of revolution, and let $P' \subset U'$ be a set of $N$ points. Let $\mathcal{H}$ be a finite set of $M$ distinct planes in $\mathbb{R}^3$ such that for every $H \in \mathcal{H}$, the restricted quadratic polynomial $Q|_H$ is **irreducible over $\mathbb{C}$** (so $U \cap H$ is a geometrically irreducible conic, excluding double lines and pairs of lines). Then for every $\eta > 0$,
$$I(P', \mathcal{H}) \le C_\eta\!\left( N^{6/11} M^{9/11 + \eta} + N^{2/3} M^{2/3} + N + M \right),$$
where $C_\eta > 0$ depends only on $\eta$ (independent of $U, \lambda, c$).

*Proof.* Every point $p \in P' \subset U'$ is a smooth point of $U$ (on the cone, the sole singular point $(0, 0, 0)$ lies on the $z$-axis and was removed from $U'$). By symmetry of the polar bilinear form of the quadric $U$, for smooth points $p, q_0 \in U_{\mathrm{sm}}$ we have $p \in T_{q_0} U \iff q_0 \in T_p U$. For each $p \in P'$, the intersection $T_p U \cap U$ is either $\{p\}$ or a union of at most $2$ ruling lines. Hence the union of $P'$, all $H \cap U$ ($H \in \mathcal{H}$), and all $T_p U \cap U$ ($p \in P'$) is a finite union of points and algebraic curves on the 2-dimensional smooth locus $U_{\mathrm{sm}}$, and therefore cannot cover $U_{\mathrm{sm}}$. Choose $q_0 \in U_{\mathrm{sm}}$ outside this union; then $q_0 \notin P'$, $q_0 \notin H$ for all $H \in \mathcal{H}$, and $T_{q_0} U \cap P' = \emptyset$.

Choose affine coordinates $(u, v, w)$ centered at $q_0 = (0, 0, 0)$ such that $T_{q_0} U = \{w = 0\}$. Since $q_0$ is a smooth point of the irreducible quadric $U$, the defining equation of $U$ takes the form (after scaling)
$$Q_2(u, v, w) + w = 0,$$
where $Q_2$ is a homogeneous quadratic polynomial in $(u, v, w)$. Note that the quadratic form $q(s, \tau) := Q_2(s, \tau, 0)$ cannot vanish identically, for otherwise $Q_2(u, v, w) = w L(u, v, w)$ and $U : w(L + 1) = 0$ would be reducible. By a real invertible linear transformation of $(u, v)$ (fixing $w$) and rescaling $w$ by $\pm 1$ if needed, we may bring $q(s, \tau)$ into one of the **three fixed normal forms**: $s^2 + \tau^2$, $s^2 - \tau^2$, or $s^2$.

Consider central (stereographic) projection $\pi : U \setminus \{w = 0\} \to \mathbb{R}^2$ given by $\pi(u, v, w) = (s, \tau) = (u/w, v/w)$.
- Since $T_{q_0} U \cap P' = \emptyset$, $\pi$ is defined on all of $P'$.
- Conversely, for $(u, v, w) = (s w, \tau w, w) \in U$ with $w \neq 0$, $w^2 Q_2(s, \tau, 1) + w = 0 \implies w = -1 / Q_2(s, \tau, 1)$, so $\pi$ is injective on $U \setminus \{w = 0\}$, and $\pi(P')$ is a set of $N$ distinct points in $\mathbb{R}^2$.
- For any plane $H \in \mathcal{H}$, since $q_0 \notin H$, $H$ has a unique normalized equation $A u + B v + C w + 1 = 0$. Substituting $u = s w, v = \tau w, w = -1 / Q_2(s, \tau, 1)$ gives
  $$\Gamma_H : \quad Q_2(s, \tau, 1) - A s - B \tau - C = 0.$$
  Thus $\pi(P' \cap H) = \pi(P') \cap \Gamma_H$, preserving incidences identically.
- Because $Q_2(s, \tau, 1) - q(s, \tau)$ is linear in $(s, \tau)$, every $\Gamma_H$ lies in the 3-dimensional linear projective subspace $\mathcal{F}_q \subset \mathbb{PR}^5$ spanned by $\{q(s, \tau),\; s,\; \tau,\; 1\}$ (dimension $s = 3$, complexity $K = 1$). Since $q$ is one of only **three** fixed quadratic forms ($s^2 + \tau^2, s^2 - \tau^2, s^2$), only three fixed algebraic families $\mathcal{F}_q$ ever arise across all quadrics $U$, making the Sharir–Zahl constant $C_\eta$ strictly absolute (independent of $U, \lambda, c$).
- **No two distinct curves $\Gamma_{H_1}, \Gamma_{H_2}$ ($H_1, H_2 \in \mathcal{H}$) share a common irreducible component:**
  First, each $\Gamma_H$ is irreducible over $\mathbb{C}$: suppose to the contrary that $p_H(s, \tau) := Q_2(s, \tau, 1) - A s - B \tau - C$ factored over $\mathbb{C}$ into two non-constant linear polynomials $L_1(s, \tau) L_2(s, \tau)$. Homogenizing with respect to $w$ gives $Q_2(u, v, w) - w(A u + B v + C w) = \widetilde{L}_1(u, v, w)\widetilde{L}_2(u, v, w)$ for nonzero homogeneous linear forms $\widetilde{L}_1, \widetilde{L}_2$. On the plane $H = \{A u + B v + C w = -1\}$, this yields
  $$(Q_2(u, v, w) + w)\big|_H = \widetilde{L}_1\big|_H \cdot \widetilde{L}_2\big|_H.$$
  By the computation in Lemma 4(3), the quadratic homogeneous part of $Q|_H$ in orthonormal coordinates $(u', Y)$ on $H$ is $(e^2 + \lambda\rho^2)(u')^2 + Y^2$, which is never identically zero; hence $(Q_2 + w)|_H$ has degree **exactly $2$** on $H$. Consequently, neither $\widetilde{L}_1|_H$ nor $\widetilde{L}_2|_H$ can be constant on $H$ (otherwise their product would have degree $\le 1$). Thus $(Q_2 + w)|_H$ factors into two non-constant affine linear functions on $H$, contradicting that $U \cap H$ is geometrically irreducible over $\mathbb{C}$.
  Second, since $\Gamma_{H_1}$ and $\Gamma_{H_2}$ are irreducible over $\mathbb{C}$ and share the same nonzero quadratic homogeneous part $q(s, \tau)$, they share a common irreducible component if and only if they are identical polynomials, i.e., $(A_1, B_1, C_1) = (A_2, B_2, C_2)$, which means $H_1 = H_2$.

Applying Theorem A (Sharir–Zahl 2017, Theorem 1.3) with $D = 2, s = 3, K = 1$ to each of the three fixed families $\mathcal{F}_q$ yields the stated bound with $C_\eta$ depending only on $\eta$. $\qquad \square$

---

## 4. Proof of Theorem 1

By monotonicity in $\varepsilon$, it suffices to prove the theorem for $\varepsilon \in (0, 1/7)$ (the case $\varepsilon \ge 1/7$ follows immediately from any smaller $\varepsilon$). Fix $\varepsilon \in (0, 1/7)$, and set $\delta = \varepsilon$ and $\eta = \frac{\delta}{33} \in (0, 1/11)$. Let $C_1 = C_\eta \ge 1$ be the constant from Lemma 5.

Let $P' := P \setminus \{x = y = 0\}$ and $N := |P'| \ge n - 2$ (since the $z$-axis intersects $U$ in at most $2$ points). Let $t := d(P') \le d(P)$. Since $n \ge 2$, we have $d(P) \ge 1$, so any finite range $n \le n_0(\varepsilon)$ is absorbed into the implicit constant; we therefore assume $N$ is sufficiently large depending only on $\varepsilon$. We may also assume $t < c_0 N$ for a small constant $c_0 = c_0(\varepsilon) > 0$ specified below, since otherwise $d(P) \ge t \ge c_0 N = \Omega_\varepsilon(n)$, which trivially implies $\Omega_\varepsilon(n^{6/7 - \varepsilon})$.

### Step 1: Construction of the Multigraph $G$
For each $p \in P'$ and each $d \in \Delta(P')$ (so $|\Delta(P')| = t$), consider the curve $C_{p, d} = U' \cap S(p, d)$. By Lemma 4(2), $C_{p, d}$ consists of at most $6$ continuous $z$-monotone arcs $\alpha_1, \dots, \alpha_k$ ($k \le 6$) whose open interiors are pairwise disjoint and disjoint from the vertical plane $H_p$ through $p$ and the $z$-axis, together with at most $4$ isolated points.

Assign each point of $P' \cap C_{p, d}$ lying on $\bigcup_{j=1}^k \alpha_j$ to a unique arc $\alpha_j$ containing it, and on each arc $\alpha_j$ connect consecutive assigned points (ordered by strictly increasing $z$) by the corresponding open sub-arc of $\alpha_j$. Taking the image under the topological embedding $\psi : U' \hookrightarrow \mathbb{R}^2$ of Lemma 4(1) yields a drawing in $\mathbb{R}^2$ of a loopless multigraph $G = (P', E)$ with:
1. **Edge count:** Each curve $C_{p, d}$ contributes at least $|P' \cap C_{p, d}| - 10$ edges (at most $4$ isolated points omitted and at most $1$ point lost per arc across $\le 6$ arcs). Summing over all $p \in P'$ and $d \in \Delta(P')$,
   $$|E| \ge \sum_{p \in P'} \sum_{d \in \Delta(P')} \big(|P' \cap C_{p, d}| - 10\big) = N(N - 1) - 10 N t.$$
2. **Crossing upper bound:** Open edges drawn along the same curve $C_{p, d}$ are pairwise disjoint ($0$ self-crossings). For two distinct curves $C_{p, d}$ and $C_{p', d'}$, by Lemma 4(3) they intersect in at most $4$ points, and each intersection point lies in the interior of at most one edge of $C_{p, d}$ and at most one edge of $C_{p', d'}$. Thus
   $$\operatorname{cr}(G) \le 4 \binom{N t}{2} \le 2 N^2 t^2.$$
3. **Multiplicity bound:** For any unordered pair $\{u, v\} \subset P'$, each curve $C_{p, d}$ contributes at most one edge between $u$ and $v$ (since the assigned point sets on the $\le 6$ arcs are disjoint and each arc forms a simple path). Moreover, if $C_{p, d}$ contains both $u$ and $v$, then $d = \|p - u\| = \|p - v\|$, so $p \in P' \cap B(u, v)$ (the perpendicular bisector plane of $u, v$) and $d$ is uniquely determined by $p$. Therefore, the multiplicity of $\{u, v\}$ in $G$ satisfies
   $$\mu_G(u, v) \le |P' \cap B(u, v)|.$$

### Step 2: Pruning High-Multiplicity Edges
Set the multiplicity threshold
$$r := \max\!\big(5,\; \lceil 2 C_1 \rceil,\; \lceil N^{2/7 + \delta} \rceil\big).$$
Let $E_{\mathrm{bad}} \subset E$ be the set of all multigraph edges $e \in E$ (with endpoints $\{u, v\}$, drawn on some curve $C_{p, d}$) such that $|P' \cap B(u, v)| \ge r$. Each $e \in E_{\mathrm{bad}}$ determines a plane $H = B(u, v)$ with $|P' \cap H| \ge r$, a point $p \in P' \cap H$, and an unordered pair $\{u, v\} \subset P' \setminus H$ with $v = \rho_H(u)$ (so $u, v \in (U \cap \rho_H(U)) \setminus H$).

We partition all planes $H$ with $|P' \cap H| \ge r$ according to Lemma 3 and bound the contribution of each class to $|E_{\mathrm{bad}}|$:

1. **Horizontal planes ($\rho = 0$):**
   By Lemma 3(1), if $H$ is not a horizontal symmetry plane of $U$, then $(U \cap \rho_H(U)) \setminus H = \emptyset$, contributing $0$ edges. If $e = (u, v)$ is drawn on $C_{p, d}$ and $B(u, v) = H$ is a horizontal symmetry plane, then $p \in P' \cap H$ uniquely forces $H = \{z = z_p\}$, and $u, v$ satisfy $z_u < z_p < z_v$ (or $z_v < z_p < z_u$). Because each of the $\le 6$ arcs $\alpha_j$ of $C_{p, d}$ is strictly $z$-monotone, each arc crosses the plane $z = z_p$ at most once. Thus each pair $(p, d)$ ($p \in P'$, $d \in \Delta(P')$) contributes at most $6$ edges across all horizontal symmetry planes combined, giving
   $$|E_{\mathrm{bad}}^{\mathrm{horiz}}| \le 6 N t.$$

2. **Vertical planes ($e = 0$):**
   By Lemma 3(2), if $H$ does not contain the $z$-axis, then $(U \cap \rho_H(U)) \setminus H = \emptyset$, contributing $0$ edges. If $H$ is a vertical plane containing the $z$-axis and $p \in P' \cap H$, then $H = H_p = \{\sin(\theta - \theta_p) = 0\}$. By Lemma 4(2), every closed arc $\alpha_j$ of $C_{p, d}$ lies entirely in one closed half-space bounded by $H_p$. Since $B(u, v) = H_p$ requires $u$ and $v = \rho_{H_p}(u)$ to lie in **strictly opposite** open half-spaces bounded by $H_p$, no arc $\alpha_j$ can contain both $u$ and $v$, so **no** edge on $C_{p, d}$ can have $B(u, v) = H_p$. Thus
   $$|E_{\mathrm{bad}}^{\mathrm{vert}}| = 0.$$

3. **Critical tilted planes ($\rho > 0, e \neq 0, \rho^2 + \lambda e^2 = 0$):**
   For types (1)–(3), $\lambda \ge 0$, so $\rho^2 + \lambda e^2 > 0$ and this class is empty ($|E_{\mathrm{bad}}^{\mathrm{crit}}| = 0$).
   For types (4)–(5) (circular cone or hyperboloid of one sheet, where no $3$ points of $P$ are collinear), Lemma 3(4) shows that any pair $\{u, v\} \subset P'$ with $B(u, v) = H$ critical must lie on a common ruling line of $U$. Since every ruling line contains at most $2$ points of $P'$ and every point of $P'$ lies on $1$ ruling (cone) or $2$ rulings (hyperboloid of one sheet), there are at most $N$ such unordered pairs $\{u, v\}$ in total across all critical planes. For each such pair, $H = B(u, v)$ is a plane intersecting $U$ in either a non-degenerate conic (at most $3 t + 1$ points of $P'$ by Lemma 2) or at most $2$ ruling lines (at most $4$ points of $P'$ by no-three-collinear). Thus
   $$|E_{\mathrm{bad}}^{\mathrm{crit}}| \le N (3 t + 4).$$

4. **Non-critical tilted planes ($\rho > 0, e \neq 0, \rho^2 + \lambda e^2 \neq 0$):**
   Denote by $\mathcal{H}_{\mathrm{nc}}$ the set of all non-critical tilted planes $H$ with $|P' \cap H| \ge r$. Observe that if a tilted plane $H'$ has $Q|_{H'}$ reducible over $\mathbb{C}$, then its real zero locus $U \cap H'$ is either empty, a single real point (intersection of two complex-conjugate lines), or a union of at most $2$ real lines (possibly a double line):
   - for types (2)–(3), $U$ contains no real lines, and for type (1), no tilted plane contains a vertical ruling of the cylinder; hence any $\mathbb{C}$-reducible tilted section contains at most $1$ real point ($< 5 \le r$);
   - for types (4)–(5), under the no-three-collinear hypothesis, any union of at most $2$ real lines contains at most $2 + 2 = 4 < 5 \le r$ points of $P'$, and any pair of complex-conjugate lines contains at most $1$ real point.
   Hence **every** tilted plane $H'$ with $|P' \cap H'| \ge r$ (whether $H' = H$ or $H' = H^*$, noting $H^*$ is also tilted) necessarily has $Q|_{H'}$ **irreducible over $\mathbb{C}$**, so both Lemma 2 ($|P' \cap H'| \le 3 t + 1$) and Lemma 5 apply to any collection of such planes!

   By Lemma 5, for any collection $\mathcal{H}$ of $M$ distinct planes in $\mathbb{R}^3$ each containing at least $x \ge r \ge \max(5, 2 C_1)$ points of $P'$:
   $$M x \le I(P', \mathcal{H}) \le C_1 \!\left( N^{6/11} M^{9/11 + \eta} + N^{2/3} M^{2/3} + N + M \right).$$
   Since $x \ge 2 C_1$, we have $C_1 M \le \frac{1}{2} M x$, so
   $$\frac{1}{2} M x \le C_1 \!\left( N^{6/11} M^{9/11 + \eta} + N^{2/3} M^{2/3} + N \right).$$
   At least one of the three terms on the right is at least $\frac{1}{6} M x$, which gives
   $$M \le C_2 \!\left( \frac{N^{\gamma_1}}{x^{\gamma_2}} + \frac{N^2}{x^3} + \frac{N}{x} \right) =: F(x),$$
   where
   $$\gamma_1 := \frac{6}{2 - 11\eta} = 3 + \frac{33\eta}{2 - 11\eta}, \qquad \gamma_2 := \frac{11}{2 - 11\eta} > \frac{11}{2}, \qquad C_2 := \max\!\big((6 C_1)^{\gamma_2},\; (6 C_1)^3,\; 6 C_1\big).$$

   Now, for each $H \in \mathcal{H}_{\mathrm{nc}}$, let $m(H) := |P' \cap H| \in [r, 3 t + 1]$ and $m^*(H) := |P' \cap H^*|$. By Lemma 3(3), every pair $\{u, v\} \subset P'$ with $B(u, v) = H$ satisfies $u, v \in P' \cap H^*$ with $v = \rho_H(u) \neq u$, so there are at most $m^*(H) / 2$ such pairs. Each pair appears on at most $m(H)$ curves $C_{p, d}$ ($p \in P' \cap H$). Hence
   $$|E_{\mathrm{bad}}^{\mathrm{nc}}| \le \frac{1}{2} \sum_{H \in \mathcal{H}_{\mathrm{nc}}} m(H)\, m^*(H).$$
   Decompose $\mathcal{H}_{\mathrm{nc}}$ (restricting to planes with $m^*(H) \ge 1$, as $m^*(H) = 0$ contributes $0$) into aligned dyadic buckets
   $$\mathcal{H}_{a, b} := \big\{ H \in \mathcal{H}_{\mathrm{nc}} : a \le m(H) < 2 a,\; b \le m^*(H) < 2 b \big\}$$
   over $a = 2^i r$ ($i \in \mathbb{Z}_{\ge 0}$, $a \le 3 t + 1$) and $b = 2^j r$ ($j \in \mathbb{Z}$ with $2^j r \le 3 t + 1$, allowing negative $j$ so that all positive integers $m^*(H) \ge 1$ are covered and $\max(a, b)$ is always of the form $2^k r$ with $k \ge 0$; note that whenever $m^*(H) \ge r$, $U \cap H^*$ is a geometrically irreducible conic so $m^*(H) \le 3 t + 1$ by Lemma 2). Let $M_{a, b} := |\mathcal{H}_{a, b}|$.
   - Whenever $b \le a$: since every $H \in \mathcal{H}_{a, b}$ has $m(H) \ge a \ge r$, Lemma 5 gives $M_{a, b} \le F(a)$.
   - Whenever $b > a$: since $b > a \ge r$, every $H^* \in \mathcal{H}_{a, b}^*$ has $m(H^*) \ge b \ge r$, AND by Lemma 3(4) the map $H \mapsto H^*$ is **injective** on $\mathcal{H}_{\mathrm{nc}}$, so $|\mathcal{H}_{a, b}^*| = M_{a, b}$ and Lemma 5 gives $M_{a, b} \le F(b)$.

   Therefore $M_{a, b} \le F(\max(a, b))$ for every dyadic pair $(a, b)$. Summing over all $i \ge 0$ and $j \in \mathbb{Z}$ with $a, b \le 3 t + 1$:
   $$\begin{aligned}
   |E_{\mathrm{bad}}^{\mathrm{nc}}| &\le \frac{1}{2} \sum_{a, b} (2a)(2b)\, M_{a, b} = 2 \sum_{a = 2^i r} \sum_{\substack{b = 2^j r \\ j \le i}} a b F(a) + 2 \sum_{\substack{b = 2^j r \\ j \ge 1}} \sum_{\substack{a = 2^i r \\ 0 \le i < j}} a b F(b) \\
   &\le 2 \sum_{a = 2^i r} a (2a) F(a) + 2 \sum_{\substack{b = 2^j r \\ j \ge 1}} b \cdot b F(b) \le 6 \sum_{\substack{x = 2^k r,\; k \ge 0 \\ x \le 3 t + 1}} x^2 F(x).
   \end{aligned}$$
   Since $\gamma_2 - 2 > 7/2 > 1$, the geometric series in $x = 2^k r$ yields
   $$|E_{\mathrm{bad}}^{\mathrm{nc}}| \le 12 C_2 \frac{N^{\gamma_1}}{r^{\gamma_2 - 2}} + 12 C_2 \frac{N^2}{r} + 24 C_2 N (3 t + 1).$$

### Step 3: Final Crossing Lemma Comparison
Recall $\eta = \delta / 33 < 1/11$ (since $\delta = \varepsilon < 1/7$). Then $2 - 11\eta = 2 - \delta/3 > 3/2$, so
$$\gamma_1 = 3 + \frac{33\eta}{2 - 11\eta} = 3 + \frac{\delta}{2 - \delta/3} < 3 + \delta, \qquad \gamma_2 - 2 > \frac{7}{2}.$$
With $r \ge N^{2/7 + \delta}$, we have
$$\frac{N^{\gamma_1}}{r^{\gamma_2 - 2}} \le \frac{N^{3 + \delta}}{N^{(7/2)(2/7 + \delta)}} = N^{2 - \frac{5}{2}\delta}.$$
Combining all classes of $E_{\mathrm{bad}}$ and the $10 N t$ edge loss in Step 1:
$$|E_{\mathrm{bad}}| + 10 N t \le 12 C_2 N^{2 - \frac{5}{2}\delta} + 12 C_2 N^{12/7 - \delta} + (72 C_2 + 19) N t + (24 C_2 + 4) N.$$
Set $c_0 := \frac{1}{4(72 C_2 + 19)}$. If $t \ge c_0 N$, we are already done. Otherwise $t < c_0 N$, and for $N$ sufficiently large depending only on $\varepsilon$, the sum above is at most $\frac{1}{2} N^2$, while $N(N - 1) \ge \frac{3}{4} N^2$.

Let $G' = (P', E')$ with $E' := E \setminus E_{\mathrm{bad}}$. Then:
1. $|E'| \ge \frac{1}{4} N^2$;
2. Every edge $\{u, v\}$ in $G'$ has multiplicity $\mu_{G'}(u, v) \le \mu_G(u, v) \le |P' \cap B(u, v)| < r$;
3. For $N$ sufficiently large (since $r = O_\varepsilon(N^{2/7 + \delta})$ and $2/7 + \delta < 1$), $|E'| \ge \frac{1}{4} N^2 \ge 4 r N$.

Applying Lemma 1 to $G'$ and comparing with the crossing upper bound from Step 1 gives
$$\frac{N^4}{4096 \, r} \le \frac{|E'|^3}{64 \, r \, N^2} \le \operatorname{cr}(G') \le \operatorname{cr}(G) \le 2 N^2 t^2.$$
Hence
$$t^2 \ge \frac{N^2}{8192 \, r} = \Omega_\varepsilon\!\left(N^{12/7 - \delta}\right) \implies d(P) \ge t = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon/2}\right) = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon}\right). \qquad \blacksquare$$
