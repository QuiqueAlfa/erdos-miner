# Improved Asymptotic Lower Bounds for Erdős Problem #1208 ($F_d(n)$ for all $d \ge 3$)

- **Problem:** Erdős Problem #1208 ($F_d(n)$ for all $d \ge 3$)
- **Author:** `QuiqueAlfa`
- **Date:** 2026-12-26

## 1. Main Theorems

For $d \ge 2$ and $n \ge 1$, let $F_d(n)$ be the largest integer $t$ such that every set $P \subset \mathbb{R}^d$ of $n$ points contains a subset $A \subseteq P$ of size $t$ with all $\binom{t}{2}$ pairwise Euclidean distances distinct. For $k \ge 2$ and $t \ge 1$, let $s_k(t)$ denote the smallest integer $n$ such that every $n$-point subset of the unit $k$-sphere $\mathbb{S}^k = \{x \in \mathbb{R}^{k+1} : \|x\|_2 = 1\}$ contains $t$ points with all $\binom{t}{2}$ pairwise Euclidean distances distinct, and let $H_d(t)$ denote the smallest $n$ such that $F_d(n) \ge t$.

Previously, the best known lower bound for $d \ge 3$ was that of Conlon, Fox, Gasarch, Harris, Ulrich, and Zbarsky (CFGHUZ, *SIAM J. Discrete Math.* **29** (2015), 472–480):
$$F_d(n) \gg_d n^{\frac{1}{3d - 3}} (\log n)^{\frac{1}{3} - \frac{2}{3d - 3}} \qquad (d \ge 3),$$
which in $d = 3$ gives $F_3(n) \gg n^{1/6}$ (with no logarithmic factor).

We prove strict polynomial exponent improvements in **every** dimension $d \ge 3$, unconditionally and using only classical peer-reviewed theorems:

> **Theorem 1 ($\mathbb{R}^3$ and $\mathbb{S}^3$).** For every $\varepsilon > 0$, there exist constants $c_\varepsilon, C_\varepsilon > 0$ such that:
> 1. For all integers $n \ge 1$, $F_3(n) \ge c_\varepsilon \, n^{\frac{2}{11} - \varepsilon}$.
> 2. For all integers $n \ge 1$, every $n$-point subset of $\mathbb{S}^3 \subset \mathbb{R}^4$ contains a subset of size at least $c_\varepsilon \, n^{\frac{2}{11} - \varepsilon}$ with all pairwise distances distinct; equivalently, for all integers $t \ge 1$,
> $$s_3(t) \le C_\varepsilon \, t^{\frac{11}{2} + \varepsilon}.$$

> **Theorem 2 (All dimensions $d \ge 3$).** For every integer $d \ge 3$ and every $\varepsilon > 0$, there exist constants $c_{d,\varepsilon}, C_{d,\varepsilon} > 0$ such that for all integers $n \ge 1$ and $t \ge 1$:
> $$s_d(t) \le C_{d,\varepsilon} \, t^{3d - \frac{7}{2} + \varepsilon}, \qquad H_d(t) \le C_{d,\varepsilon} \, t^{3d - \frac{7}{2} + \varepsilon}, \qquad F_d(n) \ge c_{d,\varepsilon} \, n^{\frac{2}{6d - 7} - \varepsilon}.$$

Since $\frac{2}{6d - 7} = \frac{1}{3d - 7/2} > \frac{1}{3d - 3}$ for every integer $d \ge 3$ (specifically $\frac{2}{11} \approx 0.1818 > \frac{1}{6} \approx 0.1667$ in $d = 3$, $\frac{2}{17} \approx 0.1176 > \frac{1}{9} \approx 0.1111$ in $d = 4$, $\frac{2}{23} \approx 0.0870 > \frac{1}{12} \approx 0.0833$ in $d = 5$), Theorem 2 strictly improves CFGHUZ (2015) by a polynomial factor in every dimension $d \ge 3$.

---

## 2. Peer-Reviewed External Results Used

Our argument invokes directly three published peer-reviewed results (which themselves rest on polynomial partitioning and the Guth–Katz incidence machinery):

1. **Komlós–Sulyok–Szemerédi (1975)** (*Acta Math. Acad. Sci. Hungar.* **26** (1975), 113–121, p. 114 & Remark 2): There exists an absolute constant $c_{\mathrm{KSS}} > 0$ such that every finite set $Z \subset \mathbb{Z}$ of size $m \ge 1$ contains a Sidon ($B_2$) subset $Y \subseteq Z$—meaning all pairwise sums $y_1 + y_2$ ($y_1 \le y_2$) are distinct, which in particular excludes three-term arithmetic progressions and ensures all $\binom{|Y|}{2}$ pairwise distances $|y_1 - y_2|$ ($y_1 \neq y_2$) are distinct—of size $|Y| \ge c_{\mathrm{KSS}} \, m^{1/2}$.
2. **Charalambides (2013)** (*J. Geom.* **104**(3) (2013), 439–442, Propositions 2.1 and 3.1): There exists an absolute constant $c_{\mathrm{Ch}} > 0$ such that every $m$-point set ($m \ge 2$) in $\mathbb{R}^2$ or on any Euclidean 2-sphere $S^2 \subset \mathbb{R}^3$ (or $\mathbb{R}^4$) contains a subset of size at least $c_{\mathrm{Ch}} \, m^{1/3} / \log m$ with all pairwise distances distinct. *(Remark: Proposition 3.1 rests on the spherical Guth–Katz quadruple energy bound $Q_{\mathbb{S}^2}(P) \ll N^3 \log N$, proved via the Klein quadric / $\mathrm{SO}(3)$ framework—see also Rudnev–Selig, SIAM J. Discrete Math. **30**(2) (2016), 934–954. Moreover, our proof has substantial margin on $\mathbb{S}^2$: setting $m_{\mathrm{bis}} = \lceil n_1^{7/11 - \delta} \rceil$, any lower bound $F_{\mathbb{S}^2}(m) \gg m^{\alpha_2}$ with $\alpha_2 > 2/7 \approx 0.2857$ already yields the exact same exponent $2/11 - \varepsilon$ in Theorem 1.)*
3. **Basit–Sheffer (2014)** (*J. Comput. Geom.* **5**(1) (2014), 284–302, Definition 1.1 & Theorem 1.2): A set $\Sigma$ of $N$ distinct spheres in $\mathbb{R}^3$ is *$k$-non-degenerate* ($1 < k < N$) if no Euclidean circle is fully contained in $k$ spheres of $\Sigma$. For every $\varepsilon' > 0$, there exists a constant $C_0 = C_0(\varepsilon') \ge 1$ (depending only on $\varepsilon'$, uniformly in $k$) such that for any set $P \subset \mathbb{R}^3$ of $m$ points and any $k$-non-degenerate set $\Sigma$ of $N$ spheres in $\mathbb{R}^3$ with $1 < k < N$, the number of point-sphere incidences satisfies
$$I(P, \Sigma) \le C_0 \left( m^{\frac{3}{4} + \varepsilon'} N^{\frac{3}{4}} k^{\frac{1}{4}} + N + m k \right).$$
*(Remark on uniformity in growing $k$: Although Definition 1.1 informally calls $1 < k < N$ a "constant", Theorem 1.2 tracks $k$ explicitly and states that the proportionality constant depends only on $\varepsilon'$. Indeed, Basit–Sheffer themselves apply the identical inductive scheme with growing parameter $\ell = m^{50/149} k^{53/149} \to \infty$ in their proof of Theorem 1.3 via Theorem 3.2. In their induction on $m + N$, the partitioning degrees $D(\varepsilon')$ and $E_i(D, \varepsilon')$ and the constants $\alpha_2, \alpha_1$ are chosen independently of $k$; cells with $N_i \le k$ satisfy $I \le m_i N_i \le m_i k$ trivially; and the extra $m_0^i$ term when an irreducible component $Z(f_i)$ is itself a sphere of $\Sigma$ is absorbed uniformly in $k$ by splitting at $m \le N^3 k$—where $m \le m^{3/4} N^{3/4} k^{1/4}$—versus $m > N^3 k$, where points on $\le 2k$ spheres contribute $\le 2mk$ and points on $d_p > 2k$ spheres yield $\sum d_p^3/4 \le 2 N^3$ non-co-circular triples, bounding their incidences by $2 m^{2/3} N \le 2 m \le 2 mk$ by Hölder.)*

---

## 3. Auxiliary Lemmas (Self-Contained)

### Lemma 3.1 (Lines and Circles via Freiman 2-Isomorphism and KSS 1975)
There exists an absolute constant $c_1 > 0$ such that:
1. Every $m$-point subset $P$ of a line $L \subset \mathbb{R}^d$ ($d \ge 1$) contains a subset of size $\ge c_1 m^{1/2}$ with all pairwise Euclidean distances distinct.
2. Every $m$-point subset $P$ of a Euclidean circle $C \subset \mathbb{R}^d$ ($d \ge 2$) contains a subset of size $\ge \frac{c_1}{\sqrt{2}} m^{1/2}$ with all pairwise Euclidean distances distinct.

**Proof.**
First, let $X = \{x_1, \dots, x_m\} \subset \mathbb{R}$ be any finite set of $m$ real numbers. Let $V = \mathrm{span}_{\mathbb{Q}}(X) \subset \mathbb{R}$ and choose a $\mathbb{Q}$-basis $e_1, \dots, e_r$ of $V$. Write $x_i = \sum_{j=1}^r q_{i,j} e_j$ with $q_{i,j} \in \mathbb{Q}$. Choose a positive integer $D$ clearing all denominators so $a_{i,j} := D q_{i,j} \in \mathbb{Z}$, and set $M := \max_{i,j} |a_{i,j}|$ and $B := 4M + 1$. Define $\phi : X \to \mathbb{Z}$ by
$$\phi(x_i) := \sum_{j=1}^r a_{i,j} B^{j-1}.$$
For any $x_a, x_b, x_c, x_d \in X$ and $\sigma \in \{+1, -1\}$, the coefficients $u_j := (a_{a,j} - a_{b,j}) - \sigma (a_{c,j} - a_{d,j})$ satisfy $|u_j| \le 4M < B$. By uniqueness of balanced base-$B$ representations (if $\sum_{j=1}^r u_j B^{j-1} = 0$ with $|u_j| < B$, induction on $j$ from $1$ to $r$ modulo $B$ yields $u_j = 0$ for all $j$), we have
$$\phi(x_a) - \phi(x_b) = \sigma(\phi(x_c) - \phi(x_d)) \iff \forall j,\; q_{a,j} - q_{b,j} = \sigma(q_{c,j} - q_{d,j}) \iff x_a - x_b = \sigma(x_c - x_d).$$
In particular, $\phi$ is injective ($|\phi(X)| = m$) and $|\phi(x_a) - \phi(x_b)| = |\phi(x_c) - \phi(x_d)| \iff |x_a - x_b| = |x_c - x_d|$. Applying Komlós–Sulyok–Szemerédi (1975) to $\phi(X) \subset \mathbb{Z}$ produces a subset $Y \subseteq X$ of size $\ge c_{\mathrm{KSS}} m^{1/2}$ with all pairwise distances $|y_1 - y_2|$ distinct.

For (1), an isometry $L \cong \mathbb{R}$ yields the claim with $c_1 = c_{\mathrm{KSS}}$.

For (2), let $C$ have radius $\rho > 0$ and identify $C$ isometrically with $\{(\rho \cos\theta, \rho \sin\theta) : \theta \in [0, 2\pi)\}$. Partition $[0, 2\pi)$ into $[0, \pi)$ and $[\pi, 2\pi)$; by pigeonhole, one half-circle contains at least $m/2$ points of $P$. Rotating by $\pi$ if necessary, let $\Theta \subset [0, \pi)$ be their angles ($|\Theta| \ge m/2$). For any $\theta_1, \theta_2 \in [0, \pi)$, the Euclidean chord length is $2\rho \sin(|\theta_1 - \theta_2|/2)$. Since $u \mapsto 2\rho \sin(u/2)$ is strictly increasing on $[0, \pi)$, two chords have equal length if and only if they have equal angular difference $|\theta_1 - \theta_2|$. Applying the real-line bound to $\Theta$ gives a distinct-distance subset of size $\ge c_{\mathrm{KSS}} (m/2)^{1/2} = \frac{c_1}{\sqrt{2}} m^{1/2}$. $\square$

---

### Lemma 3.2 (Stereographic Projection of $\mathbb{S}^3$ and Circle Multiplicity)
Let $P_1 \subset \mathbb{S}^3 \subset \mathbb{R}^4$ be a finite set of $n_1 \ge 2$ points containing **no antipodal pair** ($x \neq -y$ for all $x, y \in P_1$). Let $\Delta(P_1) = \{\|x - y\|_2 : x, y \in P_1,\; x \neq y\}$ be the set of positive distances determined by $P_1$. For each $p \in P_1$ and $r \in \Delta(P_1)$, define
$$S_{\mathbb{S}^3}(p, r) := \{x \in \mathbb{S}^3 : \|x - p\|_2 = r\} = \left\{x \in \mathbb{S}^3 : \langle x, p \rangle = 1 - \frac{r^2}{2}\right\}.$$
Then:
1. Every $r \in \Delta(P_1)$ satisfies $0 < r < 2$, so $\alpha_r := 1 - r^2/2 \in (-1, 1)$.
2. The spheres $S_{\mathbb{S}^3}(p, r)$ for $(p, r) \in P_1 \times \Delta(P_1)$ are pairwise distinct subsets of $\mathbb{S}^3$.
3. There exists a point $N \in \mathbb{S}^3 \setminus P_1$ lying on none of the spheres $S_{\mathbb{S}^3}(p, r)$ ($(p, r) \in P_1 \times \Delta(P_1)$). After an orthogonal rotation of $\mathbb{R}^4$ sending $N$ to $(0, 0, 0, 1)$, the stereographic projection
$$\pi_N : \mathbb{S}^3 \setminus \{N\} \to \mathbb{R}^3, \qquad \pi_N(x_1, x_2, x_3, x_4) = \frac{1}{1 - x_4}(x_1, x_2, x_3)$$
is a bijection mapping every $S_{\mathbb{S}^3}(p, r)$ to a genuine Euclidean 2-sphere $\tilde{S}(p, r) \subset \mathbb{R}^3$ of positive radius, and all $|P_1| \cdot |\Delta(P_1)|$ image spheres are pairwise distinct.
4. For any subset $R \subseteq \Delta(P_1)$, let $\tilde{\Sigma}_R := \{\tilde{S}(p, r) : p \in P_1,\; r \in R\}$. If every Euclidean circle $C \subset \mathbb{S}^3$ contains strictly fewer than $\ell$ points of $P_1$ (with $\ell \ge 2$), then $\tilde{\Sigma}_R$ is **$\ell$-non-degenerate** in $\mathbb{R}^3$.

**Proof.**
1. For distinct $x, y \in P_1 \subset \mathbb{S}^3$, $\|x - y\|_2^2 = 2 - 2\langle x, y \rangle \in (0, 4]$ with equality to $4$ iff $y = -x$. Since $P_1$ is antipode-free, $0 < r < 2$ and $\alpha_r \in (-1, 1)$.

2. For each $(p, r) \in P_1 \times \Delta(P_1)$, $S_{\mathbb{S}^3}(p, r) = \mathbb{S}^3 \cap H_{p, \alpha_r}$ where $H_{p, \alpha_r} = \{x \in \mathbb{R}^4 : \langle x, p \rangle = \alpha_r\}$. Since $|\alpha_r| < 1$, this intersection is a 2-sphere of radius $\sqrt{1 - \alpha_r^2} > 0$, which affinely spans $H_{p, \alpha_r}$. Thus $S_{\mathbb{S}^3}(p_1, r_1) = S_{\mathbb{S}^3}(p_2, r_2)$ implies $H_{p_1, \alpha_{r_1}} = H_{p_2, \alpha_{r_2}}$. Because $\|p_1\|_2 = \|p_2\|_2 = 1$, two hyperplanes coincide iff $(p_2, \alpha_{r_2}) = \pm (p_1, \alpha_{r_1})$. Since $p_2 \neq -p_1$ ($P_1$ is antipode-free), we must have $p_2 = p_1$ and $\alpha_{r_2} = \alpha_{r_1}$, hence $r_2 = r_1$.

3. Each $S_{\mathbb{S}^3}(p, r)$ is a smooth 2-dimensional submanifold of the 3-dimensional manifold $\mathbb{S}^3$ (measure zero on $\mathbb{S}^3$), and $P_1$ is finite. A finite union of points and 2-spheres cannot cover $\mathbb{S}^3$, so there exists $N \in \mathbb{S}^3 \setminus (P_1 \cup \bigcup_{p, r} S_{\mathbb{S}^3}(p, r))$. Rotate $\mathbb{R}^4$ orthogonally so $N = (0, 0, 0, 1)$. The inverse of $\pi_N$ is
$$\pi_N^{-1}(u) = \left(\frac{2u_1}{\|u\|^2 + 1},\; \frac{2u_2}{\|u\|^2 + 1},\; \frac{2u_3}{\|u\|^2 + 1},\; \frac{\|u\|^2 - 1}{\|u\|^2 + 1}\right) \in \mathbb{S}^3 \setminus \{N\},$$
verified identically by $(2u_1)^2 + (2u_2)^2 + (2u_3)^2 + (\|u\|^2 - 1)^2 = (\|u\|^2 + 1)^2$.
For $p = (p_1, p_2, p_3, p_4) \in P_1$ and $\alpha = \alpha_r \in (-1, 1)$, the condition $N \notin S_{\mathbb{S}^3}(p, r)$ says precisely $p_4 = \langle N, p \rangle \neq \alpha$. Substituting $x = \pi_N^{-1}(u)$ into $\langle x, p \rangle = \alpha$ gives
$$(p_4 - \alpha)\|u\|^2 + 2(p_1 u_1 + p_2 u_2 + p_3 u_3) - (p_4 + \alpha) = 0.$$
Dividing by $p_4 - \alpha \neq 0$ and completing the square using $p_1^2 + p_2^2 + p_3^2 + p_4^2 = 1$ yields
$$\left\|u + \frac{(p_1, p_2, p_3)}{p_4 - \alpha}\right\|_2^2 = \frac{p_1^2 + p_2^2 + p_3^2 + p_4^2 - \alpha^2}{(p_4 - \alpha)^2} = \frac{1 - \alpha^2}{(p_4 - \alpha)^2} > 0.$$
Hence $\tilde{S}(p, r) = \pi_N(S_{\mathbb{S}^3}(p, r))$ is a Euclidean 2-sphere in $\mathbb{R}^3$ of positive radius $\frac{\sqrt{1 - \alpha^2}}{|p_4 - \alpha|}$. Since $\pi_N$ is a bijection on $\mathbb{S}^3 \setminus \{N\}$, distinct $S_{\mathbb{S}^3}(p, r)$ map to distinct spheres $\tilde{S}(p, r)$.

4. Let $\tilde{C} \subset \mathbb{R}^3$ be any Euclidean circle contained in $q$ distinct spheres $\tilde{S}(p_1, r_1), \dots, \tilde{S}(p_q, r_q) \in \tilde{\Sigma}_R$. Write $\tilde{C}$ as the intersection of a plane $\{\langle v, u \rangle = \beta\}$ ($v \in \mathbb{R}^3 \setminus \{0\}$) and a 2-sphere $\{\|u - c_0\|_2^2 = R_0^2\}$ ($R_0 > 0$). Under $u = \frac{1}{1-x_4}(x_1, x_2, x_3)$ and $\|u\|^2 = \frac{1+x_4}{1-x_4}$ (for $x \in \mathbb{S}^3 \setminus \{N\}$), these two equations pull back to two hyperplanes in $\mathbb{R}^4$:
$$H_1 : v_1 x_1 + v_2 x_2 + v_3 x_3 + \beta x_4 = \beta, \qquad H_2 : (1 + x_4) - 2\langle c_0, (x_1, x_2, x_3) \rangle + (\|c_0\|^2 - R_0^2)(1 - x_4) = 0.$$
Notice $N = (0,0,0,1) \in H_1$, while at $N$ the left-hand side of $H_2$ equals $2 \neq 0$, so $N \notin H_2$. Since $H_1 \cap H_2$ is nonempty (containing $C := \pi_N^{-1}(\tilde{C})$), $H_1$ and $H_2$ are neither equal nor parallel, so $A := H_1 \cap H_2$ is an affine 2-plane in $\mathbb{R}^4$ not containing $N$. Because $\tilde{C}$ is infinite, $C = A \cap \mathbb{S}^3 \subset \mathbb{S}^3 \setminus \{N\}$ is a Euclidean circle of positive radius $\rho > 0$.

Let $c_* \in A$ be the center of $C$ and let $W \subset \mathbb{R}^4$ be the 2-dimensional linear subspace parallel to $A$, so $C = \{c_* + w : w \in W,\; \|w\|_2 = \rho\}$. For every $a \in \{1, \dots, q\}$, $C \subset S_{\mathbb{S}^3}(p_a, r_a)$ means $\langle p_a, c_* + w \rangle = \alpha_{r_a}$ for all $w \in W$ with $\|w\|_2 = \rho$. Replacing $w$ by $-w$ shows $\langle p_a, w \rangle = 0$ for all $w \in W$, so $p_a \in W^\perp$, AND $\alpha_{r_a} = \langle p_a, c_* \rangle$ is uniquely determined by $p_a$ (hence $r_a$ is uniquely determined by $p_a$). Because the spheres $\tilde{S}(p_a, r_a)$ are pairwise distinct, the centers $p_1, \dots, p_q$ must be pairwise distinct points of $P_1 \cap (W^\perp \cap \mathbb{S}^3)$. Since $\dim(W^\perp) = 4 - 2 = 2$, $C^\perp := W^\perp \cap \mathbb{S}^3$ is a Euclidean (great) circle on $\mathbb{S}^3$. By hypothesis, $|P_1 \cap C^\perp| < \ell$, so $q < \ell$. Thus $\tilde{\Sigma}_R$ is $\ell$-non-degenerate. $\square$

---

### Lemma 3.3 (Self-Contained Rainbow $K_t$ Bound for $m$-Good Colorings)
Let $m, t \ge 1$ be integers, and let $n \ge 6 m t^3$. Suppose the edges of $K_n$ are colored so that every vertex is incident to at most $m$ edges of any single color. Then $K_n$ contains a rainbow $K_t$ (all $\binom{t}{2}$ edges of distinct colors).

**Proof.**
Let $V$ be the vertex set of $K_n$. For each vertex $u$ and color $c$, let $d_{u,c} \le m$ be the number of edges of color $c$ incident to $u$; let $e_c$ be the total number of edges of color $c$.
- The number $|\mathcal{C}_3|$ of monochromatic cherries (3-sets $\{u, v, w\}$ with two edges of the same color) satisfies
$$|\mathcal{C}_3| \le \sum_{u \in V} \sum_c \binom{d_{u,c}}{2} \le \sum_{u \in V} \frac{m - 1}{2} \sum_c d_{u,c} = \frac{n(n-1)(m-1)}{2} \le \frac{1}{2} m n^2.$$
- Since $2 e_c = \sum_{u \in V} d_{u,c} \le m n$, every color has $e_c \le \frac{1}{2} m n$, while $\sum_c e_c = \binom{n}{2} < \frac{1}{2} n^2$. Hence the number $|\mathcal{C}_4|$ of unordered pairs of disjoint edges of the same color satisfies
$$|\mathcal{C}_4| \le \sum_c \binom{e_c}{2} \le \frac{1}{2} \left(\max_c e_c\right) \sum_c e_c \le \frac{1}{8} m n^3.$$

Form a random subset $S \subseteq V$ by including each vertex independently with probability $p := \frac{2t}{n}$ (note $0 < p \le \frac{1}{3} < 1$ since $n \ge 6 m t^3 \ge 6 t$). Obtain $S' \subseteq S$ by deleting one vertex from each monochromatic cherry contained in $S$ and one vertex from each disjoint monochromatic edge pair contained in $S$. Then $S'$ spans a rainbow clique, and
$$\mathbb{E}[|S'|] \ge p n - p^3 |\mathcal{C}_3| - p^4 |\mathcal{C}_4| \ge 2t - \frac{8 t^3}{n^3} \cdot \frac{1}{2} m n^2 - \frac{16 t^4}{n^4} \cdot \frac{1}{8} m n^3 = 2t - \frac{4 m t^3}{n} - \frac{2 m t^4}{n}.$$
Since $n \ge 6 m t^3$ and $t \ge 1$, we have $\frac{4 m t^3}{n} \le \frac{2}{3} \le \frac{2}{3} t$ and $\frac{2 m t^4}{n} \le \frac{1}{3} t$, so $\mathbb{E}[|S'|] \ge t$. Therefore some $S' \subseteq V$ has $|S'| \ge t$ and all pairwise edge colors distinct. $\square$

---

## 4. Proof of Theorem 1 ($\mathbb{R}^3$ and $\mathbb{S}^3$)

We treat both $\mathbb{R}^3$ and $\mathbb{S}^3$ in a unified argument. Fix $\varepsilon \in (0, 1/100)$ and set $\varepsilon' := \varepsilon$. Let $C_0 = C_0(\varepsilon') \ge 1$ be the constant from Basit–Sheffer (2014), Theorem 1.2.

Let $P$ be an $n$-point set in $X \in \{\mathbb{R}^3, \mathbb{S}^3\}$.
- If $X = \mathbb{R}^3$, set $P_1 := P$ (so $n_1 := |P_1| = n$).
- If $X = \mathbb{S}^3$, partition $P$ into antipodal pairs $\{x, -x\}$ and singletons, and keep one point from each antipodal pair and all singletons to obtain an antipode-free subset $P_1 \subseteq P$ of size $n_1 := |P_1| \ge n/2$.

Assume $n_1 \ge N_1(\varepsilon')$ is sufficiently large (explicitly, $n_1 \ge \max(10, (4 C_0)^{11}, 4^{22})$ and large enough that $c_{\mathrm{Ch}} \, n_1^{1/66} / \log(2 n_1) \ge 1$; smaller $n$—namely $n < N_1(\varepsilon')$ for $\mathbb{R}^3$ and $n < 2 N_1(\varepsilon')$ for $\mathbb{S}^3$—are absorbed into the constant $c_\varepsilon > 0$ since every nonempty point set trivially has a distinct-distance subset of size $1$, i.e., $F_3(n) \ge 1$ and likewise on $\mathbb{S}^3$). Set
$$\ell := \left\lceil n_1^{\frac{4}{11}} \right\rceil, \qquad m_{\mathrm{bis}} := \left\lceil n_1^{\frac{13}{22}} \right\rceil.$$
Note that $2 \le \ell < n_1$, $\ell \le 2 n_1^{4/11}$, and $m_{\mathrm{bis}} \le 2 n_1^{13/22}$.

**Case 1 (1D degeneracy).**
- For $X = \mathbb{R}^3$: if some line $L \subset \mathbb{R}^3$ contains at least $\ell$ points of $P_1$, then Lemma 3.1(1) gives a distinct-distance subset of size $\ge c_1 \ell^{1/2} \ge c_1 n_1^{2/11}$.
- For $X = \mathbb{S}^3$: if some Euclidean circle $C \subset \mathbb{S}^3$ contains at least $\ell$ points of $P_1$, then Lemma 3.1(2) gives a distinct-distance subset of size $\ge \frac{c_1}{\sqrt{2}} \ell^{1/2} \ge \frac{c_1}{\sqrt{2}} n_1^{2/11}$.

**Case 2 (2D degeneracy).**
- For $X = \mathbb{R}^3$: if some plane $\Pi \subset \mathbb{R}^3$ contains at least $m_{\mathrm{bis}}$ points of $P_1$, then Charalambides (2013, Proposition 2.1) gives a distinct-distance subset of size $\ge c_{\mathrm{Ch}} m_{\mathrm{bis}}^{1/3} / \log m_{\mathrm{bis}} \ge c_{\mathrm{Ch}} n_1^{13/66} / \log(2 n_1) \ge n_1^{2/11}$.
- For $X = \mathbb{S}^3$: if some Euclidean 2-sphere $S^2 \subset \mathbb{S}^3$ contains at least $m_{\mathrm{bis}}$ points of $P_1$, then Charalambides (2013, Proposition 3.1) gives a distinct-distance subset of size $\ge c_{\mathrm{Ch}} m_{\mathrm{bis}}^{1/3} / \log m_{\mathrm{bis}} \ge n_1^{2/11}$.

**Case 3 (Non-degenerate regime).** Assume neither Case 1 nor Case 2 holds.

1. **Isosceles triples.** Let $\mathcal{T}$ be the family of 3-element subsets $\{x, y, z\} \subseteq P_1$ having at least two equal pairwise distances. For every unordered pair $\{y, z\} \in \binom{P_1}{2}$, any point $x \in P_1$ with $\|x - y\|_2 = \|x - z\|_2$ lies on the perpendicular bisector locus:
   - in $\mathbb{R}^3$, a plane;
   - in $\mathbb{S}^3$, $\{x \in \mathbb{S}^3 : \langle x, y - z \rangle = 0\}$, a great 2-sphere.
   By negation of Case 2, this locus contains fewer than $m_{\mathrm{bis}}$ points of $P_1$. Hence
   $$|\mathcal{T}| \le \binom{n_1}{2} m_{\mathrm{bis}} \le \frac{1}{2} n_1^2 \cdot 2 n_1^{\frac{13}{22}} = n_1^{\frac{57}{22}}.$$

2. **Distance multiplicity tail bound.** For each $r > 0$, let $m_r := |\{\{x, y\} \in \binom{P_1}{2} : \|x - y\|_2 = r\}|$, and for $t > 0$ let $M(t) := |\{r > 0 : m_r \ge t\}|$. We claim that for every $t \ge 2 C_0 n_1 \ell$,
   $$M(t) \le C_0^4 \frac{n_1^{6 + 4\varepsilon'} \ell}{t^4}.$$
   If $s := M(t) = 0$, this is trivial. Suppose $s \ge 1$, and let $R = \{r_1, \dots, r_s\}$ be the distances with $m_{r_j} \ge t$.
   - For $X = \mathbb{R}^3$: set $\tilde{P}_1 := P_1$ and $\Sigma := \{S(p, r_j) : p \in P_1,\; 1 \le j \le s\}$. All $N := n_1 s$ spheres are pairwise distinct (a sphere uniquely determines its center and positive radius). Any Euclidean circle $C \subset \mathbb{R}^3$ contained in $q$ spheres of $\Sigma$ forces their centers to lie on the axis line $L_C$ of $C$, and each center $p \in L_C$ determines a unique radius $r = \mathrm{dist}(p, C)$; hence the centers are distinct points of $P_1 \cap L_C$, giving $q \le |P_1 \cap L_C| < \ell$. Thus $\Sigma$ is $\ell$-non-degenerate.
   - For $X = \mathbb{S}^3$: choose $N_{\mathrm{pole}} \in \mathbb{S}^3$ and stereographic projection $\pi_{N_{\mathrm{pole}}} : \mathbb{S}^3 \setminus \{N_{\mathrm{pole}}\} \to \mathbb{R}^3$ as in Lemma 3.2. Set $\tilde{P}_1 := \pi_{N_{\mathrm{pole}}}(P_1)$ and $\Sigma := \tilde{\Sigma}_R$. By Lemma 3.2(3)–(4), $|\tilde{P}_1| = n_1$, $|\Sigma| = n_1 s$, and $\Sigma$ is $\ell$-non-degenerate.

   In both cases, $1 < \ell < n_1 \le n_1 s = |\Sigma|$, and every unordered pair $\{x, y\} \subset P_1$ at distance $r_j$ contributes exactly two distinct incidences $(\tilde{y}, \tilde{S}(x, r_j))$ and $(\tilde{x}, \tilde{S}(y, r_j))$, so $I(\tilde{P}_1, \Sigma) = \sum_{j=1}^s 2 m_{r_j} \ge 2 s t$. Applying Basit–Sheffer (2014), Theorem 1.2 gives
   $$2 s t \le I(\tilde{P}_1, \Sigma) \le C_0 \left( n_1^{\frac{3}{4} + \varepsilon'} (n_1 s)^{\frac{3}{4}} \ell^{\frac{1}{4}} + n_1 s + n_1 \ell \right) = C_0 \left( n_1^{\frac{3}{2} + \varepsilon'} s^{\frac{3}{4}} \ell^{\frac{1}{4}} + n_1 s + n_1 \ell \right).$$
   Since $t \ge 2 C_0 n_1 \ell$, $\ell \ge 2$, and $s \ge 1$, we have $C_0 n_1 s \le \frac{1}{2} s t$ and $C_0 n_1 \ell \le \frac{1}{2} t \le \frac{1}{2} s t$. Subtracting both terms yields
   $$s t \le C_0 n_1^{\frac{3}{2} + \varepsilon'} s^{\frac{3}{4}} \ell^{\frac{1}{4}} \implies s = M(t) \le C_0^4 \frac{n_1^{6 + 4\varepsilon'} \ell}{t^4},$$
   proving the claim.

3. **Quadruple distance energy bound.** Let $\mathcal{Q}_4$ be the family of 4-element subsets of $P_1$ admitting a partition into two disjoint pairs of equal distance; then $|\mathcal{Q}_4| \le \sum_{r > 0} \binom{m_r}{2} \le \frac{1}{2} \sum_{r > 0} m_r^2$. Set
   $$T_* := n_1^{\frac{4 + 4\varepsilon'}{3}} \ell^{\frac{1}{3}}.$$
   Because $\ell \le 2 n_1^{4/11}$ and $n_1 \ge (4 C_0)^{11}$,
   $$\frac{T_*}{2 C_0 n_1 \ell} \ge \frac{n_1^{1/3}}{2 C_0 \cdot 2^{2/3} n_1^{8/33}} = \frac{n_1^{1/11}}{2^{5/3} C_0} \ge 1,$$
   so $T_* \ge 2 C_0 n_1 \ell$. Splitting $\sum_{r > 0} m_r^2$ at $T_*$ and summing dyadically above $T_*$:
   $$\sum_{r > 0} m_r^2 = \sum_{m_r < T_*} m_r^2 + \sum_{j=0}^\infty \sum_{2^j T_* \le m_r < 2^{j+1} T_*} m_r^2 \le T_* \binom{n_1}{2} + \sum_{j=0}^\infty (2^{j+1} T_*)^2 M(2^j T_*)$$
   $$\le \frac{1}{2} T_* n_1^2 + 4 C_0^4 \frac{n_1^{6 + 4\varepsilon'} \ell}{T_*^2} \sum_{j=0}^\infty 4^{-j} = \left(\frac{1}{2} + \frac{16}{3} C_0^4\right) n_1^{\frac{10}{3} + \frac{4}{3}\varepsilon'} \ell^{\frac{1}{3}}.$$
   Since $\ell^{1/3} \le 2^{1/3} n_1^{4/33}$ and $\frac{10}{3} + \frac{4}{33} = \frac{38}{11}$, we obtain
   $$|\mathcal{Q}_4| \le C_1 \, n_1^{\frac{38}{11} + \frac{4}{3}\varepsilon'}, \qquad C_1 := 2^{-\frac{2}{3}}\left(\frac{1}{2} + \frac{16}{3} C_0^4\right) \ge 1.$$

4. **Probabilistic deletion.** Sample $S \subseteq P_1$ by including each point independently with probability
   $$p := (4 C_1)^{-\frac{1}{3}} n_1^{-\frac{9}{11} - \frac{4}{9}\varepsilon'} \in (0, 1).$$
   Delete one point from each triple $e \in \mathcal{T}$ with $e \subseteq S$ and one point from each quadruple $f \in \mathcal{Q}_4$ with $f \subseteq S$. The remaining subset $S' \subseteq S$ contains no two distinct unordered pairs of equal distance (any two intersecting pairs form a triple in $\mathcal{T}$; any two disjoint pairs form a quadruple in $\mathcal{Q}_4$). Moreover:
   - $p n_1 = (4 C_1)^{-1/3} n_1^{\frac{2}{11} - \frac{4}{9}\varepsilon'}$;
   - $p^4 |\mathcal{Q}_4| \le (4 C_1)^{-4/3} C_1 n_1^{\frac{2}{11} - \frac{4}{9}\varepsilon'} = \frac{1}{4} p n_1$;
   - $p^3 |\mathcal{T}| \le (4 C_1)^{-1} n_1^{\frac{3}{22} - \frac{4}{3}\varepsilon'} \le \frac{1}{4} p n_1$, because $4 (4 C_1)^{-2/3} n_1^{-\frac{1}{22} - \frac{8}{9}\varepsilon'} \le 4 n_1^{-1/22} \le 1$ for $n_1 \ge 4^{22}$.

   Therefore $\mathbb{E}[|S'|] \ge p n_1 - \frac{1}{4} p n_1 - \frac{1}{4} p n_1 = \frac{1}{2} (4 C_1)^{-1/3} n_1^{\frac{2}{11} - \frac{4}{9}\varepsilon'}$. Since $n_1 \ge n/2$ and $\frac{4}{9}\varepsilon' < \varepsilon$, there exists a distinct-distance subset $S' \subseteq P$ of size at least $c_\varepsilon n^{\frac{2}{11} - \varepsilon}$. Inverting the $\mathbb{S}^3$ bound immediately yields $s_3(t) \le C_\varepsilon t^{\frac{11}{2} + \varepsilon}$ for every $\varepsilon > 0$. $\square$

---

## 5. Proof of Theorem 2 (All Dimensions $d \ge 3$)

We prove by induction on $k \ge 3$ that for every $\varepsilon > 0$, there exists $C_{k,\varepsilon} > 0$ such that
$$s_k(t) \le C_{k,\varepsilon} \, t^{3k - \frac{7}{2} + \varepsilon} \qquad \text{for all } t \ge 1.$$
The base case $k = 3$ is Theorem 1(2).

For the inductive step ($k \ge 4$): let $t \ge 2$ (for $t = 1$, $s_k(1) = 1$) and let $P \subset \mathbb{S}^k$ be any set of $n := 6 s_{k-1}(t) t^3$ points. Color each edge $\{x, y\} \in \binom{P}{2}$ by the distance $\|x - y\|_2$.
- If some vertex $x \in P$ is incident to at least $s_{k-1}(t)$ edges of the same color $r > 0$, then necessarily $r < 2$ (since at distance $2$ only $-x$ lies on $\mathbb{S}^k$, giving at most $1 < 2 \le s_{k-1}(t)$ neighbor). Thus $\{y \in \mathbb{S}^k : \|y - x\|_2 = r\} = \mathbb{S}^k \cap \{y : \langle y, x \rangle = 1 - r^2/2\}$ is a Euclidean $(k-1)$-sphere of radius $\sqrt{1 - (1 - r^2/2)^2} > 0$, homothetic to $\mathbb{S}^{k-1}$. By definition of $s_{k-1}(t)$, these neighbors contain $t$ points with all pairwise distances distinct.
- Otherwise, every vertex has at most $m := s_{k-1}(t) - 1 \le s_{k-1}(t)$ incident edges of any single color. By Lemma 3.3, $P$ contains a rainbow $K_t$, i.e., $t$ points with all pairwise distances distinct.

Hence $s_k(t) \le 6 s_{k-1}(t) t^3$, so by the induction hypothesis $s_k(t) \le 6 C_{k-1,\varepsilon} t^{3(k-1) - \frac{7}{2} + \varepsilon + 3} = C_{k,\varepsilon} t^{3k - \frac{7}{2} + \varepsilon}$.

Similarly, for any $d \ge 4$ and $t \ge 2$, let $P \subset \mathbb{R}^d$ have $n := 6 s_{d-1}(t) t^3$ points. If some $x \in P$ has at least $s_{d-1}(t)$ points of $P$ at some fixed distance $r > 0$, those points lie on the Euclidean $(d-1)$-sphere $S(x, r)$ (homothetic to $\mathbb{S}^{d-1}$) and therefore contain $t$ points with all pairwise distances distinct. Otherwise Lemma 3.3 gives a rainbow $K_t$. Hence
$$H_d(t) \le 6 s_{d-1}(t) t^3 \le 6 C_{d-1,\varepsilon} \, t^{3d - \frac{7}{2} + \varepsilon} \qquad (d \ge 4).$$
(For $d = 3$, $H_3(t) \le C_{3,\varepsilon} t^{\frac{11}{2} + \varepsilon}$ already follows from Theorem 1(1).)

Finally, given $d \ge 3$ and any $\delta \in (0, \frac{2}{6d - 7})$, choose $\varepsilon > 0$ small enough that $\frac{1}{3d - 7/2 + \varepsilon} \ge \frac{2}{6d - 7} - \delta$. For $n \ge C_{d,\varepsilon}$, setting $t := \lfloor (n / C_{d,\varepsilon})^{\frac{1}{3d - 7/2 + \varepsilon}} \rfloor \ge 1$ gives $H_d(t) \le C_{d,\varepsilon} t^{3d - 7/2 + \varepsilon} \le n$, hence
$$F_d(n) \ge t \ge c_{d,\delta} \, n^{\frac{2}{6d - 7} - \delta}.$$
(Remark: replacing Lemma 3.3 by Alon–Jiang–Miller–Pritikin (2003), $g_2(m, t) = O(m t^3 / \log t)$, yields an additional factor $(\log t)^{3 - d}$ in $H_d(t)$, which is absorbed into $t^\varepsilon$.) $\square$
