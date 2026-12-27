# Erdős #1085: Exact Linear Term and $O_p(n^{2/3})$ Reduction Error in Odd Dimensions $d = 2p + 1 \ge 7$

**Date (UTC):** 2026-12-27  
**Problem:** Erdős #1085 (unit distances in $\mathbb{R}^d$, $f_d(n)$).

---

## 1. Statement and Notation

For integers $d \ge 1$ and $n \ge 0$, let $f_d(n)$ denote the maximum number of unordered pairs of points at Euclidean distance $1$ in an $n$-point subset of $\mathbb{R}^d$ (equivalently, the minimal integer such that every $n$-point subset of $\mathbb{R}^d$ determines at most $f_d(n)$ unit-distance pairs).

For $m \ge 0$, define
$$f_{S^2}(m) := \max\bigl\{ u(S) : S \subset \mathbb{S}^2(1/\sqrt{2}) \subset \mathbb{R}^3,\ |S| = m \bigr\},$$
where $u(S)$ counts the unordered pairs of points of $S$ at Euclidean distance $1$. Since for $x, y \in \mathbb{S}^2(1/\sqrt{2})$,
$$|x - y|^2 = |x|^2 + |y|^2 - 2\langle x, y \rangle = 1 - 2\langle x, y \rangle,$$
we have $|x - y| = 1 \iff \langle x, y \rangle = 0$; hence $f_{S^2}(m)$ is equally the maximum number of orthogonal pairs among $m$ distinct points on the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. We use the convention $f_{S^2}(0) = 0$.

For a circle $C(1/\sqrt{2})$ of radius $1/\sqrt{2}$ and $k \ge 0$ points on it, define
$$h(k) := \max\bigl\{ u(T) : T \subset C(1/\sqrt{2}),\ |T| = k \bigr\}.$$
By Lemma 7(a) of Swanepoel (2009), recalled below,
$$h(0) = 0, \qquad h(k) = k \quad (4 \mid k), \qquad h(k) = k - 1 \quad (k \ge 1,\ 4 \nmid k). \tag{1}$$

---

## 2. Main Theorem

**Theorem 1 (Exact reduction with linear term and $O_p(n^{2/3})$ error).**  
*For every odd integer $d = 2p + 1 \ge 7$ (i.e., $p \ge 3$), there exist constants $N(d) \in \mathbb{N}$ and $C(d) > 0$ such that, for all $n \ge N(d)$,*
$$\boxed{\displaystyle
f_d(n) = \frac{p-1}{2p}\,n^2 + \frac{p-1}{p}\,n + f_{S^2}\!\left(\left\lfloor \frac{n}{p} \right\rfloor\right) + R_d(n), \qquad |R_d(n)| \le C(d)\,n^{2/3}.
} \tag{2}$$
*Equivalently, writing $t_p(n) = \frac{p-1}{2p}n^2 + O_p(1)$ for the edge count of the balanced $p$-partite Turán graph on $n$ vertices,*
$$f_d(n) = t_p(n) + \frac{p-1}{p}\,n + f_{S^2}\!\left(\left\lfloor \frac{n}{p} \right\rfloor\right) + O_p(n^{2/3}).$$

**Remark 1 (Scope and contrast with prior notes).**  
The public unrefereed repository `Photon817/odd-dimension-unit-distance` (GitHub, 2026-12-02) states two related formulas: (i) an exact reduction (Theorem E, eq. (18.11))
$$U(m) = t_p(n) - \frac{p}{2(p-1)}\left(m - \frac{n}{p}\right)^2 + f_{S^2}(m) + O(n), \qquad u_d(n) = t_p(n) + f(n/p) + O(n),$$
which absorbs the linear term $\frac{p-1}{p}n$ into $O(n)$ and gives only an $O(n)$ error; and (ii) a one-sided lower bound (18.13), $u_d(n) \ge t_p(n) + \frac{c_{S^2}}{p^{4/3}}n^{4/3} - O(n^{2/3})$, where $O(n^{2/3})$ appears as a lower-bound optimization loss using a lower bound on $f_{S^2}$. Theorem 1 refines Swanepoel's reduction by: (a) identifying the exact linear coefficient $\frac{p-1}{p}$ in a **two-sided equality** for all $n \ge N(d)$; (b) sharpening the two-sided reduction error against $f_{S^2}(\lfloor n/p \rfloor)$ from $O(n)$ to $O_p(n^{2/3})$; and (c) requiring no numerical constant for $f_{S^2}(m)/m^{4/3}$ beyond the classical order bound $f_{S^2}(m) = O(m^{4/3})$. This is a modest, clean structural refinement of Swanepoel's reduction.

**Remark 2 ($d = 5$).**  
For $d = 5$ ($p = 2$), strong Lenz decompositions leave the radii $r_1^2 + r_2^2 = 1$ free, so the reduction involves the free-radius spherical function $g(m)$ (Swanepoel 2009, §1.1 and §5.4). Theorem 1 applies specifically to $d = 2p + 1 \ge 7$, where Swanepoel proves that all radii are forced to be $1/\sqrt{2}$. No new claim is made for $d = 2, 3, 4, 5$.

---

## 3. Classical Peer-Reviewed Inputs

The proof relies solely on the following published, peer-reviewed results:

**(A) Swanepoel (2009), Theorem 1, definitions pp. 2–3, and §5.3 (Proposition 14).**  
K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput. Geom. **41** (2009), 1–27; arXiv:0707.0213. For every $d \ge 4$ there exists $N(d)$ such that every extremal $n$-point set for $f_d(n)$ with $n \ge N(d)$ is a Lenz configuration. For odd $d = 2p + 1 \ge 7$, Swanepoel proves that every extremal set is a weak Lenz configuration (§7, Theorem 1) and that every unit-distance-extremal weak Lenz configuration is strong (Proposition 14, §5.3). Thus, for all $n \ge N(d)$, every extremal set is a translate of a finite subset of
$$\Sigma \cup C_1 \cup \cdots \cup C_{p-1},$$
inside an orthogonal decomposition $\mathbb{R}^d = V_0 \oplus V_1 \oplus \cdots \oplus V_p$ ($\dim V_0 = 1$, $\dim V_i = 2$ for $1 \le i \le p$), where $\Sigma$ is the 2-sphere in $V_0 \oplus V_1$ centered at the origin of radius $1/\sqrt{2}$, and each $C_i$ is the circle in $V_{i+1}$ centered at the origin of radius $1/\sqrt{2}$. The subspaces $V_0 \oplus V_1, V_2, \dots, V_p$ are pairwise orthogonal and all radii equal $1/\sqrt{2}$; in particular, every point in one component is at distance $1$ from every point in every other component.

**(B) Swanepoel (2009), Lemma 7(a).**  
For $k$ points on a circle of radius $1/\sqrt{2}$, equation (1) holds, with equality realized for every $k \ge 0$ by $\lfloor k/4 \rfloor$ inscribed squares plus $r := k \bmod 4$ consecutive vertices of an additional inscribed square (when $r > 0$).

**(C) Classical upper bound $f_{S^2}(m) = O(m^{4/3})$.**  
Clarkson–Edelsbrunner–Guibas–Sharir–Welzl, *Combinatorial complexity bounds for arrangements of curves and surfaces*, Discrete Comput. Geom. **5** (1990), 99–160 (cited as Lemma 7(d) in Swanepoel 2009); also immediate from the Szemerédi–Trotter (1983) point-line incidence bound via the polarity $x \mapsto x^\perp$ in $\mathbb{RP}^2$. There exists an absolute constant $C_0 \ge 1$ such that
$$f_{S^2}(m) \le C_0\,m^{4/3} \qquad (m \ge 1). \tag{3}$$

---

## 4. Auxiliary Lemmas

### Lemma 1 (Exact Lenz optimization)

*Let $p \ge 3$ and $q := p - 1 \ge 2$. For all $n \ge N(d)$,*
$$f_{2p+1}(n) = \max_{\substack{m, k_1, \dots, k_q \ge 0 \\ m + k_1 + \cdots + k_q = n}} \left[\, m \sum_{i=1}^q k_i + \sum_{1 \le i < j \le q} k_i k_j + f_{S^2}(m) + \sum_{i=1}^q h(k_i) \,\right]. \tag{4}$$
*Equivalently, setting $N := n - m$,*
$$f_{2p+1}(n) = \max_{0 \le m \le n} \left\{ f_{S^2}(m) + mN + \max_{\substack{k_1, \dots, k_q \ge 0 \\ k_1 + \cdots + k_q = N}} \left[\, \frac{N^2 - \sum_{i=1}^q k_i^2}{2} + \sum_{i=1}^q h(k_i) \,\right] \right\}. \tag{5}$$

*Proof.* By (A), every extremal configuration for $n \ge N(d)$ is a strong Lenz configuration, partitioning its $n$ points into $m$ points on $\Sigma$ and $k_i$ points on each $C_i$ ($1 \le i \le q$). Every pair across distinct components is at distance $1$, contributing $m\sum k_i + \sum_{i<j} k_i k_j = mN + \frac{1}{2}(N^2 - \sum k_i^2)$ unit pairs. Pairs internal to $\Sigma$ number at most $f_{S^2}(m)$, and pairs internal to $C_i$ number at most $h(k_i)$ by (B). This proves $\le$. Conversely, for any choice of $m, k_1, \dots, k_q \ge 0$ summing to $n$, one may place $m$ points on $\Sigma$ achieving $f_{S^2}(m)$ internal unit pairs and $k_i$ points on each $C_i$ achieving $h(k_i)$ internal unit pairs; orthogonality and radius $1/\sqrt{2}$ guarantee all cross-pairs have distance $1$, yielding an admissible $n$-point configuration achieving the bracketed sum. $\square$

### Lemma 2 (Optimal distribution across the $q = p - 1$ circles)

*For every $q \ge 2$ and $N \ge 0$,*
$$H_q(N) := \max_{\substack{k_1, \dots, k_q \ge 0 \\ k_1 + \cdots + k_q = N}} \left[\, \frac{N^2 - \sum_{i=1}^q k_i^2}{2} + \sum_{i=1}^q h(k_i) \,\right] = \frac{q-1}{2q}N^2 + N + O_q(1). \tag{6}$$
*More precisely, the error $H_q(N) - \bigl(\frac{q-1}{2q}N^2 + N\bigr)$ lies in $\bigl[-\frac{9}{8}q,\ 0\bigr]$.*

*Proof.* By (1), write $h(k) = k - \varepsilon(k)$ with $\varepsilon(0) = 0$ and $\varepsilon(k) \in \{0, 1\}$ for $k \ge 1$. Then $\sum_{i=1}^q h(k_i) = N - \sum_{i=1}^q \varepsilon(k_i)$ with $\sum_{i=1}^q \varepsilon(k_i) \ge 0$. By Cauchy–Schwarz, $\sum_{i=1}^q k_i^2 \ge N^2 / q$, whence
$$\frac{N^2 - \sum_{i=1}^q k_i^2}{2} + \sum_{i=1}^q h(k_i) = \frac{q-1}{2q}N^2 + N - \frac{1}{2}\left(\sum_{i=1}^q k_i^2 - \frac{N^2}{q}\right) - \sum_{i=1}^q \varepsilon(k_i) \le \frac{q-1}{2q}N^2 + N.$$
For the lower bound, write $N = qa + r$ ($0 \le r < q$) and choose the balanced partition with $r$ parts equal to $a + 1$ and $q - r$ parts equal to $a$. Direct computation gives
$$\sum_{i=1}^q k_i^2 - \frac{N^2}{q} = \sum_{i=1}^q \left(k_i - \frac{N}{q}\right)^2 = \frac{r(q-r)}{q} \le \frac{q}{4}, \qquad \sum_{i=1}^q \varepsilon(k_i) \le q.$$
Substituting yields $H_q(N) \ge \frac{q-1}{2q}N^2 + N - \frac{q}{8} - q = \frac{q-1}{2q}N^2 + N - \frac{9}{8}q$, proving (6). $\square$

### Lemma 3 (Discrete smoothness of $f_{S^2}$)

*There exists an absolute constant $C_L > 0$ such that*
$$0 \le f_{S^2}(m+1) - f_{S^2}(m) \le C_L\,m^{1/3} \qquad (m \ge 1). \tag{7}$$

*Proof.* Monotonicity $f_{S^2}(m+1) \ge f_{S^2}(m)$ is immediate by adding an arbitrary unused point on $\mathbb{S}^2(1/\sqrt{2})$. For the upper bound, let $S \subset \mathbb{S}^2(1/\sqrt{2})$ have $|S| = m+1$ and $e = f_{S^2}(m+1)$ unit pairs. The unit-distance graph on $S$ has $m+1$ vertices and degree sum $2e$, so some vertex $x \in S$ has degree $d(x) \le \frac{2e}{m+1}$. Removing $x$ leaves $m$ points with $e - d(x) \le f_{S^2}(m)$ unit pairs. By (3), $e \le C_0 (m+1)^{4/3}$, so for $m \ge 1$ (using $m+1 \le 2m$),
$$f_{S^2}(m+1) - f_{S^2}(m) \le d(x) \le \frac{2 C_0 (m+1)^{4/3}}{m+1} = 2 C_0 (m+1)^{1/3} \le 2^{4/3} C_0\, m^{1/3}.$$
This establishes (7) with $C_L = 2^{4/3} C_0$. $\square$

### Lemma 4 (Local quadratic maximization)

*Let $p \ge 3$, $c_p := \frac{p}{2(p-1)}$, $n \ge 1$, $n_0 := n/p$, and $m_0 \in \mathbb{Z}$ with $|m_0 - n_0| \le 1$ (in particular $m_0 = \lfloor n/p \rfloor$). Then for all sufficiently large $n$ (depending only on $p$ and $C_0$),*
$$\max_{0 \le m \le n} \Bigl[ f_{S^2}(m) - c_p(m - n_0)^2 - (m - n_0) \Bigr] = f_{S^2}(m_0) + O_p(n_0^{2/3}). \tag{8}$$

*Proof.* For the lower bound, evaluating at $m = m_0$ gives $f_{S^2}(m_0) - c_p(m_0 - n_0)^2 - (m_0 - n_0) = f_{S^2}(m_0) + O_p(1)$, since $|m_0 - n_0| \le 1$.

For the upper bound, set $x := m - n_0$ and $\Delta := |m - n_0|$. Consider two cases for $n_0$ large:

*Case 1: $\Delta \ge n_0 / 2$.* Since $m \le n = p n_0$, inequality (3) gives $f_{S^2}(m) \le C_0 p^{4/3} n_0^{4/3}$. Meanwhile $c_p(m - n_0)^2 \ge \frac{c_p}{4} n_0^2$, and $m \ge 0 \implies -(m - n_0) \le n_0$. Choosing $n_0 \ge \max\bigl\{(8 C_0 p^{4/3} / c_p)^3,\ 8/c_p\bigr\}$ ensures $C_0 p^{4/3} n_0^{4/3} \le \frac{c_p}{8} n_0^2$ and $n_0 \le \frac{c_p}{8} n_0^2$, whence
$$f_{S^2}(m) - c_p(m - n_0)^2 - (m - n_0) \le \frac{c_p}{8} n_0^2 - \frac{c_p}{4} n_0^2 + \frac{c_p}{8} n_0^2 = 0 \le f_{S^2}(m_0).$$

*Case 2: $\Delta < n_0 / 2$.* Then $m < \frac{3}{2} n_0$ and $m_0 \ge n_0 - 1$.
- If $m \le m_0$, monotonicity gives $f_{S^2}(m) \le f_{S^2}(m_0)$, and completing the square gives $-c_p x^2 - x \le \frac{1}{4 c_p} = O_p(1)$.
- If $m > m_0$, telescoping (7) from $m_0$ to $m - 1$ (noting $m - 1 \le \frac{3}{2} n_0 \le 2 n_0$ for $n_0 \ge 1$) yields
$$f_{S^2}(m) - f_{S^2}(m_0) \le C_L \sum_{j = m_0}^{m - 1} j^{1/3} \le C_L (m - m_0)(2 n_0)^{1/3}.$$
Since $m - m_0 = (m - n_0) + (n_0 - m_0) \le |x| + 1$, we obtain
$$f_{S^2}(m) - c_p x^2 - x - f_{S^2}(m_0) \le C_L(2 n_0)^{1/3}(|x| + 1) + |x| - c_p x^2 = C_L(2 n_0)^{1/3} + A|x| - c_p |x|^2,$$
where $A := C_L(2 n_0)^{1/3} + 1$. Using $-c_p y^2 + A y \le \frac{A^2}{4 c_p}$ for all $y \ge 0$, the right-hand side is bounded by $C_L(2 n_0)^{1/3} + \frac{A^2}{4 c_p} = O_p(n_0^{2/3})$.

Combining both cases establishes (8). $\square$

---

## 5. Proof of Theorem 1

Let $d = 2p + 1 \ge 7$ ($p \ge 3$), $n \ge N(d)$ sufficiently large, $N := n - m$, and $q := p - 1$. By Lemmas 1 and 2,
$$f_d(n) = \max_{0 \le m \le n} \left\{ f_{S^2}(m) + m(n - m) + \frac{p-2}{2(p-1)}(n - m)^2 + (n - m) + O_p(1) \right\}.$$
Using the exact algebraic identity (valid for all $p \ge 2$ and all $m, n$)
$$m(n - m) + \frac{p-2}{2(p-1)}(n - m)^2 = \frac{p-1}{2p} n^2 - \frac{p}{2(p-1)}\left(m - \frac{n}{p}\right)^2$$
together with $n - m = \frac{p-1}{p} n - \left(m - \frac{n}{p}\right)$, we rewrite
$$f_d(n) = \frac{p-1}{2p} n^2 + \frac{p-1}{p} n + \max_{0 \le m \le n} \left\{ f_{S^2}(m) - \frac{p}{2(p-1)}\left(m - \frac{n}{p}\right)^2 - \left(m - \frac{n}{p}\right) \right\} + O_p(1).$$
Applying Lemma 4 with $c_p = \frac{p}{2(p-1)}$, $n_0 = n/p$, and $m_0 = \lfloor n/p \rfloor$, and noting $n_0^{2/3} = p^{-2/3} n^{2/3}$, we obtain
$$f_d(n) = \frac{p-1}{2p} n^2 + \frac{p-1}{p} n + f_{S^2}\!\left(\left\lfloor \frac{n}{p} \right\rfloor\right) + O_p(n^{2/3}),$$
which is (2) for a constant $C(d) > 0$ depending only on $d$ (and $C_0$). $\square$

---

## 6. References

1. K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput. Geom. **41** (2009), 1–27; arXiv:0707.0213.
2. K. Clarkson, H. Edelsbrunner, L. Guibas, M. Sharir, E. Welzl, *Combinatorial complexity bounds for arrangements of curves and surfaces*, Discrete Comput. Geom. **5** (1990), 99–160.
3. P. Erdős, J. Pach, *Variations on the theme of repeated distances*, Combinatorica **10** (1990), 261–269.
4. P. Erdős, D. Hickerson, J. Pach, *A problem of Leo Moser about repeated distances on the sphere*, Amer. Math. Monthly **96** (1989), 569–575.
5. T. F. Bloom (ed.), Erdős Problem #1085, https://erdosproblems.com/1085.
6. `Photon817/odd-dimension-unit-distance`, GitHub (2026-12-02), unrefereed preprint (cited for novelty contrast only; none of its numerical constants are used in the proof).
