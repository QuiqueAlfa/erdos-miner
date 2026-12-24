# Complete Proofs — Erdős Problem #668 ($n = 27, 28, 29, 30$)

Let $H = K_3 \square K_3 \square K_3$ (vertices are length-3 words over $\{0,1,2\}$; edges change one coordinate). A *realization* of a graph $G$ is an injective map $V(G) \to \mathbb{R}^2$ mapping every edge to a unit-distance pair (*contact*). We identify point sets up to Euclidean isometries (including reflections), forgetting vertex labels.

---

## Theorem 1 — Two Connected Components of $H$ and Exact 4-Contact Extensions

**Statement.**
1. Every injective unit-distance realization of $H$ in $\mathbb{R}^2$ has **exactly 81** unit distances.
2. The space of unlabeled congruence classes of realizations of $H$ (with the standard Hausdorff/matching quotient topology) is homeomorphic to
   $$
   \mathcal{M}_H = \{(a,b,c) \in \mathbb{R}^3 : 0 < a \le b \le c,\ a+b+c = 120^\circ,\ c \ne 60^\circ\},
   $$
   which has **exactly two connected components** ($c < 60^\circ$ and $c > 60^\circ$).
3. Every exterior point $P \notin X$ has **at most 4** contacts with any realization $X$ of $H$.
4. In **each** of the two components of $\mathcal{M}_H$, there is **exactly one congruence class** $X_\sigma$ ($\sigma \in \{+1,-1\}$) admitting an exterior point with 4 contacts. Each $X_\sigma$ has **exactly 3** such exterior points, forming a single orbit under $120^\circ$ rotation around the centroid of $X_\sigma$ and pairwise non-adjacent.
5. Consequently, among 28-point sets containing a realization of $H$, the maximum number of contacts is **85**, attained by **exactly two congruence classes** (one per component). Conditioned on $u(27)=81$, the two components of $\mathcal{M}_H$ are connected components of the full space of 27-point maximizers and $C(27) = \mathfrak{c}$ (since there are only $\mathfrak{c}$ finite subsets of $\mathbb{R}^2$). Conditioned on $u(28)=85$, we obtain $C(28) \ge 2$ from $H$-extensions alone.

### Proof

#### 1.1 Parameterization and Topology
In any unit 4-cycle on four distinct points in $\mathbb{R}^2$, opposite vertices have equal sums (the two intersections of two unit circles are symmetric about the midpoint of their centers). Applying this to every $K_2 \square K_2$ square in $H$ shows that the displacement caused by changing one coordinate is independent of the other two coordinates. Integrating from $(0,0,0)$, every realization is a Minkowski sum $T_1 + T_2 + T_3$ of three unit equilateral triangles.

Orient each triangle $T_k$ by the angle $\alpha_k \bmod 120^\circ$ of a vector from a vertex to its center. The six nonzero differences within $T_k$ are the six unit vectors at $60^\circ$ intervals starting from $\alpha_k + 30^\circ$. Two orientations equal modulo $60^\circ$ produce opposite unit vectors in two factors, causing a collision and violating injectivity. Conversely, if no two orientations agree modulo $60^\circ$:
- No collision changes two letters (would require equal unit vectors, hence equal orientations mod $60^\circ$).
- No collision changes three letters (three unit vectors summing to $0$ must lie at $120^\circ$ intervals, forcing equal orientations mod $60^\circ$).
- No extra unit distance changes two letters (two unit vectors summing to a unit vector form $120^\circ$, forbidden).
- No extra unit distance changes three letters (four unit vectors $d_1 + d_2 + d_3 - u = 0$ must pair into opposite pairs, since any two non-opposite unit vectors are the unique unordered pair of unit vectors with their sum; hence two of $d_1,d_2,d_3$ would cancel, forbidden).

Thus every admissible realization is injective and has exactly $3 \cdot 9 \cdot 3 = 81$ unit distances.

Because two neighbors of a vertex in different coordinates are non-adjacent, the only unit triangles in $H$ are the coordinate triangles. Therefore the unordered triple of orientations $\{\alpha_1, \alpha_2, \alpha_3\} \subset \mathbb{R}/120^\circ\mathbb{Z}$ is uniquely recovered from the unlabeled point set. Up to global rotation and reflection (which generate the full symmetric group $S_3$ on the three circular gaps $a \le b \le c$ with $a+b+c=120^\circ$), the congruence class is uniquely determined by $(a,b,c)$. Two orientations agreeing mod $60^\circ$ means a gap equals $60^\circ$ (or two gaps sum to $60^\circ$, which forces the third gap to be $60^\circ$); since $a \le b \le c$ and $a+b+c=120^\circ$, this occurs if and only if $c = 60^\circ$.

For continuity, in a sufficiently small neighborhood of a realization $X$, all non-contacts remain non-contacts; because the total contact count is identically $81$, every unit triangle persists continuously, so the sorted gaps $(a,b,c)$ vary continuously (even at ties). Conversely, sending $(a,b,c)$ to centered triangles at orientations $0, a, a+b$ gives a continuous inverse. The regions $c < 60^\circ$ and $c > 60^\circ$ are nonempty, disjoint, convex, and relatively open in $\mathcal{M}_H$, so $\mathcal{M}_H$ has exactly two connected components. Under $u(27)=81$, the same local persistence of non-contacts forces the contact graph to stay isomorphic to $H$ in a neighborhood, so both regions are also connected components of the full space of 27-point maximizers.

#### 1.2 Four Contacts Force Two Coordinate Pairs
Two vertices of $H$ at Hamming distance 2 already share two distinct common neighbors in $H$ (changing one coordinate or the other), exhausting both intersections of their unit circles. Hence any two neighbors in $H$ of an exterior point $P$ must lie at Hamming distance 1 or 3. Moreover, $P$ cannot be adjacent to all 3 vertices of one coordinate triangle (its circumradius is $1/\sqrt{3} \ne 1$).

If $P$ has at least 4 neighbors in $H$, by pigeonhole two share a coordinate and thus lie at Hamming distance 1; relabeling, let them be $(1,0,0)$ and $(2,0,0)$. Any other neighbor of $P$ cannot lie on their coordinate line and cannot lie at Hamming distance 1 from either (else it would have Hamming distance 2 from the other), so it must lie at Hamming distance 3 from both, i.e., $(0,j,k)$ with $j,k \in \{1,2\}$. Among $\{1,2\}^2$, any pairwise-distance-1 set has size at most 2. Thus $P$ has **at most 4** neighbors, and equality forces the two remaining neighbors (up to swapping coordinates 2 and 3 and relabeling) to be $(0,1,1)$ and $(0,2,1)$.

#### 1.3 Uniqueness in Each Component
Translating each triangle so symbol $0$ sits at the origin and applying a rigid motion, write
$$
D = \left\{0, \frac{\sqrt{3}+i}{2}, \frac{\sqrt{3}-i}{2}\right\}, \qquad
X = D + vD + t\{0, 1, e^{\sigma i\pi/3}\}, \qquad |v|=|t|=1,\ \sigma \in \{+1,-1\}.
$$
The unit circles around $(1,0,0)$ and $(2,0,0)$ intersect at $(0,0,0) = 0$ and $\sqrt{3}$. Those around $(0,1,1)$ and $(0,2,1)$ intersect at $(0,0,1) = t$ and $t + \sqrt{3}v$. Since $0, t \in X$ while $P \notin X$, we must have
$$
P = \sqrt{3} = t + \sqrt{3}v.
$$
Taking $|1-v| = 1/\sqrt{3}$ gives $\Re v = 5/6$. Reflecting across the real axis if needed fixes $v = (5 + i\sqrt{11})/6$. Let $\theta = \arg v \in (0^\circ, 60^\circ)$; since $\cos(3\theta) = 4(5/6)^3 - 3(5/6) = -5/27$, we have $30^\circ < \theta < 40^\circ$ ($\theta \approx 33.56^\circ$). From $t = \sqrt{3}(1-v) = -2i\sqrt{3}\sin(\theta/2)e^{i\theta/2}$ we get $\arg t = \theta/2 - 90^\circ$. Thus the three triangle orientations modulo $120^\circ$ are
$$
0,\qquad \theta,\qquad \frac{\theta}{2} - 90^\circ + \sigma \cdot 30^\circ \pmod{120^\circ}.
$$
- For $\sigma = +1$: the gaps are $(\theta,\ 60^\circ-\theta/2,\ 60^\circ-\theta/2) \approx (33.56^\circ, 43.22^\circ, 43.22^\circ)$, lying in $c < 60^\circ$.
- For $\sigma = -1$: the gaps are $(\theta/2,\ \theta/2,\ 120^\circ-\theta) \approx (16.78^\circ, 16.78^\circ, 86.44^\circ)$, lying in $c > 60^\circ$.

Both triples are admissible ($c \ne 60^\circ$). Moreover $P \notin X$, because two adjacent vertices of $H$ share only one common neighbor inside $H$ (the third vertex of their coordinate triangle), which is already $(0,0,0)$. Hence both $X_+$ and $X_-$ exist, belong to distinct components, and are unique in their components.

#### 1.4 Exactly Three Exterior 4-Contact Points, Pairwise Non-Adjacent
For any 4-contact point of $X_\sigma$, the two factors supplying the two pairs of neighbors must have orientations differing by $\pm\theta \pmod{120^\circ}$. Because $30^\circ < \theta < 40^\circ$, none of $60^\circ - \theta/2$, $\theta/2$, or $120^\circ - \theta$ equals $\theta$ or $120^\circ - \theta$, so only one unordered pair of factors qualifies. Fixing their order, choosing the omitted symbol in the first factor fixes its vertex-to-center direction; since $2\theta \not\equiv 0 \pmod{120^\circ}$, the sign of $\pm\theta$ is fixed, uniquely determining the omitted symbol in the second factor, hence the required difference vector in the third factor (whose six nonzero directed differences are distinct), and hence $P$. Thus there are at most 3 such points.

Rotation by $120^\circ$ around the centroid $M$ of $X_\sigma$ preserves $X_\sigma$. Direct computation yields
$$
M = \frac{1+v}{\sqrt{3}} + \frac{t(1+e^{\sigma i\pi/3})}{3}, \qquad
P - M = \frac{1+v-\sigma it}{2\sqrt{3}}.
$$
Since $\arg(1+v) = \theta/2 = \arg(it)$ and $|1+v| = \sqrt{11/3}$, the distance between $P$ and its $120^\circ$ image is
$$
\sqrt{3}|P-M| = \frac{1}{2}\left|\sqrt{\frac{11}{3}} - \sigma\right| \approx \begin{cases} 0.4574 & (\sigma = +1), \\ 1.4574 & (\sigma = -1), \end{cases}
$$
which is nonzero and $\ne 1$. Hence all 3 rotated copies are distinct and pairwise non-adjacent.

At $n=28$, the maximum number of contacts for sets containing $H$ is $81+4=85$. Every vertex of $H$ has degree $\ge 6$, whereas the added point has degree $4$ and is therefore uniquely identifiable; deleting it recovers $X_\sigma$, distinguishing the two classes. $\square$

---

## Theorem 2 — A Third Isolated Class at $n = 28$ via Wheel $\square$ Diamond

**Statement.** Let $W$ be the 7-vertex unit regular-hexagon wheel ($12$ edges) and $D$ the 4-vertex unit diamond ($5$ edges).
1. Among 28-point sets whose unit-distance graph contains $W \square D$ as a spanning subgraph, the maximum number of contacts is **85**, attained by **a unique congruence class**.
2. Its minimum degree is $\ge 5$, whereas both $H$-extensions in Theorem 1 have a vertex of degree $4$; thus there are at least **3 distinct congruence classes** of 28-point sets with 85 contacts.
3. All three classes are **isolated** in the space of 28-point configurations with exactly 85 contacts (with the matching topology of Theorem 1). Conditioned on $u(28)=85$, all three are maximizers and **$C(28) \ge 3$**.

### Proof
Both $W$ and $D$ are rigid (in $W$, consecutive radial spokes must rotate by $+60^\circ$ in the same direction to avoid collisions; in $D$, the shared edge determines the two unit-circle intersections). By the parallelogram rule on squares of $W \square D$, every injective realization is a Minkowski sum $W + zD$ ($|z|=1$) with $4 \cdot 12 + 7 \cdot 5 = 83$ product edges.

In $W$, pairwise differences have lengths $1, \sqrt{3}, 2$; in $D$, lengths $1, \sqrt{3}$. In each factor, length-$1$ and length-$2$ differences occupy six directions at $60^\circ$ intervals, while length-$\sqrt{3}$ differences are rotated by $30^\circ \pmod{60^\circ}$. Injectivity holds if and only if the two families of unit directions are disjoint.

For nonzero differences in both factors of lengths $d, e$ separated by angle $\beta$, an extra unit contact requires
$$
\cos\beta = \frac{1 - d^2 - e^2}{2de}.
$$
The cases $(d,e) \in \{(1,1), (2,1), (1,\sqrt{3}), (\sqrt{3},1), (2,\sqrt{3})\}$ force $\beta \in \{120^\circ, 180^\circ, 150^\circ\}$, each making the unit directions of $W$ and $zD$ coincide (contradicting injectivity). Only $(d,e) = (\sqrt{3},\sqrt{3})$ survives, requiring $\cos\beta = -5/6$, i.e., $\beta = \pm \phi$ with $\phi \approx 146.44^\circ \in (120^\circ, 150^\circ)$.

Fix the oriented long diagonal of $D$. Each of the six length-$\sqrt{3}$ vectors of $W$ occurs with multiplicity 2 as a directed difference, spaced by $60^\circ$. Since $2\phi \in (240^\circ, 300^\circ)$ is not a multiple of $60^\circ$, at most one of the six directions can match $\pm\phi$, yielding either $0$ or $2$ extra contacts (total $83$ or $85$). Explicitly, taking $W = \{0\} \cup \{e^{i(\pi/6+k\pi/3)} : 0 \le k < 6\}$, $D = \{\pm\sqrt{3}/2, \pm i/2\}$, and $z = (-5 + i\sqrt{11})/6$ gives an injective sum with 85 contacts. All valid choices $\pm\phi + 60^\circ k$ form a single congruence class under the dihedral symmetries of $W$ and the long-axis reflection of $D$.

Every vertex in $W \square D$ has degree $\ge 3 + 2 = 5$, distinguishing this class from both classes of Theorem 1 (which have a unique vertex of degree 4). For isolation: in a small neighborhood of any of the three 85-edge configurations, all non-contacts persist; keeping 85 contacts forces the exact same contact graph, which contains $W \square D$ or $H$ and therefore admits only the finite set of classes just classified (1 or 2 respectively), hence is discrete. $\square$

---

## Theorem 3 — Exact Classification at $n = 29$ and Four Classes at $n = 30$ Containing $H$

**Statement.** Among point sets containing an injective realization of $H$:
1. At **$n = 29$**, the maximum number of contacts is **89**, achieved by **exactly 2 congruence classes** (one for each $X_\sigma$, adding two of its three 4-contact exterior points).
2. At **$n = 30$**, the maximum number of contacts is **93**, achieved by **at least 4 distinct congruence classes** — and **exactly 4 classes** if at least one added point has 4 contacts with $H$.

### Proof

#### 3.1 Finite Step: No Exterior 3-Contact Points for $X_\sigma$
Let $s = \sqrt{33}$. In scaled coordinates $(x,y) = (36\,\Re/\sqrt{3},\, 36\,\Im)$, the squared distance is $36^2 |z_1 - z_2|^2 = 3\Delta x^2 + \Delta y^2$, and $X_\sigma$ is the Minkowski sum of three 3-element sets $\{ (0,0), a_k, b_k \}$:
$$
\begin{array}{c|cc}
 & 1 & 2 \\ \hline
D & (18,18) & (18,-18) \\
vD & (15-s, 15+3s) & (15+s, -15+3s) \\
tT_\sigma & (6, -6s) & (3+3\sigma s, 9\sigma - 3s)
\end{array}
$$
Any three neighbors of a unit center are non-collinear and uniquely determine that center as their circumcenter. The 27 internal vertices (degree 6) and the 3 known exterior 4-contact points (Theorem 1.4) already supply
$$
27\binom{6}{3} + 3\binom{4}{3} = 540 + 12 = 552
$$
distinct unit-circumradius triples in $X_\sigma$. Thus $X_\sigma$ has **no exterior point of degree 3** if and only if the total number of unit-circumradius triples among the $\binom{27}{3} = 2925$ triples of $X_\sigma$ is at most 552.

We certify this bound in **two completely independent exact ways**:
1. **Exact circumcenter enumeration over $\mathbb{Q}(\sqrt{33})$** (`checks/check_circumcenters_30.py`): For every non-collinear triple (2862 of 2925; 63 are collinear), solving the linear equidistance system exactly in $\mathbb{Q}(\sqrt{33})$ yields all circumcenters of radius 1. Only the 27 internal points (degree 6) and the 3 known exterior points (degree 4) occur; there are zero exterior points of degree 3.
2. **Modular ring certificate** (`checks/check_radii_mod.py`): For scaled squared side lengths $A,B,C \in \mathbb{Z}[s]$, Heron's formula gives the necessary condition
   $$
   ABC = 36^2(2AB + 2BC + 2CA - A^2 - B^2 - C^2).
   $$
   Mapping $s \mapsto h$ modulo $m = h^2 - 33$ is a ring homomorphism $\mathbb{Z}[s] \to \mathbb{Z}/m\mathbb{Z}$ (primality of $m$ is not required), which preserves every true identity and can only increase the count. For $h = 10000$ ($m = 99{,}999{,}967$) — and independently for $h = 10061, 10103$ — the count over all 2925 triples is **exactly 552** (540 internal + 12 external, disjoint). Note that $X_+$ and $X_-$ are related by $(s \mapsto -s, y \mapsto -y)$, so the two signs are algebraically conjugate rather than independent trials.

#### 3.2 Exact Classification at $n = 29$
Let $X$ be any realization of $H$ plus two exterior points $u, v$:
- If neither $u$ nor $v$ has 4 contacts with $X$, the gain over 81 is at most $3 + 3 + 1 = 7$ (total $\le 88$).
- If $u$ has 4 contacts, then $X \cong X_\sigma$. By §3.1, $v$ cannot have 3 contacts with $X_\sigma$:
  - If $v$ has $\le 2$ contacts with $X_\sigma$, the gain is at most $4 + 2 + 1 = 7$ ($\le 88$).
  - If $v$ has 4 contacts with $X_\sigma$, by Theorem 1.4 $u$ and $v$ are non-adjacent, giving gain $4 + 4 + 0 = 8$ (total **89**).

All 3 pairs of the 3 exterior 4-contact points are equivalent under the $120^\circ$ rotation of $X_\sigma$. In the resulting 29-point set, the two added points are the unique vertices of degree 4 (all points of $X_\sigma$ have degree $\ge 6$); deleting them recovers $X_\sigma$, distinguishing $\sigma = +1$ from $\sigma = -1$. Thus there are **exactly 2 classes** achieving 89.

#### 3.3 Maximum 93 and Four Exact Classes at $n = 30$
Adding three exterior points to a realization $X$ of $H$ gives a gain bounded by:
- 0 points of 4 contacts with $X$: $\le 3+3+3+3 = 12$;
- 1 point of 4 contacts ($X \cong X_\sigma$, others $\le 2$ by §3.1): $\le 4+2+2+3 = 11$;
- 2 points of 4 contacts ($X \cong X_\sigma$, non-adjacent; third point $\le 2$): $\le 4+4+2+2 = 12$;
- 3 points of 4 contacts ($X \cong X_\sigma$, pairwise non-adjacent): $4+4+4+0 = 12$.

Hence the maximum is **93**. Equality is achieved in two distinct patterns for each $\sigma \in \{+1,-1\}$:
1. **Pattern $(4,4,4)$:** Add all three 4-contact points of $X_\sigma$ (added degrees $4,4,4$; gain $4+4+4+0=12$).
2. **Pattern $(5,5,4)$ (discovered during adversarial review):** Add two 4-contact points
   $$
   P = (36, 0), \qquad Q = (21+\sigma s,\, 21\sigma - 3s)
   $$
   (where $Q$ is the $\sigma \cdot 120^\circ$ rotation of $P$ around the centroid $(25+\sigma s,\, 3\sigma - s)$ of $X_\sigma$) together with
   $$
   w = (36, 36\sigma).
   $$
   The rational part of the $y$-coordinate of any point in $X_\sigma$ lies in $\{0,\pm 18\} + \{0,\pm 15\} + \{0,9\sigma\}$ and cannot reach $36\sigma$, so $w \notin X_\sigma$. Besides $P$ and $Q$, $w$ has exact unit contacts with $(18,18\sigma)$ and $(36+2\sigma s, 6\sigma) \in X_\sigma$, as the four scaled differences $(0,36\sigma)$, $(15-\sigma s, 15\sigma+3s)$, $(18,18\sigma)$, $(-2\sigma s, 30\sigma)$ each satisfy $3\Delta x^2 + \Delta y^2 = 1296$. The other intersection of the unit circles around $P$ and $Q$ is $P + Q - w = (21+\sigma s, -15\sigma - 3s) \in X_\sigma$, so $w$ is the unique exterior common neighbor of $P$ and $Q$. Since all 3 pairs of $\{P, Q, R\}$ are rotationally equivalent, this exhausts the 2-four-contact case.

In all four constructions, every original vertex of $X_\sigma$ has degree $\ge 6$, whereas the three added vertices have degrees $\{4,4,4\}$ or $\{5,5,4\}$. Deleting all vertices of degree $< 6$ uniquely recovers $X_\sigma$ and the added-degree pattern, proving all **4 classes are pairwise non-congruent** (also independently certified via exact pairwise squared-distance multisets in `checks/verify_four_30.py`). $\square$

---

## Lemma 4 — Centroid-Radius Exclusion for the Residual $n = 30$ Case

The only remaining open case for equality at $n=30$ (containing $H$) is adding an equilateral unit triangle whose three vertices each have exactly 3 contacts with a realization of $H$ (other than $X_\sigma$).

**Lemma.** No exterior point $p$ having at least 3 contacts with a realization $X$ of $H$ can lie at distance $1/\sqrt{3}$ from the centroid of $X$. In particular, in any residual $n=30$ equality case, the centroid of the added unit triangle cannot coincide with the centroid of $X$.

### Proof
Scale distances by $\sqrt{3}$ and translate the centroid of $X$ to $0$. Now each factor triangle consists of three unit roots of unity (orientations distinct mod $60^\circ$ by injectivity), a unit contact corresponds to distance $\sqrt{3}$, and we assume $|p| = 1$ with 3 neighbors $h_1, h_2, h_3 \in X$. Let $\omega = e^{2\pi i/3}$.

As in §1.2, no two neighbors lie at Hamming distance 2.
- **Case 1 (all pairwise Hamming distances are 3):** Each factor traverses its three cube-root shifts in either clockwise or counterclockwise order.
  - If all three factors share the same orientation, the three neighbors are $A\omega^j$ ($j=0,1,2$) for some $A \ne 0$, whose unique equidistant point is $0$, contradicting $|p|=1$.
  - Otherwise, the neighbors are $A\omega^j + B\omega^{-j}$ where $A$ is a sum of two unit vectors from distinct factors and $|B|=1$. Averaging $|p - (A\omega^j + B\omega^{-j})|^2 = 3$ over $j=0,1,2$ eliminates cross terms and gives $3 = |p|^2 + |A|^2 + |B|^2 = |A|^2 + 2$, so $|A| = 1$. Two unit vectors summing to unit length form $120^\circ$, forbidden by injectivity.
- **Case 2 (some pair is adjacent, say changing coordinate 1):** Let $u$ be the omitted vertex of factor 1 and $v, w$ the fixed vertices of factors 2 and 3. The two intersections at distance $\sqrt{3}$ from the pair are $u+v+w \in X$ and its reflection $p = -2u + v + w$. The third neighbor cannot be $u+v+w$ (since $|p - (u+v+w)| = |-3u| = 3 \ne \sqrt{3}$), nor can it keep $v$ or $w$ fixed (which would put it at Hamming distance 2 from one of the first two neighbors). Hence the third neighbor is $u + v' + w'$ with $v' \ne v, w' \ne w$. Rotate so that $u = 1$.
  - *Same cyclic shift in factors 2 and 3:* Conjugating if needed, $v' = \omega v, w' = \omega w$, so $|p - 1 - \omega(p+2)| = \sqrt{3}$. Since $(1+2\omega)/(1-\omega) = \omega$ and $|1-\omega|=\sqrt{3}$, this simplifies to $|p - \omega| = 1$. With $|p|=1$, either $p = -1$ (giving $|v+w| = |p+2| = 1$, forbidden) or $p = e^{i\pi/3}$ (giving $|v+w| = \sqrt{7} > 2$, impossible).
  - *Opposite cyclic shifts:* Write $v = e^{i(t+s)}$, $w = e^{i(t-s)}$, so $v+w = ae^{it}$ and $v'+w' = be^{it}$ with $a = 2\cos s$, $b = 2\cos(s \pm 120^\circ)$, satisfying $a^2 + ab + b^2 = 3$. The conditions $|p| = 1$ (with $p = -2 + ae^{it}$) and $|p - (1 + be^{it})| = \sqrt{3}$ yield
    $$
    4a\cos t = a^2 + 3, \qquad 6(a-b)\cos t = (a-b)^2 + 6.
    $$
    Note $a \ne 0$ from the first equation. Eliminating $\cos t$ gives
    $$
    0 = 3(a-b)(a^2+3) - 2a((a-b)^2 + 6) = a(a^2+ab+b^2-3) - 3b(ab+3) = -3b(ab+3).
    $$
    If $b = 0$, then $v' = -w'$ (orientations equal mod $60^\circ$, forbidden). If $ab = -3$, then $(a+b)^2 = (a^2+ab+b^2) + ab = 0$, so $a = -b = \pm\sqrt{3}$, forcing $v,w$ to form $60^\circ$ (also forbidden).

In the original scale, every vertex of a unit equilateral triangle lies at distance $1/\sqrt{3}$ from its centroid, so the centroid of an added unit triangle cannot coincide with the centroid of $X$ even if just one of its vertices has 3 contacts with $X$. $\square$
