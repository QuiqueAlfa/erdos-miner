# Complete Proofs — Erdős Problem #329 (Parabolic Windows and the $7/10$ Ceiling)

Let $S \subseteq \mathbb{N}$ be a fixed infinite Sidon set of positive integers (all unordered sums $s + s'$ with $s, s' \in S$ are distinct, diagonal $s = s'$ included). Let $p \to \infty$ through odd primes. For each $p$, choose a non-degenerate quadratic $Q(U) = AU^2 + CU + D \in \mathbb{F}_p[U]$ with $A \ne 0$, integers $B \ge p$ and $T \ge 0$, and a cutoff $X \to \infty$ (all parameters $A, C, D, B, T, X$ may depend on $p$). Write $q(x) \in \{0, 1, \dots, p-1\}$ for the least nonnegative residue of $Q(x) \bmod p$, denote the mark of index $x$ by $n_x = T + x + B\,q(x)$, and set
$$
R = \{n_x : x \in \mathbb{Z},\ 0 \le x < p\}.
$$
We do not assume $R$ is Sidon, and we allow arbitrary trimming/thinning of $R$. Write $t_+ = \max(t, 0)$.

---

## Theorem 1 — Quantitative Window Bound and Base $1/\sqrt{2}$ Ceiling

**Statement.** Under the hypotheses above:
1. $\limsup_{p \to \infty} |S \cap R \cap [1, X]| / \sqrt{X} \le 1/\sqrt{2}$.
2. More precisely, if $B/p \to \beta \in [1, 2]$, $T/(Bp) \to a \ge 0$, and $(X - T)/(Bp) \to \lambda \in (0, 1]$, then
   $$
   \limsup_{p \to \infty} \frac{|S \cap R \cap [1, X]|}{p} \le \lambda - \frac{(\lambda - a)_+(2 - \beta)}{3}.
   $$

### 1.1 Reduction to the Core Regime
Pass to subsequences so that all relevant ratios converge in $[0, \infty]$. If $T > X$, the intersection is empty. Since $|R| = p$ and $\max R < T + Bp$, we may assume $X/(Bp)$ stays bounded and truncate the cutoff at $T + Bp$ (truncating never loses marks of $R$ and can only increase $|S \cap R \cap [1, X]|/\sqrt{X}$).

- If $(X - T)/(Bp) \to 0$, at most $2(1 + (X - T)/B)$ marks lie in $[1, X]$, because each residue value $q(x)$ has at most two preimages $x \in \mathbb{F}_p$. Dividing by $\sqrt{X}$ gives $O(1/\sqrt{X}) + O(\sqrt{(X-T)/B^2}) = o(1)$, since $p \le B \implies (X-T)/B^2 \le (X-T)/(Bp) \to 0$.
- If $B/p \to \infty$, then $\sqrt{X}/p \ge \sqrt{(X-T)/p^2} \to \infty$ whenever $(X-T)/(Bp)$ stays bounded away from $0$, giving ratio $0$.

Use normalized coordinates $(u, h) = (x/p,\, q(x)/p) \in [0, 1)^2$. By Weyl's criterion and the classical Gauss-sum bound for complete quadratic exponential sums mod $p$, the $p$ points $(u, h)$ equidistribute uniformly in $[0, 1]^2$ as $p \to \infty$, uniformly in $A \ne 0, C, D$. Because boundaries have measure zero, the window condition $n_x \le X$ may be replaced by $h < \lambda$ at cost $o(p)$ marks, where $\lambda$ is computed with the truncated cutoff; for the original cutoff $X$ we have $\sqrt{X}/p \ge \sqrt{\beta(a + \lambda)} + o(1)$.

If $\beta \ge 2$ or $a \ge \lambda$ (with $\beta \ge 1$), then $\beta(a + \lambda) \ge 2\lambda$, so the $\lambda p + o(p)$ window marks contribute at most
$$
\frac{\lambda}{\sqrt{\beta(a + \lambda)}} + o(1) \le \sqrt{\frac{\lambda}{2}} + o(1) \le \frac{1}{\sqrt{2}} + o(1).
$$
For Theorem 1 we therefore assume $\delta := \lambda - a > 0$ and $1 \le \beta < 2$.

### 1.2 Three-Mark Collisions and 6-Dimensional Equidistribution
Fix $k > 10$ distinct elements $f \in S$, independent of $p$. Remove these at most $k$ points from the retained marks of $S \cap R \cap [1, X]$ (negligible cost $O(1/p)$). An ordered collision $n_x + n_y = n_z + f$ between three marks and $f$ is equivalent to the integer equations
$$
z = x + y - c, \qquad q(x) + q(y) = q(z) + d, \qquad c = f - T + jB, \qquad d = -j,
$$
for some integer carry $j \in \mathbb{Z}$. For large $p$, the digit range $-p < x + y - z < 2p$ forces $j = \lfloor T/B \rfloor + i$ with $-1 \le i \le 3$. Pass to a subsequence with $\{T/B\} \to \theta \in [0, 1]$. For each $i \in \{-1, 0, 1, 2, 3\}$, we have $c/p \to c_i := \beta(i - \theta)$ and $j/p \to a$, uniformly over the fixed set of $k$ elements $f$.

Modulo $p$, using $Q(x) + Q(y) - Q(x+y-c) = -2A(x-c)(y-c) + Q(c)$, the equations are equivalent to
$$
x + y \equiv z + c \pmod{p}, \qquad (x - c)(y - c) \equiv e_f \pmod{p}, \qquad e_f := \frac{Q(c) - d}{2A} \in \mathbb{F}_p.
$$
When comparing two distinct fixed elements $f \ne g$, write $c_f = f - T + jB$. For large $p$, $c_f - c_g = f - g \not\equiv 0 \pmod{p}$. Since $d = -j$ is common to all $f$ at a fixed carry index $i$, at most two values of $f$ have $Q(c_f) = d$ (i.e., $e_f = 0$) per index $i$. Removing the union of exceptions across all five indices $i \in \{-1, \dots, 3\}$ leaves $K \ge k - 10 \ge 1$ valid elements $f$.

- **Summand role:** For fixed $i$ and valid $f$, the partner of $x \not\equiv c_f$ is $y_f(x) = c_f + e_f/(x - c_f)$. For distinct $f, g$, the 6-tuple of normalized coordinates of $(x, y_f(x), y_g(x))$ equidistributes uniformly in $[0, 1]^6$ with weight $1/p$ per $x$. Indeed, any nontrivial integer linear combination of $x, Q(x), y_f(x), Q(y_f(x)), y_g(x), Q(y_g(x))$ has a pole of order $1$ or $2$ at $c_f$, $c_g$, or $\infty$ (because $c_f \ne c_g$ and $e_f, e_g \ne 0$). Weil's bound for complete additive exponential sums of rational functions gives $O(\sqrt{p})$ uniformly in the parameters, and Weyl's criterion applies. The same argument gives 4D equidistribution for a single $f$.
- **Result role:** Solving for $x$ given $z$ yields the roots
  $$
  x_f = \frac{z + c_f + \sqrt{P_f(z)}}{2}, \qquad P_f(z) = (z - c_f)^2 - 4e_f.
  $$
  Because $e_f, e_g \ne 0$ and $c_f \ne c_g$, the monic separable quadratics $P_f$ and $P_g$ are distinct and share at most one root, so $P_f, P_g, P_f P_g$ are non-squares in $\overline{\mathbb{F}}_p(z)$. The smooth projective model of the fiber product of the two quadratic covers is geometrically irreducible of genus $\le 1$ by Riemann–Hurwitz (unramified at $\infty$, with 3 or 4 finite branch points), and corresponds outside $O(1)$ points to choices of the two square roots. In any nontrivial integer linear combination of $z, Q(z), x_f, Q(x_f), x_g, Q(x_g)$, flipping the sign of $\sqrt{P_f}$ isolates half of $m + n(A(z + c_f) + C)$ as the coefficient of $\sqrt{P_f}$ (where $m, n$ are the frequencies of $x_f, Q(x_f)$), which vanishes identically only when $m = n = 0$ (and similarly for $g$). Hence every nontrivial frequency gives a non-constant function with poles of bounded order ($< p$) only above $\infty$. Weil's bound for additive characters on smooth curves yields $O(\sqrt{p})$ uniformly, and Hasse–Weil gives total mass $1 + o(1)$ with weight $1/p$ per chosen root triple $(z, x_f, x_g)$ (without dividing by fiber sizes). Thus both the 6D (for $f \ne g$) and 4D (for a single $f$) distributions are uniform.

### 1.3 Weighted Profiles and Second-Moment Cancellation
Assign each ordered integer collision among window marks weight $h + h'$, where $h, h'$ are the normalized heights of the two summands.
- With first summand at $(u, h)$ and second at $(v, h')$, the limit conditions for carry index $i$ are $0 \le u + v - c_i < 1$ and $h + h' < \delta$ (selecting the integer representative of $z$ and ensuring $q(z) = q(x)+q(y)+j$ lies in the window without mod-$p$ wraparound; effects of any $j < 0$ vanish in the limit).
- Conversely, with result at $(u, h)$ and first summand at $(v, h')$, the limit conditions are $0 \le u + c_i - v < 1$, $a \le h < \lambda$, $0 \le h' \le h - a$, and the limit weight is $h - a$.

All region boundaries have measure zero; mobile thresholds are bracketed by $\pm \varepsilon$ before applying Weyl. Define $b_i(u)$ as the measure of $v \in [0, 1)$ with $0 \le u + v - c_i < 1$, and $d_i(u)$ analogously for $0 \le u + c_i - v < 1$. Because the centers $c_i$ are spaced by $\beta \ge 1$ and the five indices $i \in \{-1, \dots, 3\}$ cover all possible carries,
$$
2 - \beta \le \sum_{i=-1}^{3} b_i(u) \le 1, \qquad \sum_{i=-1}^{3} d_i(u) \le 1 \qquad (\forall u \in [0, 1]).
$$
The total collision weight divided by $Kp$ converges to
$$
\frac{\delta^3}{3} \int_0^1 \sum_{i=-1}^{3} b_i(u)\,du \ge \frac{(2 - \beta)\delta^3}{3}.
$$
Integrating the weight over the second coordinate pair gives the per-mark profiles (summing both summand positions into $L_i$):
$$
L_i(u, h) = b_i(u)(\delta^2 - h^2)_+, \qquad H_i(u, h) = d_i(u)\,\mathbf{1}_{h < \lambda}(h - a)_+^2.
$$
On the entire unit square, $\sum_i (L_i + H_i) \le \delta^2$ (for $h < \delta$, $(h-a)_+ \le h$ so $(\delta^2 - h^2) + (h-a)_+^2 \le \delta^2$; for $\delta \le h < \lambda$, $L_i = 0$ and $(h-a)^2 \le \delta^2$).

For each fixed $i$ and role, let $I_f(x)$ be the weighted collision incidence at mark $x$ and $P$ its limit profile. Expanding the mean squared error over $x \in \{0, \dots, p-1\}$:
$$
\frac{1}{p}\sum_{x=0}^{p-1}\left(\frac{1}{K}\sum_f I_f(x) - P(x/p, q(x)/p)\right)^2 = O\!\left(\frac{1}{K}\right) + o(1),
$$
because the diagonal terms $f = g$ are uniformly bounded (fibers have size $\le 2$), while for $f \ne g$ the 6D equidistribution gives $\int_{[0,1]^2} P^2$, the 4D equidistribution gives the same integral for the cross terms $I_f P$, and 2D equidistribution gives $\int P^2$ for $P^2$, canceling completely up to $O(1/K) + o(1)$.

Let $D_*$ be the set of window marks not retained in $S \cap R \cap [1, X]$ (including the $\le k$ removed fixed points). Every collision $n_x + n_y = n_z + f$ must touch $D_*$: since $f$ was removed from the retained marks, $\{n_x, n_y\} = \{n_z, f\}$ is impossible even when $x = y$, so $S$ being Sidon forces at least one of $x, y, z$ into $D_*$. Summing over $i \in \{-1, \dots, 3\}$ and applying Cauchy–Schwarz to the mean-square error over $D_*$ yields
$$
\frac{(2 - \beta)\delta^3}{3} \le \delta^2 \frac{|D_*|}{p} + O(K^{-1/2}) + o(1).
$$
Letting $p \to \infty$ first (with $k$ fixed) and then $k \to \infty$ establishes the quantitative bound $|S \cap R \cap [1, X]|/p \le \lambda - \delta(2-\beta)/3 + o(1)$.

Finally, setting $r = a/\lambda \in [0, 1]$, we have
$$
1 - \frac{(1 - r)(2 - \beta)}{3} \le \sqrt{\frac{\beta(1 + r)}{2}},
$$
since the difference (RHS $-$ LHS) is concave in $\beta$, trivially $\ge 0$ at $\beta = 2$, and equivalent to $(2r + 1)(r - 1) \le 0$ at $\beta = 1$. Dividing the mark count by $\sqrt{X}/p \ge \sqrt{\beta\lambda(1+r)} + o(1)$ gives at most $\sqrt{\lambda/2} \le 1/\sqrt{2}$. $\square$

---

## Theorem 2 — Strict $7/10$ Ceiling via Internal Carry Incidence

**Statement.** Under the same hypotheses as Theorem 1 (as $p \to \infty$ through odd primes),
$$
\limsup_{p \to \infty} \frac{|S \cap R \cap [1, X]|}{\sqrt{X}} \le \frac{7}{10}.
$$
In particular, if $|S \cap [1, X]|/\sqrt{X} \to 1$ along a sequence of cutoffs, then at least $(3/10 - o(1))\sqrt{X}$ elements of $S \cap [1, X]$ must lie outside any admissible parabola $R$.

### 2.1 Sharpening the Carry Integral and Pinning $(\beta, r, \lambda)$
Suppose for contradiction that along a subsequence the ratio converges to a value strictly greater than $7/10$. Truncate $X$ at $T + Bp$ and pass to subsequences with $0 < \lambda \le 1$, finite $\beta \ge 1$, $r = a/\lambda \ge 0$, and retained fraction $m = \lim |S \cap R \cap [1, X]|/p$. Then
$$
\lambda \ge m > \frac{7}{10}\sqrt{\beta\lambda(1 + r)}, \qquad \beta < \frac{100}{49} < 3.
$$
In the incidence argument of Theorem 1, for any $1 \le \beta < 3$ we may replace $2 - \beta$ by
$$
J(\beta) := \frac{(3 - \beta)^2}{4}.
$$
Indeed, $\int_0^1 \sum_i b_i(u)\,du$ is the probability that the sum of two independent $\mathrm{Uniform}[0,1]$ variables falls in a length-$1$ interval modulo $\beta$. Centered at its peak and periodized modulo $\beta$, its density on $[-\beta/2, \beta/2]$ is $w(t) = \sum_{n \in \mathbb{Z}} (1 - |t + n\beta|)_+$. On $[0, \beta/2]$, $w(t) = (1-t)_+ + (1-\beta+t)_+$ is non-increasing, so the missing complement of length $\beta - 1$ has mass at most that of the centered interval $[-( \beta-1)/2, (\beta-1)/2]$, where $w(t) = 1 - |t|$ (since $(\beta-1)/2 \le \min(1, \beta-1)$ for $1 \le \beta \le 3$). Thus the remaining mass is at least $1 - (\beta - 1) + (\beta - 1)^2/4 = J(\beta)$. Note that the entire incidence/variance/profile proof of Theorem 1 uses only finite $\beta \ge 1$ (no $\beta < 2$ assumption is needed once $J$ replaces $2 - \beta$).

Hence for $\delta = \lambda - a > 0$ we obtain $J(\beta)\delta^3/3 \le \delta^2(\lambda - m)$, i.e. $\lambda - m \ge J(\beta)\delta/3$ for all $1 \le \beta < 3$. For $0 \le r \le 1$,
$$
\frac{m}{\sqrt{\beta\lambda(1+r)}} \le \sqrt{\lambda}\,\frac{1 - (1-r)(3-\beta)^2/12}{\sqrt{\beta(1+r)}} \le \sqrt{\lambda}\,\frac{2 + r}{3\sqrt{1+r}},
$$
where the second inequality follows by linear interpolation in $r$: at $r = 1$, $1/\sqrt{\beta}$ decreases in $\beta \ge 1$, and at $r = 0$, the derivative of $(1 - (3-\beta)^2/12)/\sqrt{\beta}$ is $-(\beta-1)^2/(8\beta^{3/2}) \le 0$. Since $(2+r)/(3\sqrt{1+r})$ increases in $r \in [0, 1]$ and equals $2.86/(3\sqrt{1.86}) \approx 0.6990 < 7/10$ at $r = 43/50$, and for $r \ge 1$ the trivial count $m \le \lambda$ gives $\sqrt{\lambda/(2\beta)}$, we deduce
$$
r > \frac{43}{50}, \qquad \lambda > \frac{49}{50}.
$$
Next, for fixed $\beta$, the derivative of $(1 - J/3 + rJ/3)/\sqrt{1+r}$ with respect to $r$ has the sign of an increasing affine function of $r$, so its maximum on $[0, 1]$ is attained at $r = 0$ (where the value is $\le 2/3 < 7/10$) or $r = 1$ (where the value is $1/\sqrt{2\beta}$). Since $m/\sqrt{\beta\lambda(1+r)} > 7/10$ and $1/\sqrt{2\beta}$ also bounds $r \ge 1$, we obtain
$$
\beta < \frac{50}{49}.
$$
Consequently, the normalized drop fraction $\lambda - m$ satisfies
$$
\lambda - m < \lambda - \frac{7}{10}\sqrt{\frac{93}{50}\lambda} \le 1 - \frac{7}{10}\sqrt{\frac{93}{50}} < \frac{46}{1000},
$$
because $\lambda - \frac{7}{10}\sqrt{(93/50)\lambda}$ is increasing on $[49/50, 1]$.

### 2.2 Internal Carry Incidence and Contradiction
Among window marks with $x_0/p \le 1/20$, there are $(\lambda/20 + o(1))p$ candidates. Since $\lambda/20 > 49/1000 > 46/1000 > \lambda - m$, a positive proportion of them are retained in $S \cap R \cap [1, X]$. Fix one retained mark $f = T + x_0 + B\,q(x_0)$ with $x_0/p \le 1/20$ and choose the single carry
$$
j = 1 - q(x_0), \qquad c = x_0 + B, \qquad d = q(x_0) - 1.
$$
We may require $e := (Q(c) - d)/(2A) \not\equiv 0 \pmod{p}$, because modulo $p$ the numerator is
$$
Q(x_0 + B) - Q(x_0) + 1 \equiv 2AB x_0 + AB^2 + CB + 1 \pmod{p},
$$
which is non-constant linear in $x_0$ when $p \nmid B$ (excluding at most one $x_0$) and identically $1 \not\equiv 0$ when $p \mid B$.

Even though $f$ now varies with $p$ and belongs to $R$, the 4D equidistribution of $(x, y_f(x))$ with $y_f(x) = c + e/(x-c)$ holds uniformly by the exact same pole/Weil argument of §1.2. Passing to a further subsequence with $x_0/p \to u_0 \in [0, 1/20]$ and $q(x_0)/p \to h_0 \in [0, \lambda]$, an ordered integer collision $n_x + n_y = n_z + f$ with all three marks $n_x, n_y, n_z$ in the window has limit region
$$
0 \le u + v - \beta - u_0 < 1, \qquad h, h' \in [0, \lambda], \qquad 0 \le h + h' - h_0 < \lambda.
$$
(Notice $u + v < 2 < 1 + \beta + u_0$ is automatic since $\beta \ge 1$.) The $(u, v)$-region $\{u,v \in [0,1]: u + v \ge \beta + u_0\}$ has area $(2 - \beta - u_0)^2/2$. The $(h, h')$-region has area $\lambda^2 - (h_0^2 + (\lambda - h_0)^2)/2 \ge \lambda^2/2$. Because boundaries have measure zero, the number of ordered integer collisions in the window is at least
$$
\left(\frac{(2 - 50/49 - 1/20)^2 (49/50)^2}{4} - o(1)\right)p.
$$
None of these collisions is trivial: $\{n_x, n_y\} = \{n_z, f\}$ would force $x + y - z = x_0$, contradicting $x + y - z = x_0 + B > x_0$. Since $f \in S$ is retained, every collision forces at least one drop among $\{x, y, z\}$. Because $(x - c)(y - c) \equiv e \not\equiv 0 \pmod{p}$, we have $x, y \not\equiv c \pmod{p}$, so fixing either summand ($x$ or $y$) uniquely determines the other summand and $z$, while fixing the result $z$ leaves at most two choices for $(x, y)$ by the quadratic $P_f(z)$ of §1.2. Hence each dropped mark covers at most $1 + 1 + 2 = 4$ ordered collisions, yielding
$$
\lambda - m \ge \frac{(2 - 50/49 - 1/20)^2 (49/50)^2}{16} = \frac{829{,}921}{16{,}000{,}000} \approx 0.05187 > \frac{46}{1000} = 0.046,
$$
a strict contradiction. $\square$
