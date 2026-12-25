# Structural Barrier Theorems for the Adaptive Palette-History Framework on Erdős Problem #554 ($C_5$ vs. $K_3$)

**Author:** QuiqueAlfa (AI-assisted research; see `README.md` for full tool disclosure)  
**Target Problem:** Erdős Problem #554 (*multicolor odd-cycle vs. triangle Ramsey ratio*): show that $\lim_{k\to\infty} \frac{R_k(C_{2n+1})}{R_k(K_3)} = 0$ for every fixed integer $n \ge 2$.  
**Scope:** Structural impossibility / barrier results for the remaining open case $n = 2$ ($C_5$). This document does **not** claim to prove or disprove Erdős #554; it proves that the recursive palette-history / adaptive feedback guessing-game framework for $R_k(K_3)$ (OpenAI [OAI26], Davis [Dav26], Soriano [Sor26]) cannot reach $(c\sqrt{k})^k$ under **any** non-uniform block schedule and therefore cannot close the gap against the $\sqrt{k!}\,e^{O(\sqrt{k})}$ upper bound for $R_k(C_5)$.

---

## 1. Theorem 1: Exact Lower Bound for the Adaptive Two-Player Feedback Guessing Game

### Setup
Fix integers $j \ge 1$ and $d \ge 1$, and disjoint finite label sets $A$ and $D$ with $|A| = |D| = d$. Write $[j] := \{0, 1, \dots, j - 1\}$. An instance is a pair of arrival-time assignments $(x, y) \in [j]^A \times [j]^D$.

A pair of deterministic **valid adaptive strategies** $(G^X, G^Y)$ operates over rounds $t = 0, 1, \dots, j - 1$ as follows:
- For any assignment $y \in [j]^D$ and round $t \in [j]$, the **pre-round arrival history** observed by player $X$ is
  $$H_t(y) := \{(b, y(b)) : b \in D,\; y(b) < t\}.$$
  At round $t$, player $X$ outputs a subset of guesses $G^X_t(x, H_t(y)) \subseteq D$ depending solely on $x$ and $H_t(y)$.
- Validity requires that along every play $(x, y) \in [j]^A \times [j]^D$, each label $b \in D$ is guessed in at most one round:
  $$|\{t \in [j] : b \in G^X_t(x, H_t(y))\}| \le 1 \qquad \forall b \in D.$$
- Symmetrically, player $Y$ observes $y$ and $H_t(x) := \{(a, x(a)) : a \in A,\; x(a) < t\}$, outputs $G^Y_t(y, H_t(x)) \subseteq A$, and guesses each $a \in A$ at most once along every play.
- Player $X$ **hits** label $b \in D$ on $(x, y)$ if $b \in G^X_{y(b)}(x, H_{y(b)}(y))$; player $Y$ **hits** label $a \in A$ on $(x, y)$ if $a \in G^Y_{x(a)}(y, H_{x(a)}(x))$. The pair $(G^X, G^Y)$ **wins** on $(x, y)$ if at least one player hits at least one label.

### Theorem 1
If a valid deterministic adaptive strategy pair $(G^X, G^Y)$ wins on every $(x, y) \in [j]^A \times [j]^D$, then
$$2 d \ge j.$$

#### Proof
Fix a label $b \in D$, an assignment $x \in [j]^A$, and a partial assignment $y_{-b} \in [j]^{D \setminus \{b\}}$. For each $s \in [j]$, let $y^{(s)} \in [j]^D$ denote the assignment agreeing with $y_{-b}$ on $D \setminus \{b\}$ and satisfying $y^{(s)}(b) = s$.

We claim that player $X$ hits label $b$ on $(x, y^{(s)})$ for **at most one** value $s \in [j]$. Suppose for contradiction that $X$ hits $b$ on both $(x, y^{(s)})$ and $(x, y^{(s')})$ with $0 \le s < s' < j$. Because $y^{(s)}(b) = s \not< s$ and $y^{(s')}(b) = s' > s$ (so $y^{(s')}(b) \not< s$), while $y^{(s)}$ and $y^{(s')}$ agree on every $b' \in D \setminus \{b\}$, the pre-round arrival histories at round $s$ are identical:
$$H_s(y^{(s)}) = \{(b', y_{-b}(b')) : b' \in D \setminus \{b\},\; y_{-b}(b') < s\} = H_s(y^{(s')}).$$
Since $X$ hits $b$ on $(x, y^{(s)})$, we have $b \in G^X_s(x, H_s(y^{(s)})) = G^X_s(x, H_s(y^{(s')}))$. At the same time, since $X$ hits $b$ on $(x, y^{(s')})$, we also have $b \in G^X_{s'}(x, H_{s'}(y^{(s')}))$. Hence on the single play $(x, y^{(s')})$, player $X$ guesses label $b$ in two distinct rounds $s < s'$, contradicting validity.

Summing over all $j^d$ choices of $x \in [j]^A$ and all $j^{d - 1}$ choices of $y_{-b} \in [j]^{D \setminus \{b\}}$, each label $b \in D$ is hit by $X$ on at most $j^{2d - 1}$ pairs $(x, y)$. By complete symmetry, each label $a \in A$ is hit by $Y$ on at most $j^{2d - 1}$ pairs $(x, y)$. Taking the union bound over all $|A| + |D| = 2d$ labels, the total number of winning pairs is at most $2 d\, j^{2d - 1}$. Since $(G^X, G^Y)$ wins on all $j^{2d}$ pairs in $[j]^A \times [j]^D$,
$$j^{2d} \le 2 d\, j^{2d - 1},$$
and dividing by $j^{2d - 1} \ge 1$ gives $2 d \ge j$. $\square$

*(Machine check: formalized in pure Lean 4.36 in [`lean/BarrierTheorems.lean`](lean/BarrierTheorems.lean) as `BarrierTheorems.adaptive_game_single_label_hit_bound` and `BarrierTheorems.adaptive_game_lower_bound`, using only standard Lean axioms and zero `sorry`s.)*

---

## 2. Theorem 2: Universal Non-Uniform Spherical-Packing Ceiling for Recursive Palette Histories

### Motivation (Connection to OpenAI / Davis / Soriano $R_k(K_3)$ Constructions)
In the recursive palette-history construction of triangle-free $k$-colorings ([OAI26], [Dav26], [Sor26]), the color budget $[k]$ is partitioned into $s$ sequential blocks of sizes $t_1, \dots, t_s \ge 1$ with cumulative budgets $K_a = \sum_{b=1}^a t_b \le k$. At level $a \in \{1, \dots, s\}$, each branch chooses a palette $S \in \mathcal{F}_a \subseteq \binom{[K_a]}{t_a}$ from a separated family satisfying $|S \setminus T| \ge d_a$ for distinct $S, T \in \mathcal{F}_a$, so that the adaptive feedback game over the $a - 1$ earlier arrival epochs can resolve cross-palette edges without creating monochromatic triangles. By Theorem 1, winning the two-player adaptive feedback game over $j = a - 1$ epochs requires at least $d_a \ge \lceil (a - 1) / 2 \rceil$ private colors on each side ($a \ge 2$). The total number of vertices generated across all $s$ levels is $N_s = \prod_{a=1}^s |\mathcal{F}_a|$.

### Theorem 2
Let $k \ge 10^4$ be an integer, and let $t_1, \dots, t_s \ge 1$ be any integers with $\sum_{a=1}^s t_a \le k$. Set $K_0 := 0$, $K_a := \sum_{b=1}^a t_b$ for $1 \le a \le s$, $d_1 := 0$, and $d_a := \lceil (a - 1) / 2 \rceil$ for $2 \le a \le s$. Suppose $\mathcal{F}_a \subseteq \binom{[K_a]}{t_a}$ satisfies $|S \setminus T| \ge d_a$ for all distinct $S, T \in \mathcal{F}_a$ ($1 \le a \le s$). Then
$$N_s := \prod_{a=1}^s |\mathcal{F}_a| \le \left(40 \sqrt{\frac{k}{\log k}}\right)^k,$$
where $\log$ denotes the natural logarithm.

#### Proof
Let $A_+ := \{a \in \{1, \dots, s\} : |\mathcal{F}_a| \ge 2\}$ and $m := |A_+|$. Since $K_1 = t_1$, the set $\binom{[K_1]}{t_1}$ has cardinality $1$, so $|\mathcal{F}_1| \le 1$ and hence $1 \notin A_+$. For every $a \in A_+$, we have $a \ge 2$, $d_a = \lceil (a - 1) / 2 \rceil \ge 1$, and because $\mathcal{F}_a$ contains two distinct $t_a$-subsets $S, T$ with $|S \setminus T| \ge d_a$, we have
$$t_a = |S| \ge |S \setminus T| \ge d_a \ge \frac{a - 1}{2}.$$

**Case 1: $m = 0$.** Then $|\mathcal{F}_a| \le 1$ for every $a$, so $N_s \le 1 \le (40\sqrt{k/\log k})^k$.

**Universal numerator bound ($m \ge 1$).** Let $T := \sum_{a \in A_+} t_a \le k$. For each $a \in A_+$,
$$t_a!\binom{K_a}{t_a} = \prod_{x = K_a - t_a + 1}^{K_a} x = \prod_{x = K_{a-1} + 1}^{K_a} x.$$
The integer intervals $(K_{a-1}, K_a] \cap \mathbb{Z}$ ($a \in A_+$) are pairwise disjoint subsets of $\{1, \dots, k\}$ whose sizes sum to $T$. Consequently, the product of all integers in their union is at most the product of the $T$ largest integers in $\{1, \dots, k\}$, namely $k! / (k - T)!$. Dividing by $\prod_{a \in A_+} t_a!$ yields
$$\prod_{a \in A_+} \binom{K_a}{t_a} \le \frac{k!}{(k - T)!\prod_{a \in A_+} t_a!} = \binom{k}{T} \frac{T!}{\prod_{a \in A_+} t_a!} \le 2^k \cdot m^T \le (2 m)^k, \tag{1}$$
using $\binom{k}{T} \le 2^k$ and the multinomial identity $\frac{T!}{\prod_{a \in A_+} t_a!} \le m^T$.

**Case 2: $1 \le m \le 20 \sqrt{k / \log k}$.** Since $|\mathcal{F}_a| \le \binom{K_a}{t_a}$ for $a \in A_+$ and $|\mathcal{F}_a| \le 1$ for $a \notin A_+$, inequality (1) immediately gives
$$N_s \le (2 m)^k \le \left(40 \sqrt{\frac{k}{\log k}}\right)^k.$$

**Case 3: $m > 20 \sqrt{k / \log k}$.** *(Note: since $k \ge \sum_{a \in A_+} \frac{a - 1}{2} \ge \frac{m(m - 1)}{4}$, we always have $m \le 2\sqrt{k} + 1$; thus Case 3 is vacuous unless $\log k > 100$, in which case $k > e^{100}$, and for all $10^4 \le k \le e^{100}$ Cases 1–2 already complete the proof. Nevertheless, we verify every bound below uniformly for all $k \ge 10^4$ and $m > 20\sqrt{k/\log k}$.)*

For each $a \in A_+$, define the Johnson ball radius $r_a := \lfloor (d_a - 1) / 2 \rfloor \ge 0$ and, for each $S \in \mathcal{F}_a$, the ball
$$B(S, r_a) := \left\{U \in \binom{[K_a]}{t_a} : |S \setminus U| \le r_a\right\}.$$
We claim that the balls $\{B(S, r_a) : S \in \mathcal{F}_a\}$ are pairwise disjoint. Indeed, if $U \in B(S, r_a) \cap B(T, r_a)$ for $S, T \in \mathcal{F}_a$, then $|S \setminus T| \le |S \setminus U| + |U \setminus T|$; since $|U| = |T| = t_a$, we have $|U \setminus T| = |T \setminus U| \le r_a$, hence $|S \setminus T| \le 2 r_a \le d_a - 1 < d_a$, forcing $S = T$. *(This disjointness is also machine-checked in Lean 4.36 using only standard axioms `[propext, Quot.sound]`: `BarrierTheorems.sphere_packing_balls_disjoint`.)*

Moreover, for every $a \in A_+$, since $K_{a-1} = \sum_{b=1}^{a-1} t_b \ge a - 1 \ge d_a > r_a$ and $t_a \ge d_a > r_a$, both $\binom{t_a}{r_a} \ge 1$ and $\binom{K_{a-1}}{r_a} \ge 1$. Counting sets $U \in B(S, r_a)$ with $|S \setminus U| = r_a$ (choose $r_a$ elements to remove from $S$ and $r_a$ elements to add from $[K_a] \setminus S$, which has size $K_a - t_a = K_{a-1}$) gives
$$|B(S, r_a)| \ge \binom{t_a}{r_a}\binom{K_{a-1}}{r_a} \ge \binom{K_{a-1}}{r_a}.$$
By pairwise disjointness, $|\mathcal{F}_a| \le \binom{K_a}{t_a} / \binom{K_{a-1}}{r_a}$ for every $a \in A_+$, and combining with (1) gives
$$N_s \le (2 m)^k \prod_{a \in A_+} \binom{K_{a-1}}{r_a}^{-1}. \tag{2}$$

List the elements of $A_+$ in increasing order as $b_1 < b_2 < \dots < b_m$. For $k \ge 10^4$, we have $m > 20 \cdot 100 / \sqrt{\log(10^4)} > 658$ (so in particular $m \ge 50$). Consider the upper half of indices $I := \{\lceil m / 2 \rceil, \dots, m\}$, which has cardinality $|I| = \lfloor m / 2 \rfloor + 1 \ge \frac{m + 1}{2}$. For every $i \in I$:
1. $b_i \ge i \ge \frac{m}{2}$, and therefore
   $$r_{b_i} = \left\lfloor \frac{d_{b_i} - 1}{2} \right\rfloor \ge \frac{d_{b_i} - 2}{2} \ge \frac{b_i - 5}{4} \ge \frac{m/2 - 5}{4} = \frac{m - 10}{8} \ge \frac{m}{10}$$
   (valid for all $m \ge 50$), while also $r_{b_i} \le \frac{d_{b_i} - 1}{2} \le \frac{b_i/2 - 1}{2} < \frac{b_i}{4}$.
2. Since $b_1 < \dots < b_{i-1} \le b_i - 1$ and $t_{b_j} \ge \frac{b_j - 1}{2} \ge \frac{j - 1}{2}$ for every $j \in \{1, \dots, i - 1\}$,
   $$K_{b_i - 1} \ge \sum_{j=1}^{i-1} t_{b_j} \ge \sum_{j=1}^{i-1} \frac{j - 1}{2} = \frac{(i - 1)(i - 2)}{4} \ge \frac{(m - 2)(m - 4)}{16} \ge \frac{m^2}{20}$$
   (valid for all $m \ge 30$, since $20(m^2 - 6m + 8) - 16 m^2 = 4(m^2 - 30m + 40) > 0$).

Let $I_{\mathrm{good}} := \{i \in I : b_i \le 9 k / m\}$. If strictly more than $m / 4$ indices $i \in I$ satisfied $b_i > 9 k / m$, then (using $m \le s \le k$)
$$\sum_{a=1}^s t_a \ge \sum_{i \in I \setminus I_{\mathrm{good}}} t_{b_i} > \frac{m}{4} \cdot \frac{9 k / m - 1}{2} = \frac{9}{8} k - \frac{m}{8} \ge k,$$
a contradiction. Thus $|I_{\mathrm{good}}| \ge |I| - \frac{m}{4} \ge \frac{m}{4}$.

For every $i \in I_{\mathrm{good}}$, combining items (1) and (2) with $b_i \le 9 k / m$ and $m > 20 \sqrt{k / \log k}$ yields
$$\frac{K_{b_i - 1}}{r_{b_i}} \ge \frac{m^2 / 20}{b_i / 4} = \frac{m^2}{5 b_i} \ge \frac{m^3}{45 k} > \frac{8000}{45} \frac{k^{1/2}}{(\log k)^{3/2}}.$$
For $k \ge 10^4$, the function $g(k) := k^{1/4} (\log k)^{-3/2}$ has derivative $\frac{k^{-3/4}}{(\log k)^{5/2}}(\frac{1}{4}\log k - \frac{3}{2}) > 0$ (since $\log(10^4) > 9.21 > 6$), and at $k = 10^4$ we have $\frac{8000}{45} g(10^4) > 63 > 1$. Hence $K_{b_i - 1} / r_{b_i} > k^{1/4}$ for every $i \in I_{\mathrm{good}}$.

Using $\binom{K_{b_i - 1}}{r_{b_i}} \ge (K_{b_i - 1} / r_{b_i})^{r_{b_i}} > k^{r_{b_i} / 4}$ for each $i \in I_{\mathrm{good}}$ and $\binom{K_{a-1}}{r_a} \ge 1$ for all other $a \in A_+$, we obtain
$$\log \prod_{a \in A_+} \binom{K_{a-1}}{r_a} \ge \sum_{i \in I_{\mathrm{good}}} \frac{r_{b_i}}{4} \log k \ge \frac{m}{4} \cdot \frac{m}{10} \cdot \frac{1}{4} \log k = \frac{1}{160} m^2 \log k.$$
Substituting into (2) and maximizing $\varphi(u) := k \log(2 u) - \frac{1}{160} u^2 \log k$ over $u > 0$ (unique critical point at $u^* = \sqrt{80 k / \log k}$):
$$\log N_s \le k \log(2 m) - \frac{1}{160} m^2 \log k \le \varphi(u^*) = k \log\!\left(\frac{2 \sqrt{80}}{\sqrt{e}} \sqrt{\frac{k}{\log k}}\right) < k \log\!\left(40 \sqrt{\frac{k}{\log k}}\right),$$
since $\frac{2\sqrt{80}}{\sqrt{e}} \approx 10.85 < 40$. Exponentiating completes the proof. $\square$

---

## 3. Auxiliary Remark on the $C_5$-Side Control (`verify_barriers.py`, Section 3)

In addition to machine-checking Theorems 1 and 2, `checks/verify_barriers.py` includes a finite computational verification ($q \in \{2, 3, 4, 5\}$) of the point-doubled projective plane incidence graph $G_q$ ($N = 3(q^2+q+1)$ vertices, $e = (q^2+q+1)(2q+3) = \Theta(N^{3/2})$ edges, $C_5$-free, with $100\%$ of edges contained in triangles) and of the two-step Shearer inequality $2e(G') \le \alpha^2 + \alpha(\Delta + 1)$ on benchmark $\{C_3, C_5\}$-free graphs. The $PG(2,q)$ construction is essentially due to **Bollobás–Győri (2008)** and is included strictly as an auxiliary control illustrating why triangle-edge deletion alone cannot break the $C_5$-side barrier; no novelty is claimed for it.

---

## References

- **[BG08]** B. Bollobás and E. Győri, *Pentagons vs. triangles*, Discrete Math. **308** (2008), 4332–4336.
- **[Dav26]** C. Davis (ed.), *Erdős #554 odd-cycle ratios (`triangle.md`, `five.md`, `audit.md`)*, `1337isnot1337/solved-conjectures` (Dec 2026).
- **[HYC26]** X. Huang, Y. Yang, and Y. Chen, *Improved upper bounds on multicolor Ramsey numbers of odd cycles*, arXiv:2608.01921 (Aug 2026).
- **[OAI26]** OpenAI, *Ten Advances in Frontier Mathematics*, Chapter 9 (Erdős #183, `openai/ten-proofs`, Aug 2026).
- **[Sor26]** J. Soriano, *Adaptive covers and multicolor triangle Ramsey bounds (`hcsgzd`)*, `juankysoriano/erdos-554-adaptive` (Dec 2026).
