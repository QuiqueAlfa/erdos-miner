# Sharp Upper Bound for Distinct-Exponent Erdős–Szekeres Products ($f^*(n)$)

- **Problem:** Erdős Problem #256 (distinct-exponent variant $f^*(n)$)
- **Author:** `QuiqueAlfa`

## Theorem

For every integer $n \ge 2$, let
$$f^*(n) := \inf_{1 \le a_1 < a_2 < \dots < a_n} \max_{|z|=1} \left| \prod_{j=1}^n (1 - z^{a_j}) \right|,$$
where the infimum is taken over strictly increasing tuples of positive integers $a_1 < a_2 < \dots < a_n$. (Since each product equals $1$ at $z = 0$, the maximum modulus principle gives $\max_{|z|=1}|\prod_{j=1}^n (1-z^{a_j})| \ge 1$, so $f^*(n) \ge 1$ and $\log f^*(n) \ge 0$ is finite.)
Then for **every** integer $n \ge 2$, there exists a subset $S \subset \{1, 2, \dots, 2n\}$ of exact cardinality $|S| = n$ such that
$$\log \max_{|z|=1} \left| \prod_{a \in S} (1 - z^a) \right| \le \sqrt{ \frac{\pi^2}{12}(2n + 1)\left(\log\bigl(\pi e n(3n+1)\bigr) + \frac{1}{2}\right) } + \log 2.$$
In particular, for every integer $n \ge 2$,
$$\log f^*(n) \le \sqrt{ \frac{\pi^2}{12}(2n + 1)\left(\log\bigl(\pi e n(3n+1)\bigr) + \frac{1}{2}\right) } + \log 2,$$
and asymptotically as $n \to \infty$,
$$\log f^*(n) \le \frac{\pi}{\sqrt{3}}\sqrt{n \log n} + O\!\left(\sqrt{\frac{n}{\log n}}\right).$$

*Remark.* This strictly improves the bound $\log f^*(n) \ll (n \log n)^{1/2} \log\log n$ of Bourgain and Chang (*J. Anal. Math.* 136 (2018), Proposition 1.1) by eliminating the $\log\log n$ factor, holds for every exact cardinality $n \ge 2$ with all exponents bounded by $2n$, and yields the explicit leading constant $\pi/\sqrt{3} \approx 1.8138$.

---

## Proof

The proof combines five completely self-contained lemmas.

### Lemma 1 (Fejér-paired random subset of exact cardinality $n$)
Fix an integer $n \ge 1$ and set $N := 2n + 1$. For $1 \le a \le 2n$, define the Fejér weights
$$w_a := 1 - \frac{a}{N} \in (0, 1).$$
Then:
1. $w_a + w_{N - a} = 1$ for every $1 \le a \le n$, and $\sum_{a=1}^{2n} w_a = n$.
2. For every $\phi \in \mathbb{R}$,
   $$\sum_{a=1}^{2n} w_a \cos(a\phi) = \frac{1}{2N}\left|\sum_{j=0}^{N-1} e^{ij\phi}\right|^2 - \frac{1}{2} \ge -\frac{1}{2}.$$
3. Let $\xi_1, \dots, \xi_n$ be independent Bernoulli random variables with $\mathbb{P}(\xi_a = 1) = w_a$ and $\mathbb{P}(\xi_a = 0) = 1 - w_a = w_{N - a}$. Set $\xi_{N - a} := 1 - \xi_a$ for $1 \le a \le n$, and define the random set
   $$S := \{a \in \{1, \dots, 2n\} : \xi_a = 1\}.$$
   Then every realization of $S$ contains exactly one element from each of the $n$ disjoint pairs $\{a, N - a\}$ ($1 \le a \le n$). Consequently, $S \subset \{1, \dots, 2n\}$ has exact cardinality $|S| = n$ deterministically, and the polynomial $P_S(z) := \prod_{a \in S}(1 - z^a)$ is nonzero with degree $D_S := \sum_{a \in S} a$ satisfying
   $$1 \le \frac{n(n+1)}{2} \le D_S \le \sum_{a=n+1}^{2n} a = \frac{n(3n+1)}{2} =: D_{\max}.$$

*Proof.*
(1) For $1 \le a \le n$, $w_a + w_{N-a} = (1 - a/N) + (1 - (N-a)/N) = 1$. Summing over $a = 1, \dots, n$ yields $\sum_{a=1}^{2n} w_a = n$.
(2) Expanding the square gives
$$\left|\sum_{j=0}^{N-1} e^{ij\phi}\right|^2 = \sum_{j=0}^{N-1}\sum_{\ell=0}^{N-1} e^{i(j-\ell)\phi} = N + 2\sum_{a=1}^{N-1}(N - a)\cos(a\phi).$$
Dividing by $2N$ yields $\frac{1}{2} + \sum_{a=1}^{2n} w_a \cos(a\phi) \ge 0$.
(3) Since $\{a, N-a\}$ ($1 \le a \le n$) partitions $\{1, \dots, 2n\}$ into $n$ disjoint two-element sets and $\xi_a + \xi_{N-a} = 1$, we have $|S| = n$ for all outcomes. Each factor $1 - z^a$ is nonzero of degree $a \ge 1$, so $P_S$ is nonzero of degree $D_S = \sum_{a \in S} a$, which is minimized by $\{1, \dots, n\}$ and maximized by $\{n+1, \dots, 2n\}$. $\square$

---

### Lemma 2 (Sign-definite Fourier expansion of $|1 - e^{i\phi}|^\lambda$)
Fix $\lambda \in (0, 2)$. Define the $2\pi$-periodic continuous even function $f_\lambda(\phi) := |1 - e^{i\phi}|^\lambda = (2\sin(\phi/2))^\lambda$ for $\phi \in [0, 2\pi]$, and its Fourier cosine coefficients
$$c_k(\lambda) := \frac{1}{2\pi}\int_0^{2\pi} (2\sin(\phi/2))^\lambda \cos(k\phi)\,d\phi \qquad (k \in \mathbb{Z}_{\ge 0}).$$
Then:
1. $c_0(\lambda) = \dfrac{\Gamma(1+\lambda)}{\Gamma(1+\lambda/2)^2} > 0$.
2. For every integer $k \ge 0$,
   $$\left(k + 1 + \frac{\lambda}{2}\right) c_{k+1}(\lambda) = \left(k - \frac{\lambda}{2}\right) c_k(\lambda).$$
3. $c_k(\lambda) < 0$ for every integer $k \ge 1$.
4. The series $\sum_{k=1}^\infty |c_k(\lambda)|$ converges with $2\sum_{k=1}^\infty |c_k(\lambda)| = c_0(\lambda)$, and for every $\phi \in \mathbb{R}$,
   $$|1 - e^{i\phi}|^\lambda = c_0(\lambda) - 2\sum_{k=1}^\infty |c_k(\lambda)| \cos(k\phi),$$
   with uniform and absolute convergence on $\mathbb{R}$.

*Proof.*
(1) Substituting $t = \phi/2$ and using symmetry about $t = \pi/2$ together with the Beta integral $B(x, y) = 2\int_0^{\pi/2} (\sin t)^{2x-1}(\cos t)^{2y-1}\,dt = \frac{\Gamma(x)\Gamma(y)}{\Gamma(x+y)}$ at $x = \frac{\lambda+1}{2}$, $y = \frac{1}{2}$ (with $\Gamma(1/2) = \sqrt{\pi}$):
$$c_0(\lambda) = \frac{2^\lambda}{\pi}\int_0^\pi (\sin t)^\lambda\,dt = \frac{2^{\lambda+1}}{\pi}\int_0^{\pi/2} (\sin t)^\lambda\,dt = \frac{2^\lambda}{\sqrt{\pi}}\frac{\Gamma\!\left(\frac{\lambda+1}{2}\right)}{\Gamma\!\left(\frac{\lambda}{2}+1\right)}.$$
By Legendre's duplication formula $\Gamma(z)\Gamma(z + \frac{1}{2}) = 2^{1-2z}\sqrt{\pi}\,\Gamma(2z)$ at $z = \frac{\lambda+1}{2}$, we have $\Gamma(\frac{\lambda+1}{2})\Gamma(\frac{\lambda}{2}+1) = 2^{-\lambda}\sqrt{\pi}\,\Gamma(\lambda+1)$, whence $c_0(\lambda) = \frac{\Gamma(1+\lambda)}{\Gamma(1+\lambda/2)^2} > 0$.

(2) For $k \ge 0$, consider $g(\phi) := (2\sin(\phi/2))^{\lambda+1}\cos((k + \frac{1}{2})\phi)$ on $[0, 2\pi]$. Since $\lambda > 0$, the derivative
$$g'(\phi) = (\lambda+1)(2\sin(\phi/2))^\lambda \cos(\phi/2)\cos\!\left((k+\tfrac{1}{2})\phi\right) - \left(k+\tfrac{1}{2}\right)(2\sin(\phi/2))^{\lambda+1}\sin\!\left((k+\tfrac{1}{2})\phi\right)$$
vanishes continuously as $\phi \to 0^+$ and $\phi \to 2\pi^-$, so $g \in C^1([0, 2\pi])$ with $g(0) = g(2\pi) = 0$. Applying the trigonometric identities
$$\cos(\phi/2)\cos\!\left((k+\tfrac{1}{2})\phi\right) = \frac{\cos(k\phi) + \cos((k+1)\phi)}{2}, \qquad 2\sin(\phi/2)\sin\!\left((k+\tfrac{1}{2})\phi\right) = \cos(k\phi) - \cos((k+1)\phi),$$
and integrating $g'(\phi)$ over $[0, 2\pi]$ gives
$$0 = \frac{1}{2\pi}\int_0^{2\pi} g'(\phi)\,d\phi = \frac{\lambda+1}{2}\bigl(c_k(\lambda) + c_{k+1}(\lambda)\bigr) - \left(k + \frac{1}{2}\right)\bigl(c_k(\lambda) - c_{k+1}(\lambda)\bigr).$$
Rearranging gives $(k + 1 + \lambda/2) c_{k+1}(\lambda) = (k - \lambda/2) c_k(\lambda)$.

(3) Since $c_0(\lambda) > 0$ and $\lambda \in (0, 2)$, setting $k = 0$ gives $c_1(\lambda) = -\frac{\lambda/2}{1+\lambda/2} c_0(\lambda) < 0$. For every $k \ge 1$, both $k - \lambda/2 > 0$ and $k + 1 + \lambda/2 > 0$, so induction gives $c_k(\lambda) < 0$ for all $k \ge 1$.

(4) Because $c_k(\lambda) < 0$ for all $k \ge 1$, the recurrence in (2) becomes
$$\left(k + \frac{\lambda}{2}\right)|c_k(\lambda)| - \left(k + 1 + \frac{\lambda}{2}\right)|c_{k+1}(\lambda)| = \lambda |c_k(\lambda)| \qquad (k \ge 1).$$
Summing from $k = 1$ to $K$ telescopes:
$$\lambda \sum_{k=1}^K |c_k(\lambda)| = \left(1 + \frac{\lambda}{2}\right)|c_1(\lambda)| - \left(K + 1 + \frac{\lambda}{2}\right)|c_{K+1}(\lambda)| \le \left(1 + \frac{\lambda}{2}\right)|c_1(\lambda)| = \frac{\lambda}{2} c_0(\lambda).$$
Dividing by $\lambda > 0$ and letting $K \to \infty$ proves $\sum_{k=1}^\infty |c_k(\lambda)| \le \frac{1}{2} c_0(\lambda) < \infty$. Since $f_\lambda$ is continuous, even, and $2\pi$-periodic with absolutely summable Fourier coefficients, its Fourier series converges uniformly and absolutely to $f_\lambda(\phi)$ for all $\phi \in \mathbb{R}$. Setting $\phi = 0$ (where $f_\lambda(0) = 0$) yields $2\sum_{k=1}^\infty |c_k(\lambda)| = c_0(\lambda)$. $\square$

---

### Lemma 3 (Explicit quadratic bound on $c_0(\lambda)$)
For every $\lambda \in (0, 81/100]$,
$$c_0(\lambda) \le 1 + \frac{\pi^2}{24}\lambda^2.$$

*Proof.*
For $|x| < 1$, the standard Maclaurin series of $\log \Gamma(1+x)$ is
$$\log\Gamma(1+x) = -\gamma x + \sum_{m=2}^\infty \frac{(-1)^m \zeta(m)}{m} x^m.$$
Hence, for every $\lambda \in (0, 1)$,
$$\log c_0(\lambda) = \log\Gamma(1+\lambda) - 2\log\Gamma(1+\lambda/2) = \sum_{m=2}^\infty (-1)^m u_m \lambda^m, \qquad u_m := \frac{\zeta(m)}{m}(1 - 2^{1-m}) > 0.$$
We claim that $u_{m+1} < u_m$ for all integers $m \ge 2$. Indeed, by induction $m + 2 \le 2^m$ for all $m \ge 2$ (base $m=2$: $4 \le 4$; step: $(m+1)+2 \le 2^m + 1 < 2^{m+1}$), which rearranges to
$$m(1 - 2^{-m}) \le (m+1)(1 - 2^{1-m}), \qquad \text{hence} \qquad \frac{1 - 2^{-m}}{m+1} \le \frac{1 - 2^{1-m}}{m}.$$
Since $\zeta(m+1) < \zeta(m)$ for all $m \ge 2$, multiplying these inequalities yields $u_{m+1} < u_m$.

Therefore, for every $\lambda \in (0, 1)$, the sequence $(u_m \lambda^m)_{m \ge 2}$ is positive, strictly decreasing, and tends to $0$. By the alternating series bound, letting $x := \log c_0(\lambda)$, we have
$$0 < u_2 \lambda^2 - u_3 \lambda^3 \le x \le u_2 \lambda^2 - u_3 \lambda^3 + u_4 \lambda^4 \le u_2 \lambda^2.$$
Note that $u_2 = \frac{\zeta(2)}{2}\cdot\frac{1}{2} = \frac{\pi^2}{24} < 0.4113$, so for $\lambda \in (0, 0.81]$ we have $0 < x < 0.4113 \cdot 0.6561 < 0.27 < 1$. For any $x \in [0, 1]$,
$$e^x = 1 + x + x^2\sum_{r=2}^\infty \frac{x^{r-2}}{r!} \le 1 + x + x^2\sum_{r=2}^\infty \frac{1}{r!} = 1 + x + (e - 2)x^2.$$
Applying this to $x = \log c_0(\lambda) \le u_2 \lambda^2$ gives
$$c_0(\lambda) = e^x \le 1 + u_2\lambda^2 - u_3\lambda^3 + \bigl(u_4 + (e - 2)u_2^2\bigr)\lambda^4.$$
We verify the elementary bounds:
- $u_2 = \frac{\pi^2}{24} < 0.4113$,
- $\zeta(3) > \sum_{k=1}^8 k^{-3} + \int_9^\infty t^{-3}\,dt > 1.1951 + 0.0061 = 1.2012$, so $u_3 = \frac{3}{4}\cdot\frac{\zeta(3)}{3} = \frac{\zeta(3)}{4} > 0.3003$,
- $u_4 = \frac{7}{8}\cdot\frac{\pi^4}{360} = \frac{7\pi^4}{2880} < \frac{7 \cdot 97.41}{2880} < 0.2368$,
- $(e - 2) u_2^2 < 0.7183 \cdot (0.4113)^2 < 0.1216$.

Thus $u_4 + (e-2)u_2^2 < 0.3584$, and for every $\lambda \in (0, 0.81]$,
$$-u_3\lambda^3 + \bigl(u_4 + (e-2)u_2^2\bigr)\lambda^4 < \lambda^3(-0.3003 + 0.3584 \cdot 0.81) < -0.00999\,\lambda^3 < 0.$$
Consequently, $c_0(\lambda) \le 1 + u_2\lambda^2 = 1 + \frac{\pi^2}{24}\lambda^2$. $\square$

---

### Lemma 4 (Uniform pointwise fractional-moment bound)
For every integer $n \ge 1$, every $\theta \in \mathbb{R}$, and every $\lambda \in (0, 81/100]$, the Fejér-paired random subset $S \subset \{1, \dots, 2n\}$ of Lemma 1 satisfies
$$\mathbb{E}\!\left[\,|P_S(e^{i\theta})|^\lambda\,\right] \le \exp\!\left( \frac{\pi^2}{24}\left(n + \frac{1}{2}\right)\lambda^2 + \frac{1}{2} \right).$$

*Proof.*
Let $N = 2n + 1$. For each $a \in \{1, \dots, n\}$, define the nonnegative random variable
$$X_a := \begin{cases} |1 - e^{ia\theta}|^\lambda & \text{if } \xi_a = 1, \\ |1 - e^{i(N-a)\theta}|^\lambda & \text{if } \xi_a = 0. \end{cases}$$
Because $\xi_1, \dots, \xi_n$ are mutually independent and $S$ selects $a$ when $\xi_a = 1$ and $N - a$ when $\xi_a = 0$, the random variables $X_1, \dots, X_n$ are mutually independent and satisfy $|P_S(e^{i\theta})|^\lambda = \prod_{a=1}^n X_a$ (for all $\theta \in \mathbb{R}$, including zeros on the unit circle, since $0^\lambda = 0$ for $\lambda > 0$). Taking expectations gives
$$\mathbb{E}\!\left[\,|P_S(e^{i\theta})|^\lambda\,\right] = \prod_{a=1}^n \mathbb{E}[X_a] = \prod_{a=1}^n \Bigl( w_a |1 - e^{ia\theta}|^\lambda + w_{N-a}|1 - e^{i(N-a)\theta}|^\lambda \Bigr).$$
For each $a \in \{1, \dots, n\}$, since $w_a + w_{N-a} = 1$, applying the elementary inequality $1 + t \le e^t$ (valid for all $t \in \mathbb{R}$) yields
$$w_a |1 - e^{ia\theta}|^\lambda + w_{N-a}|1 - e^{i(N-a)\theta}|^\lambda \le \exp\!\Bigl( w_a(|1 - e^{ia\theta}|^\lambda - 1) + w_{N-a}(|1 - e^{i(N-a)\theta}|^\lambda - 1) \Bigr).$$
Since every factor on the left is nonnegative, multiplying over $a = 1, \dots, n$ gives
$$\mathbb{E}\!\left[\,|P_S(e^{i\theta})|^\lambda\,\right] \le \exp\!\left( \sum_{a=1}^{2n} w_a\bigl(|1 - e^{ia\theta}|^\lambda - 1\bigr) \right).$$
Substituting the uniformly and absolutely convergent Fourier expansion of Lemma 2(4) and interchanging the finite sum over $a$ with the infinite sum over $k$ yields
$$\sum_{a=1}^{2n} w_a\bigl(|1 - e^{ia\theta}|^\lambda - 1\bigr) = \left(\sum_{a=1}^{2n} w_a\right)\bigl(c_0(\lambda) - 1\bigr) - 2\sum_{k=1}^\infty |c_k(\lambda)| \sum_{a=1}^{2n} w_a \cos(k a \theta).$$
By Lemma 1(1)–(2), $\sum_{a=1}^{2n} w_a = n$ and $\sum_{a=1}^{2n} w_a \cos(k a \theta) \ge -\frac{1}{2}$ for every $k \ge 1$. Since $|c_k(\lambda)| > 0$ and $2\sum_{k=1}^\infty |c_k(\lambda)| = c_0(\lambda)$ by Lemma 2(4), it follows that
$$\sum_{a=1}^{2n} w_a\bigl(|1 - e^{ia\theta}|^\lambda - 1\bigr) \le n\bigl(c_0(\lambda) - 1\bigr) + \frac{1}{2} c_0(\lambda).$$
Finally, by Lemma 3, for $\lambda \in (0, 0.81]$ we have $c_0(\lambda) \le 1 + \frac{\pi^2}{24}\lambda^2$, hence
$$n\bigl(c_0(\lambda) - 1\bigr) + \frac{1}{2} c_0(\lambda) \le \frac{\pi^2}{24} n \lambda^2 + \frac{1}{2} + \frac{\pi^2}{48}\lambda^2 = \frac{\pi^2}{24}\left(n + \frac{1}{2}\right)\lambda^2 + \frac{1}{2}. \qquad \square$$

---

### Lemma 5 (From $L^\lambda$ circle average to $L^\infty$ norm)
Let $P(z) = \sum_{k=0}^D b_k z^k \in \mathbb{C}[z]$ be a nonzero polynomial of degree $D \ge 1$, let $M := \max_{|z|=1} |P(z)| > 0$, and let $\lambda > 0$. Then
$$M^\lambda \le 2\pi e D \cdot 2^\lambda \cdot \frac{1}{2\pi}\int_0^{2\pi} |P(e^{i\theta})|^\lambda\,d\theta.$$

*Proof.*
Let $Q(w) := \sum_{k=0}^D b_k w^{D-k}$ be the reversed polynomial, so $Q(w) = w^D P(1/w)$ for $w \neq 0$. For $|w| = 1$ we have $|Q(w)| = |P(1/w)| \le M$, so by the maximum modulus principle $|Q(w)| \le M$ for all $|w| \le 1$. Setting $z = 1/w$ gives $|P(z)| \le |z|^D M$ for all $|z| \ge 1$, while $|P(z)| \le M$ for $|z| \le 1$. In particular, on the closed disk $|w| \le 1 + 1/D$,
$$|P(w)| \le \left(1 + \frac{1}{D}\right)^D M < e M.$$
For any $z_0$ with $|z_0| = 1$, the circle $|w - z_0| = 1/D$ lies inside $|w| \le 1 + 1/D$, so Cauchy's integral formula for the derivative gives
$$|P'(z_0)| = \left|\frac{1}{2\pi i}\oint_{|w-z_0|=1/D} \frac{P(w)}{(w - z_0)^2}\,dw\right| \le \frac{e M}{1/D} = e D M.$$
Now choose $\theta_0 \in [0, 2\pi)$ such that $|P(e^{i\theta_0})| = M$. For every $\theta$ in the interval $I := [\theta_0 - \frac{1}{2eD}, \theta_0 + \frac{1}{2eD}]$,
$$M - |P(e^{i\theta})| \le |P(e^{i\theta_0}) - P(e^{i\theta})| = \left|\int_{\theta_0}^\theta i e^{it} P'(e^{it})\,dt\right| \le e D M |\theta - \theta_0| \le \frac{M}{2},$$
so $|P(e^{i\theta})| \ge M/2$. Since $D \ge 1$, the interval $I$ has length $\frac{1}{eD} < 2\pi$; by $2\pi$-periodicity,
$$\frac{1}{2\pi}\int_0^{2\pi} |P(e^{i\theta})|^\lambda\,d\theta \ge \frac{1}{2\pi}\int_I |P(e^{i\theta})|^\lambda\,d\theta \ge \frac{1}{2\pi e D}\left(\frac{M}{2}\right)^\lambda.$$
Rearranging gives the claim. $\square$

---

### Completion of the Proof of the Theorem

For any real $x \ge 2$, define
$$L(x) := \log\bigl(\pi e x(3x+1)\bigr) + \frac{1}{2}, \qquad C(x) := \sqrt{\frac{\pi^2}{12}(2x+1)L(x)} + \log 2.$$

**Case 1: $n \ge 41$.**
Let $S \subset \{1, \dots, 2n\}$ be the Fejér-paired random set of Lemma 1, and let $M_S := \max_{|z|=1}|P_S(z)|$. Every outcome $S$ has $|S| = n$, $P_S \not\equiv 0$ (hence $M_S > 0$), and degree $1 \le D_S \le D_{\max} = \frac{n(3n+1)}{2}$, so $2\pi e D_S \le \pi e n(3n+1)$. Applying Lemma 5 to each of the $2^n$ outcomes $S$, taking the finite expectation (which commutes with the integral over $[0, 2\pi]$), and applying Lemma 4 yields, for every $\lambda \in (0, 0.81]$,
$$\mathbb{E}\bigl[M_S^\lambda\bigr] \le \pi e n(3n+1)\cdot 2^\lambda \cdot \frac{1}{2\pi}\int_0^{2\pi} \mathbb{E}\!\left[\,|P_S(e^{i\theta})|^\lambda\,\right] d\theta \le \pi e n(3n+1)\cdot 2^\lambda \cdot \exp\!\left(\frac{\pi^2}{24}\left(n+\frac{1}{2}\right)\lambda^2 + \frac{1}{2}\right).$$
Hence there exists at least one realization $S \subset \{1, \dots, 2n\}$ with $|S| = n$ satisfying $0 < M_S^\lambda \le \mathbb{E}[M_S^\lambda]$. Taking $\frac{1}{\lambda}\log$ gives
$$\log M_S \le \frac{L(n)}{\lambda} + A(n)\lambda + \log 2, \qquad \text{where } A(n) := \frac{\pi^2}{24}\left(n + \frac{1}{2}\right) = \frac{\pi^2}{48}(2n + 1).$$
Now set
$$\lambda^*(n) := \sqrt{\frac{L(n)}{A(n)}}.$$
We check that $\lambda^*(n) \le 0.81$ for all $n \ge 41$: this is equivalent to $h(n) \ge 0$, where
$$h(x) := (0.81)^2 A(x) - L(x) = \frac{6561\,\pi^2}{240000}\left(x + \frac{1}{2}\right) - \log\bigl(\pi e x(3x+1)\bigr) - \frac{1}{2}.$$
For $x \ge 41$, since $\frac{6561\pi^2}{240000} > 0.2698$, the derivative satisfies
$$h'(x) = \frac{6561\pi^2}{240000} - \frac{1}{x} - \frac{3}{3x+1} > 0.2698 - \frac{2}{41} > 0.221 > 0,$$
and at $x = 41$,
$$0.2698 \cdot 41.5 > 11.196 > 11.179 > \log(\pi e \cdot 41 \cdot 124) + \frac{1}{2} = L(41).$$
Thus $h(n) > 0$ and $\lambda^*(n) \in (0, 0.81]$ for all $n \ge 41$. Substituting $\lambda = \lambda^*(n)$ yields
$$\log M_S \le 2\sqrt{A(n)L(n)} + \log 2 = \sqrt{4\cdot \frac{\pi^2}{48}(2n+1)L(n)} + \log 2 = \sqrt{\frac{\pi^2}{12}(2n+1)L(n)} + \log 2 = C(n).$$

**Case 2: $2 \le n \le 40$.**
Take the explicit set $S = \{1, 2, \dots, n\} \subset \{1, \dots, 2n\}$ of cardinality $n$. For every $|z| = 1$, $|1 - z^a| \le 2$, so $\log M_S \le n \log 2$.
We verify that $C(x) - x\log 2 > 0$ for all $x \in [2, 40]$. On $[2, \infty)$, both $f(x) := 2x + 1$ and $L(x)$ are strictly positive ($f(x) \ge 5$, $L(x) \ge L(2) > 5.28$) and concave ($f''(x) = 0$ and $L''(x) = -x^{-2} - 9(3x+1)^{-2} < 0$). The geometric mean $\sqrt{f(x)L(x)}$ is therefore concave on $[2, \infty)$: for any $x, y \ge 2$ and $t \in [0, 1]$, concavity of $f, L$ and Cauchy–Schwarz give
$$\sqrt{f(tx+(1-t)y)L(tx+(1-t)y)} \ge \sqrt{\bigl(tf(x)+(1-t)f(y)\bigr)\bigl(tL(x)+(1-t)L(y)\bigr)} \ge t\sqrt{f(x)L(x)} + (1-t)\sqrt{f(y)L(y)}.$$
Hence $C(x) - x\log 2$ is concave on $[2, 40]$, so it suffices to check both endpoints:
- At $x = 2$: $L(2) = \log(14\pi e) + \frac{1}{2} > 5.28$, so $C(2) > \sqrt{\frac{\pi^2}{12}\cdot 5 \cdot 5.28} + \log 2 > 5.35 > 1.39 > 2\log 2$.
- At $x = 40$: $L(40) = \log(\pi e \cdot 40 \cdot 121) + \frac{1}{2} > 11.129$, so $C(40) > \sqrt{\frac{\pi^2}{12}\cdot 81 \cdot 11.129} + \log 2 > 27.92 > 27.73 > 40\log 2$.

Thus $\log f^*(n) \le \log M_S \le C(n)$ for **every** integer $n \ge 2$.

**Asymptotic form.**
As $n \to \infty$, $L(n) = 2\log n + \log(3\pi) + \frac{3}{2} + O(1/n)$ and $2n + 1 = 2n(1 + O(1/n))$, so
$$\frac{\pi^2}{12}(2n+1)L(n) = \frac{\pi^2}{3}\,n\log n \left(1 + \frac{\log(3\pi) + 3/2}{2\log n} + O\!\left(\frac{1}{n}\right)\right).$$
Taking square roots and adding $\log 2$ gives
$$C(n) = \frac{\pi}{\sqrt{3}}\sqrt{n\log n} + O\!\left(\sqrt{\frac{n}{\log n}}\right). \qquad \blacksquare$$
