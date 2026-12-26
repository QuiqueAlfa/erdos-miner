# Erdős Problem #589 — Sharp Upper Bounds $g(N) = O(N^{5/6}(\log N)^{1/6})$, $f(N, s) = O(N^{5/6}/\sqrt{s})$, and Exact Order of $\alpha([n]^3_p)$

- **Problem:** [Erdős Problem #589](https://www.erdosproblems.com/589) (General-position subsets inside planar point sets with no four points collinear)
- **Author:** `QuiqueAlfa`
- **Status:** Partial result — strict unconditional asymptotic improvements over Balogh–Solymosi (*Discrete Analysis* 2018:16) and Balogh–Clemen–Dumitrescu–Liu (*European J. Combin.* 139, 2027; arXiv:2412.14287v3), plus exact log-free order of $\alpha([n]^3_p)$ and exact resolution of the true size of the Balogh–Solymosi random construction. Determining the exact asymptotic order of $g(N)$ between $\Omega(\sqrt{N\log N})$ (Füredi 1991) and $O(N^{5/6}(\log N)^{1/6})$ remains open.
- **Verification:** Independent blind Python standard-library verifier (`100%` of exact positive/negative controls, including 205/205 blind deterministic container reconstructions, exact $Q_4, Q_5$ counts, and exact $\mathbb{F}_q^3$ paraboloid checks) + pure Lean 4.36 formalization (`0 sorry`, standard axioms only) + two independent read-only blind adversarial review rounds (`APROBADO`, zero logical gaps).

---

## Main Theorems

For integers $N \ge 3$ and $s \ge 3$, let $f(N, s)$ be the maximum integer such that every set of $N$ points in $\mathbb{R}^2$ with at most $s$ collinear points contains a general-position subset (no $3$ collinear) of size $f(N, s)$. In particular, $g(N) := f(N, 3)$ is the function of Erdős Problem #589. For $R \subseteq \mathbb{R}^d$, let $\alpha(R)$ denote the maximum size of a subset of $R$ with no three collinear points, and let $[n]^3_p$ denote the $p$-random subset of $\{1, \dots, n\}^3$.

1. **Theorem 1 (Log-free exact order of $\alpha([n]^3_p)$):** There exist absolute constants $0 < c_1 < c_2$ and $n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and $p = p(n) \in (0, 1]$ with $p n^3 \to \infty$, w.h.p.
   $$c_1 \min(p n^3,\; p^{1/3} n^2) \le \alpha([n]^3_p) \le c_2 \min(p n^3,\; p^{1/3} n^2),$$
   with upper-tail failure probability $\le \exp(-\Omega(p^{1/3} n^2))$ for $p \ge n^{-3/2}$.
2. **Theorem 2 (Strict new global upper bound for Erdős #589):** There exists an absolute constant $C > 0$ such that for all integers $N \ge 2$,
   $$g(N) = f(N, 3) \le C\, N^{5/6} (\log N)^{1/6}.$$
3. **Theorem 3 (Complete elimination of $N^{o(1)}$ and all logs for $s \ge 4$):** There exists an absolute constant $C' > 0$ such that for all $N \ge 4$ and all $4 \le s \le N^{1/3}$,
   $$f(N, s) \le C'\, \frac{N^{5/6}}{\sqrt{s}}$$
   uniformly in $N$ and $s$. In particular, for planar sets with no $5$ collinear points, $f(N, 4) = O(N^{5/6})$ with no logarithmic factor.
4. **Theorem 4 (Exact order of random constructions in $[n]^3$):**
   - For the original Balogh–Solymosi construction ($p = n^{-1}(\log n)^{-1/2}$), $N = \Theta(n^2(\log n)^{-1/2})$ and **$\alpha(R_{\mathrm{BS}}) = \Theta(N^{5/6}(\log N)^{1/4})$** w.h.p. — settling Balogh and Solymosi's explicit question on the true exponent/order of their random point set.
   - At the Theorem 2 threshold ($p = \frac{1}{10}n^{-1}(\log n)^{-1/3}$), $\alpha(R_{\mathrm{umb}}) = \Theta(N^{5/6}(\log N)^{1/6})$ w.h.p.; for $4 \le s \le n/20$ and $p = \frac{s}{20n}$, any dense surviving subset $R_s \subseteq [n]^3_p$ ($|R_s| \ge \frac{1}{2} p n^3$) satisfies $\alpha(R_s) = \Theta(N^{5/6}/\sqrt{s})$ w.h.p.
   - More generally, any no-4-collinear subset $R \subseteq [n]^3_p$ ($p \ge n^{-3/2}$) with $|R| \ge \frac{1}{2} p n^3$ forces $p n \le 6$ and satisfies $\alpha(R) = \Omega(|R|^{5/6})$ w.h.p. (and $\Omega(|R|^{5/6}(\log |R|)^{1/6})$ throughout $p \le C n^{-1}(\log n)^{-1/3}$).

---

## Comparison with Prior Literature & Method

- **Balogh & Solymosi** (*Discrete Analysis* 2018:16; arXiv:1704.05089): proved $g(N) \le N^{5/6 + o(1)}$ and explicitly asked whether $5/6$ is the true exponent for their random set $R_{\mathrm{BS}}$. Theorem 2 eliminates the $N^{o(1)}$ factor down to $(\log N)^{1/6}$, and Theorem 4 proves $\alpha(R_{\mathrm{BS}}) = \Theta(N^{5/6}(\log N)^{1/4})$ w.h.p.
- **Balogh, Clemen, Dumitrescu & Liu** (*European J. Combin.* 139 (2027), 104442; arXiv:2412.14287v3): proved $f(N, s) = O(N^{5/6 + o(1)}/\sqrt{s})$ for $3 \le s \le N^{1/3}$. Theorem 3 removes the entire $N^{o(1)}$ factor (and all logs) for every $4 \le s \le N^{1/3}$ with a uniform absolute constant.
- **Füredi** (*SIAM J. Discrete Math.* 4 (1991), 196–199): established the standing lower bound $g(N) = \Omega(\sqrt{N\log N})$ (not changed here).
- **Concurrent AI preprint note:** `hexagon:2612.07591v1` (2026-12-25, unrefereed) removes the log in an intermediate collinear-triple supersaturation lemma in $[n]^d$ and explicitly notes that it does not improve Balogh–Solymosi's bound on $g(N)$ or study $\alpha([n]^3_p)$ or $f(N, s)$.
- **Self-contained proof:** Zero black-box container theorems and zero dependence on unrefereed preprints. Combines (i) log-free linear almost-regular supersaturation via primitive vectors in $[M, 2M]\times[-M, M]^2$, (ii) a self-contained two-phase one-step container lemma with upward induction along the fingerprint tree where $\sum_j (\log\lambda_j)/\sqrt{\lambda_j}$ converges without accumulating $\log n$, (iii) exact lower bounds via translated paraboloids $z - v_z \equiv (x - v_x)^2 + (y - v_y)^2 \pmod q$ for primes $q \equiv 3 \pmod 4$, and (iv) exact $(s+1)$-collinear tuple counts where $\sum k^{2-s}$ converges to $\le \pi^2/6$ for all $s \ge 4$.

---

## Files in This Directory

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof (Spanish original audited verbatim in blind review; Theorems 1–4 and Lemmas 2.1–5.3).
- [`lean/Paraboloid589.lean`](lean/Paraboloid589.lean) — Pure Lean 4.36 (no Mathlib) formalization of the translated-paraboloid no-three-collinear lemma over any integral domain with $a^2 + b^2 = 0 \Rightarrow a = b = 0$ and concrete finite-field instances $\mathbb{F}_3, \mathbb{F}_7, \mathbb{F}_{11}$ (`0 sorry`, standard axioms only).
- [`checks/verify_589.py`](checks/verify_589.py) — Independent Python standard-library verifier covering Lemmas 2.1, 2.2, 3.1 (205/205 blind container reconstructions + $\Delta_2 = 2$ negative control), Prop. 3.2 constants, Lemma 4.1 (exhaustive $q \in \{3,7,11,19\}$ + negative controls $q \in \{5,13\}$ + exact $\widetilde{S}_v$ counts), and Lemma 5.1 ($Q_4, Q_5$ exact counts and exponent checks).
- [`REPRODUCE.md`](REPRODUCE.md) — Exact reproduction commands and verification summary.

---

## AI Disclosure & Audit Trail

- **Proof discovery & drafting:** Assisted by Gemini (`gemini-4-neon`, high reasoning).
- **Independent blind adversarial review:** Two full read-only review rounds in fresh threads by Claude Opus (`claude-opus-5-6`, high reasoning); Round 1 (`APROBADO_CON_REPARACIONES_MENORES`, zero blockers) requested 4 minor clarifications (M1–M4); Round 2 verified all repairs with zero mathematical gaps and issued verdict **`APROBADO`**.
- **Independent verification & Lean formalization:** DeepSeek (`deepseek-v4.1-flash`, max reasoning) built the blind Python verifier and pure Lean 4.36 module directly from the mathematical specification; all final files were audited and re-executed cleanly by the author before publication.
