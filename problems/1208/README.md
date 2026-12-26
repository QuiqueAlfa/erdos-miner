# Erdős Problem #1208 — Polynomial Improvement $F_d(n) \gg_{d,\varepsilon} n^{\frac{2}{6d - 7} - \varepsilon}$ in All Dimensions $d \ge 3$

- **Problem:** [Erdős Problem #1208](https://www.erdosproblems.com/1208) (Largest subset with all pairwise distances distinct in $\mathbb{R}^d$)
- **Author:** `QuiqueAlfa`
- **Status:** Partial result — strict unconditional polynomial exponent improvement over the 2015 lower bound of Conlon–Fox–Gasarch–Harris–Ulrich–Zbarsky ($F_d(n) \gg_d n^{\frac{1}{3d-3}}(\log n)^{\frac{1}{3}-\frac{2}{3d-3}}$, $F_3(n) \gg n^{1/6}$) in **every dimension $d \ge 3$**, using only classical peer-reviewed results (Komlós–Sulyok–Szemerédi 1975, Charalambides 2013, and Basit–Sheffer 2014). Determining the exact asymptotic order of $F_d(n)$ remains open.
- **Verification:** Independent blind pure Lean 4.36 formalization (`0 sorry`, 7 main theorems, standard axioms only) + standard-library-only exact `Fraction` Python verifier (`Checks A–D`, positive and negative controls) + read-only blind adversarial review (`VALID`).

---

## Main Theorems

For $d \ge 2$ and $n \ge 1$, let $F_d(n)$ be the largest integer $t$ such that every set $P \subset \mathbb{R}^d$ of $n$ points contains a subset $A \subseteq P$ of size $t$ with all $\binom{t}{2}$ pairwise Euclidean distances distinct. For $k \ge 2$, let $s_k(t)$ denote the smallest $n$ such that every $n$-point subset of the unit $k$-sphere $\mathbb{S}^k \subset \mathbb{R}^{k+1}$ contains $t$ points with all pairwise distances distinct, and let $H_d(t) := \min\{n : F_d(n) \ge t\}$.

1. **Theorem 1 ($\mathbb{R}^3$ and $\mathbb{S}^3$):** For every $\varepsilon > 0$, there exist constants $c_\varepsilon, C_\varepsilon > 0$ such that for all integers $n, t \ge 1$:
   $$F_3(n) \ge c_\varepsilon \, n^{\frac{2}{11} - \varepsilon}, \qquad s_3(t) \le C_\varepsilon \, t^{\frac{11}{2} + \varepsilon}.$$
2. **Theorem 2 (All dimensions $d \ge 3$):** For every integer $d \ge 3$ and every $\varepsilon > 0$, there exist constants $c_{d,\varepsilon}, C_{d,\varepsilon} > 0$ such that for all integers $n, t \ge 1$:
   $$s_d(t) \le C_{d,\varepsilon} \, t^{3d - \frac{7}{2} + \varepsilon}, \qquad H_d(t) \le C_{d,\varepsilon} \, t^{3d - \frac{7}{2} + \varepsilon}, \qquad F_d(n) \ge c_{d,\varepsilon} \, n^{\frac{2}{6d - 7} - \varepsilon}.$$

---

## Comparison with Prior Literature & Method

| Dimension | Previous Lower Bound (CFGHUZ 2015) | This Work (Theorems 1–2) | Gain |
|---|---|---|---|
| $d = 3$ | $n^{1/6} \approx n^{0.1667}$ | **$n^{2/11 - \varepsilon} \approx n^{0.1818 - \varepsilon}$** | $+1/66 \approx +0.0152$ |
| $d = 4$ | $n^{1/9}(\log n)^{1/9} \approx n^{0.1111}$ | **$n^{2/17 - \varepsilon} \approx n^{0.1176 - \varepsilon}$** | $+1/153$ |
| $d = 5$ | $n^{1/12}(\log n)^{1/6} \approx n^{0.0833}$ | **$n^{2/23 - \varepsilon} \approx n^{0.0870 - \varepsilon}$** | $+1/276$ |
| General $d \ge 3$ | $n^{\frac{1}{3d-3}}(\log n)^{\frac{1}{3}-\frac{2}{3d-3}}$ | **$n^{\frac{2}{6d-7} - \varepsilon} = n^{\frac{1}{3d-3.5} - \varepsilon}$** | Polynomial for all $d \ge 3$ |

- **External theorems used (all classical, peer-reviewed, zero unrefereed 2026 dependencies):**
  1. Komlós–Sulyok–Szemerédi (*Acta Math. Acad. Sci. Hungar.* 26, 1975, 113–121) — lifted to lines and circles in $\mathbb{R}^d$ via a self-contained balanced base-$B$ Freiman 2-isomorphism (Lemma 3.1).
  2. Charalambides (*J. Geom.* 104(3), 2013, 439–442, Propositions 2.1 and 3.1) — $\Omega(m^{1/3}/\log m)$ on planes and 2-spheres (used with a $1/66$ exponent margin).
  3. Basit–Sheffer (*J. Comput. Geom.* 5(1), 2014, 284–302, Theorem 1.2; DOI `10.20382/jocg.v5i1a14`) — point-sphere incidences for $k$-non-degenerate spheres in $\mathbb{R}^3$.
- **Key mechanism:** Combining antipode removal and stereographic projection $\pi_N : \mathbb{S}^3 \setminus \{N\} \to \mathbb{R}^3$ (where any circle contained in $q$ projected spheres pulls back to a circle $C \subset \mathbb{S}^3$ whose equidistant centers lie on the orthogonal great circle $C^\perp$, yielding $\ell$-non-degeneracy), Basit–Sheffer gives a dyadic distance-multiplicity tail bound $M(t) \ll n_1^{6+4\varepsilon'}\ell/t^4$ and quadruple energy $|\mathcal{Q}_4| \ll n_1^{38/11 + 4\varepsilon'/3}$, yielding $F_3(n) \gg_\varepsilon n^{2/11-\varepsilon}$ and $s_3(t) \ll_\varepsilon t^{11/2+\varepsilon}$. A self-contained rainbow-$K_t$ lemma $g_2(m, t) \le 6 m t^3$ (Lemma 3.3) propagates $s_3(t)$ by spherical induction to all $d \ge 4$.

---

## Files in This Directory

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof (Lemmas 3.1–3.3 and Theorems 1–2).
- [`lean/Proof1208.lean`](lean/Proof1208.lean) — Pure Lean 4.36 (no Mathlib) formalization of 7 core algebraic/combinatorial theorems (`stereographic_unit_sphere`, `stereographic_sphere_image`, `antipode_free_spheres_distinct`, `g2_expectation_bound`, `dyadic_tail_bound`, `exponent_beats_cfghuz`, `freiman_base_B_unique`; `0 sorry`, standard axioms only).
- [`checks/verify_1208.py`](checks/verify_1208.py) — Independent exact `Fraction` Python standard-library verifier (Checks A–D covering exponent identities for $d=3..100$, exact stereographic projection in $\mathbb{S}^3 \cap \mathbb{Q}^4$ + 3 negative controls, Freiman 2-isomorphism on 4,096 quadruples + negative control, and 5 explicit $m$-good colorings + negative control).
- [`REPRODUCE.md`](REPRODUCE.md) — Exact reproduction commands and verification summary.

---

## AI Disclosure & Audit Trail

- **Proof discovery & drafting:** Assisted by Gemini (`gemini-4-neon`, high reasoning).
- **Independent blind adversarial review:** Full read-only review in a fresh thread by Claude Opus (`claude-opus-5-6`, high reasoning), auditing Basit–Sheffer (2014) directly for uniformity in growing $k$, testing stereographic projections and Lemma 3.3 independently, and issuing verdict **`VALID`** (its 5 editorial polish suggestions were integrated verbatim into `PROOF.md`).
- **Independent verification & Lean formalization:** DeepSeek (`deepseek-v4.1-flash`, max reasoning) built the blind Python verifier and pure Lean 4.36 module directly from the mathematical specification; all final files were audited and re-executed cleanly by the author before publication.
