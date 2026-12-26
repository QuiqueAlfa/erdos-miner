# Erdős Problem #660 — Distinct Distances on Non-Spherical Quadrics of Revolution in $\mathbb{R}^3$ ($\Omega_\varepsilon(n^{6/7 - \varepsilon})$)

- **Problem:** [Erdős Problem #660](https://www.erdosproblems.com/660) (Distinct distances determined by the vertices of a convex polyhedron in $\mathbb{R}^3$)
- **Author:** `QuiqueAlfa`
- **Status:** Partial result — strict new asymptotic lower bound **$d(P) = \Omega_\varepsilon(n^{6/7 - \varepsilon})$** ($6/7 \approx 0.8571$) across all five irreducible non-spherical quadrics of revolution in $\mathbb{R}^3$ (unconditional on circular cylinders, circular paraboloids, and non-spherical spheroids; under no-three-collinear / convex polyhedra on circular cones and circular one-sheeted hyperboloids). The unrestricted 3D convex polyhedron conjecture $d(P) \ge (1 - o(1))n/2$ (and linear bound $\Omega(n)$ for arbitrary convex polyhedra) remains open.
- **Verification:** Independent blind pure Lean 4.36 formalization (`0 sorry`, standard axioms only; `0` axioms on `exponent_chain`) + standard-library-only Python verifier (`5,842/5,842` exact rational/Sturm checks + `4/4` negative controls) + two independent read-only blind adversarial review rounds (`VALID`, zero logical gaps).

---

## Main Theorem

Let $U \subset \mathbb{R}^3$ be any of the five irreducible non-spherical quadric surfaces of revolution (up to Euclidean rigid motion and uniform scaling):
1. the **circular cylinder** $x^2 + y^2 = 1$;
2. the **circular paraboloid** $x^2 + y^2 = z$;
3. a **non-spherical ellipsoid of revolution (spheroid)** $x^2 + y^2 + \lambda z^2 = 1$ ($\lambda > 0, \lambda \neq 1$);
4. a **circular cone** $x^2 + y^2 = c^2 z^2$ ($c > 0$);
5. a **circular hyperboloid of one sheet** $x^2 + y^2 - c^2 z^2 = 1$ ($c > 0$).

*(For the sphere $\lambda = 1$ and the two-sheeted hyperboloid, Tao / Mathialagan–Sheffer 2023 already establish $d(P) = \Omega(n/\log n)$.)*

**Theorem 1.** Let $P \subset U$ be a finite set of $n \ge 2$ distinct points.
- **(A) Unconditional (types 1–3):** If $U$ is a circular cylinder, circular paraboloid, or non-spherical spheroid, then for every $\varepsilon > 0$,
  $$d(P) = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon}\right),$$
  with implicit constant depending only on $\varepsilon$ (independent of $\lambda$).
- **(B) Convex position / no three collinear (types 4–5):** If $U$ is a circular cone or circular hyperboloid of one sheet and no three points of $P$ are collinear (in particular, if $P$ is the vertex set of any convex polyhedron inscribed in $U$), then for every $\varepsilon > 0$,
  $$d(P) = \Omega_\varepsilon\!\left(n^{6/7 - \varepsilon}\right),$$
  with implicit constant depending only on $\varepsilon$ (independent of $c$).

---

## Comparison with Prior Literature & Scope

| Surface in $\mathbb{R}^3$ | Previous Best Published Bound | This Work (Theorem 1) |
|---|---|---|
| Circular cylinder (ruled) | $\Omega(n^{7/9 - \varepsilon})$ (Sharir–Solomon, SODA 2017) | **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** (unconditional) |
| Circular cone (ruled) | $\Omega(n^{7/9 - \varepsilon})$ (Sharir–Solomon, SODA 2017) | **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** (convex / no 3 collinear) |
| Circular 1-sheeted hyperboloid (ruled) | $\Omega(n^{7/9 - \varepsilon})$ (Sharir–Solomon, SODA 2017) | **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** (convex / no 3 collinear) |
| Circular paraboloid (non-ruled) | $\Omega(n^{32/39 - \varepsilon})$ (Mathialagan–Sheffer, DCG 2023) | **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** (unconditional) |
| Non-spherical spheroid (non-ruled) | $\Omega(n^{32/39 - \varepsilon})$ (Mathialagan–Sheffer, DCG 2023) | **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** (unconditional) |

- **Ruled quadrics:** Mathialagan & Sheffer (*Discrete Comput. Geom.* 69 (2023), 422–452; arXiv:2011.08098) excluded ruled surfaces from Theorem 1.3 ($\Omega_k(n^{32/39-\varepsilon})$) and explicitly left the extension to ruled surfaces as an open future direction. Theorem 1 not only resolves this for all three ruled quadrics of revolution (without any rich-circle or rich-section assumption), it surpasses both $7/9 \approx 0.7778$ and $32/39 \approx 0.8205$ to **$6/7 \approx 0.8571$**.
- **Proof mechanism:** Uses only a single peer-reviewed external deep theorem — **Sharir–Zahl** (*J. Combin. Theory Ser. A* 150 (2017), Theorem 1.3) — together with a completely self-contained multigraph Crossing Lemma (Székely 1997), an exact reflection factorization $Q(\rho_H(p)) - Q(p) = -4 L \cdot M_H(p)$ showing that the dual-plane map $H \mapsto H^*$ is **injective** on non-critical tilted planes, stereographic projection into three fixed linear projective families of conics ($D=2, s=3, K=1$), and a decomposition of sphere sections into $\le 6$ $z$-monotone arcs. Zero dependence on unrefereed preprints.

---

## Files in This Directory

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof (Lemmas 1–5 and Theorem 1).
- [`lean/QuadricReflection.lean`](lean/QuadricReflection.lean) — Pure Lean 4.36 (no Mathlib) formalization of the master reflection identity (rational and denominator-cleared integer forms), horizontal/vertical degenerations, injectivity of $H \mapsto H^*$ on non-critical tilted planes, exact exponent inequalities (`6/7 > 32/39 > 7/9 > 2/3` and $\delta$-cleared chain), and negative sign control (`0 sorry`, standard axioms only).
- [`checks/verify_quadrics.py`](checks/verify_quadrics.py) — Independent Python standard-library verifier (`5,842/5,842` exact rational/Sturm checks across 10 quadric instances + `4/4` negative controls: sphere $\lambda=1$, critical parallel collapse, triaxial quadric collapse, and mutated $d^*$).
- [`REPRODUCE.md`](REPRODUCE.md) — Exact reproduction commands and verification summary.

---

## AI Disclosure & Audit Trail

- **Proof discovery & drafting:** Assisted by Gemini (`gemini-4-neon`, high reasoning).
- **Independent blind adversarial review:** Two full read-only review rounds in fresh threads by Claude Opus (`claude-opus-5-6`, high reasoning). Round 1 (`VALID_WITH_MINOR_FIXES`) flagged the vertical reflection sign `-4d(ax+by-d)` (also caught independently by the Lean/Python verifier), explicit degree-2 verification in Lemma 5, and aligned dyadic bucketing $b = 2^j r$; Round 2 verified all repairs with zero logical gaps and issued verdict **`VALID`** upon restricting a parenthetical remark to $\lambda = 1$ (applied verbatim in `PROOF.md`).
- **Independent verification & Lean formalization:** DeepSeek (`deepseek-v4.1-flash`, max reasoning) built the blind Lean 4.36 module and Python verifier directly from the mathematical specification; all final files were audited and re-executed cleanly by the author before publication.
