# Erdős Problem #668 — Realization Components of $K_3 \square K_3 \square K_3$ and Exact Congruence Extensions at $n = 27, 28, 29, 30$

**Status:** Verified partial results (does **not** resolve the open asymptotic question $C(n) \to \infty$).  
**Problem statement:** [erdosproblems.com/668](https://www.erdosproblems.com/668). Let $u(n)$ be the maximum number of unit-distance pairs determined by $n$ points in $\mathbb{R}^2$, and let $C(n)$ be the number of congruence classes (up to rigid motions, including reflections) of $n$-point sets achieving $u(n)$.

## Main Results

Let $H = K_3 \square K_3 \square K_3$ (27 vertices, 81 edges), $W_7$ be the 7-vertex unit regular-hexagon wheel (12 edges), and $D$ be the 4-vertex unit diamond (5 edges). All results below are **unconditional geometric theorems** requiring no external graph census:

| Order $n$ | Family | Max unit distances | Congruence classes achieving max |
|---:|---|---:|---|
| **27** | Injective unit realizations of $H$ | **81** | Continuum ($\mathfrak{c}$), partitioned into **exactly 2 connected components** |
| **28** | Point sets containing $H$ | **85** | **Exactly 2 isolated classes** (one from each component of $H$) |
| **28** | Point sets containing $W_7 \square D$ | **85** | **Exactly 1 isolated class** ($\delta \ge 5$, distinct from both $H$-extensions) |
| **29** | Point sets containing $H$ | **89** | **Exactly 2 classes** |
| **30** | Point sets containing $H$ | **93** | **At least 4 distinct classes** (exactly 4 whenever at least one added point has 4 contacts with $H$); centered unit-triangle residual case ruled out |

### Conditional Consequences for $C(27)$ and $C(28)$

- Conditioned on $u(27) = 81$ (announced in Moore's unrefereed preprint [Hexagon 2612.05573v1](https://hexagonmath.org/2612.05573v1)): the two $H$-regions form two connected components of the full space of 27-point maximizers, giving $C(27) = \mathfrak{c}$ (the cardinality itself already follows from combining Costa Silva Filho–Pegg with $u(27)=81$; our new contribution is the exact 2-component topology).
- Conditioned on $u(28) = 85$ (Moore, Thm. 1.3): the three isolated classes above are all maximizers, yielding **$C(28) \ge 3$**. (We do **not** claim $C(28) = 3$, nor do we independently verify Moore's global upper bounds $u(27)=81$ and $u(28)=85$, nor global optimality at $n=29,30$.)

## Prior Work & Honest Scope

- **Known prior ingredients:** The Minkowski-sum structure and 2-parameter flex of $H(3,3)$ were proved by Costa Silva Filho–Pegg ([arXiv:2609.13757](https://arxiv.org/abs/2609.13757); see also Pegg 2017). Concrete constructions with 85, 89, 93 unit distances were known from Schade, Ágoston–Pálvölgyi ([arXiv:2006.06285](https://arxiv.org/abs/2006.06285)), and EHSVZ25 ([arXiv:2406.15317](https://arxiv.org/abs/2406.15317), which reports $I=2$ abstract graph isomorphism classes at $n=28$). Moore (Prop. 4.1) exhibits one 4-contact exterior point on $H$.
- **What is new here:** The exact count of **2 unlabeled congruence components** of $H$, the uniqueness of the 4-contact-extendible shape in each component (yielding **exactly 2 classes** at $n=28$ and **exactly 2 classes** at $n=29$ containing $H$), the **third isolated congruence class** at $n=28$ via $W_7 \square D$ giving conditional $C(28) \ge 3$, the exact maximum **93** and **4 explicit classes** at $n=30$ containing $H$, and the centered-centroid exclusion lemma for the residual $(3,3,3)$ triangle case.
- **Note on $n \le 21$:** Separate finite congruence counts for $n \le 21$ (conditional on AMP25) have already been posted in recent community notes (Gupta, Caleshu, Ferudun, Bitmatico) and are therefore **omitted** from this submission.

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained analytical proofs of all five theorems/lemmas.
- [`REPRODUCE.md`](REPRODUCE.md) — Exact commands to run all six standard-library Python verifiers.
- [`checks/`](checks/) — Six independent exact-arithmetic verification scripts over $\mathbb{Z}[\sqrt{33}]$ / $\mathbb{Q}(\sqrt{33})$ and modular rings, with positive and negative mutation controls.

## Verification & AI Disclosure

- **Orchestration & proof drafting:** GPT-6.3 Astra High.
- **Blind read-only adversarial audits:** Claude Opus 5.6 High audited all four components independently (`triple`, `wheel+diamond`, `radii/n=29,30`, `central lemma`), verified every algebraic step by hand, and discovered the two additional order-30 classes ($w = (36, 36\sigma)$, added degrees $5,5,4$), which were incorporated and verified in exact arithmetic.
- **Independent exact checkers:** DeepSeek V4.1 Flash Max (standard-library Python only, zero floating-point decisions).
- **Director review & packaging:** Gemini Neon High.
