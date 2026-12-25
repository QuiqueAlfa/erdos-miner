# Erdős Problem #256 — Sharp Upper Bound for Distinct-Exponent Erdős–Szekeres Products ($f^*(n)$)

- **Problem:** [Erdős Problem #256](https://www.erdosproblems.com/256) (Erdős–Szekeres products on the unit circle)
- **Author:** `QuiqueAlfa`
- **Status:** Partial result — unconditional asymptotic & explicit upper bound for the distinct-exponent variant $f^*(n)$ (strictly improving Bourgain–Chang, *J. Anal. Math.* 136, 2018, Prop. 1.1). Estimating $f(n)$ sharply (with repeated exponents allowed) and determining the exact asymptotic order of $f^*(n)$ remain open.
- **Verification:** Independent blind Python standard-library verifier (`224/224` checks, exact `Fraction` rational checks, $2^n$ exhaustive enumeration for $n \in \{2,3,4,5,6,8,10\}$, positive and negative controls) + pure Lean 4.36 formalization of the combinatorial/arithmetic core (`0 sorry`, standard axioms only) + two-round read-only blind adversarial review (`ACCEPTED`).

---

## Main Theorem

For every integer $n \ge 2$, let
$$f^*(n) := \inf_{1 \le a_1 < a_2 < \dots < a_n} \max_{|z|=1} \left| \prod_{j=1}^n (1 - z^{a_j}) \right|,$$
where the infimum is taken over strictly increasing tuples of positive integers $a_1 < a_2 < \dots < a_n$ (so $f^*(n) \ge 1$ by the maximum modulus principle at $z = 0$).

**Theorem.** For **every** integer $n \ge 2$, there exists a subset $S \subset \{1, 2, \dots, 2n\}$ of exact cardinality $|S| = n$ such that
$$\log \max_{|z|=1} \left| \prod_{a \in S} (1 - z^a) \right| \le \sqrt{ \frac{\pi^2}{12}(2n + 1)\left(\log\bigl(\pi e n(3n+1)\bigr) + \frac{1}{2}\right) } + \log 2.$$
In particular, for every integer $n \ge 2$,
$$\log f^*(n) \le \sqrt{ \frac{\pi^2}{12}(2n + 1)\left(\log\bigl(\pi e n(3n+1)\bigr) + \frac{1}{2}\right) } + \log 2,$$
and asymptotically as $n \to \infty$,
$$\log f^*(n) \le \frac{\pi}{\sqrt{3}}\sqrt{n \log n} + O\!\left(\sqrt{\frac{n}{\log n}}\right) \qquad \left(\frac{\pi}{\sqrt{3}} \approx 1.8138\right).$$

---

## Comparison with Prior Literature & Scope

- **Bourgain & Chang** (*J. Anal. Math.* 136 (2018), 253–271, Prop. 1.1 & Prop. 2.2; arXiv:1509.08411v2): proved using independent Bernoulli selectors with Fejér mean $1 - j/N$ that there exist distinct subsets $S \subset \{1, \dots, N\}$ of size $n \asymp N/2$ with $\log M(S) \ll \sqrt{n \log n}\,\log\log n$. Our theorem:
  1. **eliminates the $\log\log n$ factor completely**, achieving $\log f^*(n) \le (\pi/\sqrt{3})\sqrt{n \log n} + O(\sqrt{n/\log n})$;
  2. **holds for every exact cardinality $n \ge 2$** (not only sparse/dense cardinalities $n \asymp N/2$) with the sharp linear range $\max S \le 2n$;
  3. **provides a completely explicit non-asymptotic bound and leading constant $\pi/\sqrt{3}$** via a short, self-contained 5-lemma proof.
- **Repeated-exponent problem $f(n)$ (not changed here):** For the unrestricted Erdős–Szekeres problem where exponents may repeat, Belov & Konyagin (1996) proved $\log f(n) \ll (\log n)^4$ (settling Erdős's original question $\log f(n) \gg n^c$ in the negative), and Tang (*Proc. AMS* 154, 2026; arXiv:2509.14182) proved $f(n) \ge 2\sqrt{n}$. Prior distinct-exponent bounds also include Kolountzakis (1994), $\log f^*(n) \ll n^{1/2}\log n$ with $\max S < 2n + O(\sqrt{n})$, building on Atkinson (1961) and Odlyzko (1982); see also Lubinsky (2025) for a recent survey.
- **Method:** We pair $\{1, \dots, 2n\}$ into $n$ complementary pairs $\{a, 2n+1-a\}$ and choose one element from each pair independently with Fejér probability $w_a = 1 - a/(2n+1)$, guaranteeing $|S| = n$ deterministically. We then bound the fractional moment $\mathbb{E}[|P_S(e^{i\theta})|^\lambda]$ for $\lambda \in (0, 0.81]$ via the **sign-definite Fourier cosine expansion** of $|1 - e^{i\phi}|^\lambda$ ($c_k(\lambda) < 0$ for all $k \ge 1$), the explicit alternating-series bound $c_0(\lambda) \le 1 + \frac{\pi^2}{24}\lambda^2$, and an elementary Cauchy/Bernstein $L^\lambda \to L^\infty$ step (handling $2 \le n \le 40$ directly via concavity).

---

## Files in This Directory

- [`PROOF.md`](PROOF.md) — Complete, self-contained proof (Lemmas 1–5 and Theorem).
- [`checks/verify_viac.py`](checks/verify_viac.py) — Standard-library-only independent verifier (`224/224` checks, exact rational `Fraction` checks, exhaustive $2^n$ enumeration for $n \in \{2,3,4,5,6,8,10\}$, numerical verification of Lemmas 2–5, Case 1/2 transition at $n=41$, asymptotic constant convergence, and negative controls).
- [`lean/FejerPairing256.lean`](lean/FejerPairing256.lean) — Pure Lean 4.36 (no Mathlib) formalization of the Fejér-paired subset distinctness, exact degree bounds $n(n+1) \le 2D_S \le n(3n+1)$, integer Fejér weight identities, and the algebraic monotonicity inequality $m(2^m-1) \le (m+1)(2^m-2)$ used in Lemma 3 (`0 sorry`, standard axioms only).
- [`REPRODUCE.md`](REPRODUCE.md) — Exact reproduction commands and verification summary.

---

## AI Disclosure & Audit Trail

- **Proof discovery & drafting:** Assisted by Gemini (`gemini-4-neon`, high reasoning).
- **Independent blind adversarial review:** Two full read-only review rounds by Claude Opus (`claude-opus-5-6`, high reasoning); Round 1 caught a factor-of-2 slack ($\pi^2/6$ vs. the sharper $\pi^2/12$) and requested explicit piecewise definition of $X_a$ and explicit reverse-polynomial details in Lemma 5; Round 2 re-derived every lemma independently and verified all numeric inequalities to 30-digit interval precision with verdict **`ACCEPTED`**.
- **Independent verification & Lean formalization:** DeepSeek (`deepseek-v4.1-flash`, max reasoning) built the blind Python verifier and pure Lean 4.36 module directly from the mathematical specification; all final files were audited and re-executed cleanly by the author before publication.
