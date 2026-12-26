# Reproducing Verification — Erdős Problem #660

All verification checks are completely self-contained and require only Python 3 (standard library only, no third-party packages) and Lean 4 (tested with Lean 4.36.0, no Mathlib).

## 1. Pure Lean 4 Formalization (`lean/QuadricReflection.lean`)

```bash
lean lean/QuadricReflection.lean
```

### What it proves (`0 sorry`, standard axioms only)
- `master_reflection_factor`, `master_star`, `master_reflection_homog`: exact rational and denominator-cleared integer forms of the Master Reflection Identity $Q(\rho_H(p)) - Q(p) = -4 L \cdot M_H(p)$.
- `horizontal_reflection`, `vertical_reflection`: exact degenerate horizontal ($\rho=0, e=1$) and vertical ($e=0, \rho=1$) identities.
- `vertical_wrong_sign_false`: negative control proving that the opposite sign $+4d(X-d)$ is false.
- `reflection_injective_rat`: exact injectivity of the dual-plane map $H \mapsto H^*$ on all non-critical tilted planes ($\lambda \neq 1, \rho > 0, e \neq 0, \rho^2 + \lambda e^2 \neq 0$).
- `exponent_chain`, `exponent_delta_bounds`, `delta_cleared`: exact Nat/Int certificates for $6/7 > 32/39 > 7/9 > 2/3$ and for the Sharir–Zahl / Crossing Lemma exponent chain with $\delta \in (0, 1/7)$, $\eta = \delta/33$.

Expected output: `#print axioms` reports only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — and zero axioms on `exponent_chain`) with exit code `0`.

## 2. Python Independent Verifier (`checks/verify_quadrics.py`)

```bash
python checks/verify_quadrics.py
```

(Pass `--json out.json` optionally to write the full structured JSON report.)

### What it verifies (`5,842/5,842` exact checks + `4/4` negative controls)
- **Positive control 1:** 500 exact rational instances of the master reflection identity across 10 quadric parameterizations (cylinder, paraboloid, 3 spheroids, 3 cones, 2 one-sheeted hyperboloids) and all four plane classes.
- **Positive control 2:** Exact injectivity and inverse reconstruction $H^* \mapsto H$ on non-critical tilted planes.
- **Positive control 3:** Critical tilted planes on cones and one-sheeted hyperboloids (every reflected pair lies on a single ruling line).
- **Positive control 4:** Exact Sturm-sequence root isolation for the quartic $h(z)$ ($\le 6$ $z$-monotone arcs) and $|C_{p,d} \cap C_{p',d'}| \le 4$.
- **Positive control 5:** Stereographic projection, irreducibility, and exact incidence preservation into the 3 fixed conic families.
- **Negative controls 1–4:** Confirms detection of failure on the sphere ($\lambda = 1$), parallel-plane collapse at the critical angle, triaxial quadrics, and a mutated $d^*$ formula.

Expected output: JSON line with `"ok": true`, all 5 positive controls `true`, all 4 negative controls `true`, `"failures_count": 0`, and exit code `0`.
