# Reproducing Verification — Erdős Problem #589

All verification checks are completely self-contained and require only Python 3 (standard library only, no third-party packages) and Lean 4 (tested with Lean 4.36.0, no Mathlib).

## 1. Pure Lean 4 Formalization (`lean/Paraboloid589.lean`)

```bash
lean lean/Paraboloid589.lean
```

### What it proves (`0 sorry`, standard axioms only)
- `translated_paraboloid_no_three`: over any commutative ring without zero divisors satisfying $a^2 + b^2 = 0 \Rightarrow a = b = 0$, no affine line of nonzero direction meets the translated paraboloid $z - v_z = (x - v_x)^2 + (y - v_y)^2$ in three distinct points.
- Concrete finite-field instances `Fin 3`, `Fin 7`, `Fin 11` (both sum-of-squares hypotheses and the no-three-collinear theorems in $\mathbb{F}_q^3$).

Expected output: all 13 `#print axioms` entries report only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with exit code `0`.

## 2. Python Independent Verifier (`checks/verify_589.py`)

```bash
python checks/verify_589.py
```

(Pass `--json out.json` optionally to write the full structured JSON verification report.)

### What it verifies
- **Lemma 2.1:** exact primitive vector counts $|V(M)|$ for $M \in \{10, 15, 20, 30\}$, no proportional pairs, and analytic tail ratio check.
- **Lemma 2.2:** exact linear almost-regular 3-graph construction across 7 cube instances + negative control.
- **Lemma 3.1:** 205/205 blind deterministic container reconstructions (`C_from_I == C_from_T1_T2`), disjointness, fingerprint and container size bounds, plus negative control ($\Delta_2 = 2$).
- **Proposition 3.2:** all numeric constants, geometric-series bounds, and tree-induction inequalities.
- **Lemma 4.1:** exhaustive no-three-collinear checks in $\mathbb{F}_q^3$ for $q \in \{3, 7, 11, 19\}$, negative controls for $q \in \{5, 13\}$ (showing $q$-point lines in $A$), exact counts of $|\widetilde{S}_v|, t, \Delta_1, N_1, N_2$, and $t = 0$ for $r = 1$.
- **Lemma 5.1 & Theorems 1–4:** exact counts of $Q_4([n]^3), Q_5([n]^3)$ for $n = 4, \dots, 10$, exact Theorem 3 ratio bound ($< 0.14 < 1/4$), and exact rational exponent arithmetic.

Expected output: `VERIFY_589: OK` and exit code `0`.
