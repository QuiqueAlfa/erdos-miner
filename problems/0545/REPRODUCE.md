# Reproducing Verification for Erdős Problem #545

All algebraic margins, Ramsey superadditivity, Claim 2.2 blue embedding, LLL thresholds, and Theorem 3 rational brackets in [`PROOF.md`](PROOF.md) are independently checked by a pure Lean 4.36 file (no Mathlib) and a standard-library Python script.

## 1. Independent Python Verifier (Python 3.10+, Standard Library Only)

From the repository root:

```bash
python problems/0545/checks/verify_545.py
```

Expected output:
- `"all_passed": true`, `80/80` positive controls, `13/13` negative controls, exit code `0` (~3 seconds on 1 core).
- Pass `--json <output.json>` optionally to export the full JSON report.

## 2. Pure Lean 4.36 Verification (No Mathlib)

With Lean 4 (`v4.36.0` or compatible Lean 4 core without Mathlib):

```bash
lean problems/0545/lean/Verify545.lean
```

Expected output:
- Exit code `0` (~2–3 seconds), zero `sorry`s.
- `#print axioms` reports `[propext, Quot.sound]` for `thm1_type2a_margin`, `thm1_type2b_margin`, `thm1_final_nonempty`, `ramsey_superadditivity`, and **no axioms** for `claim22_blue_embedding`.
