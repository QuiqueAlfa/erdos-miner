# Reproducing Verification for Erdős Problem #568

All arithmetic identities, recursion parameters, transcendental bounds, and exponent margins in [`PROOF.md`](PROOF.md) are checked independently by both an exact rational Python script (standard library only) and a pure Lean 4.36 file (no Mathlib).

## 1. Exact Rational Python Verifier (Python 3.10+)

From the repository root:

```bash
python problems/0568/checks/verify_568_exponents.py
```

Expected output:
- `all_passed=True`
- `baseline checks: 202/202 passed`
- `positive controls: 13/13`
- `negative controls rejected: 6/6 (sharply: 6/6)`
- Exit code `0` (runs in ~2–3 seconds on 1 core).

Pass `--json <output.json>` optionally to export the full structured check report.

## 2. Pure Lean 4.36 Algebraic Certification (No Mathlib)

With Lean 4 (`v4.36.0` or compatible Lean 4 core without Mathlib):

```bash
lean problems/0568/lean/Verify568.lean
```

Expected output:
- Exit code `0` (~2 seconds).
- All 26 `#print axioms` statements report `does not depend on any axioms`, with zero `sorry`s.
