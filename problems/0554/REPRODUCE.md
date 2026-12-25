# Reproducing Verification for Erdős Problem #554

All machine-checked lemmas and barrier controls for [`PROOF.md`](PROOF.md) are verified independently by a pure Lean 4.36 file (no Mathlib) and a standard-library Python script.

## 1. Pure Lean 4.36 Verification (No Mathlib)

With Lean 4 (`v4.36.0` or compatible Lean 4 core without Mathlib):

```bash
lean problems/0554/lean/BarrierTheorems.lean
```

Expected output:
- Exit code `0` (~2–3 seconds).
- Zero `sorry`s; `#print axioms` reports:
  - `BarrierTheorems.shift_graph_triangle_free`: no axioms.
  - `BarrierTheorems.sphere_packing_balls_disjoint`: `[propext, Quot.sound]`.
  - `BarrierTheorems.adaptive_game_single_label_hit_bound`: `[propext, Quot.sound]`.
  - `BarrierTheorems.adaptive_game_lower_bound`: `[propext, Classical.choice, Quot.sound]`.

## 2. Independent Python Verifier (Python 3.10+, Standard Library Only)

From the repository root:

```bash
python problems/0554/checks/verify_barriers.py
```

Expected output:
- `all_passed=True`, exit code `0` (~5 seconds on 1 core):
  - **S1:** Exhaustive check of Theorem 1 for $d = 1, j \in \{2, 3, 4\}$, positive winning-strategy control at $j = 2, d = 1$, and full decision-tree enumeration control.
  - **S2:** Verification of every analytic step in Theorem 2 ($k_0 = 10^4$) plus 733 non-uniform block schedules across $k \in \{10^4, 10^5, 10^6, 10^8\}$.
  - **S3–S4:** Auxiliary finite controls (Bollobás–Győri $PG(2,q)$ point-doubling for $q \in \{2,3,4,5\}$ with exhaustive edge-addition mutations; two-step Shearer inequality on $C_7$, Heawood, $K_{4,4}$, $K_{5,5}$).

Pass `--json <output.json>` optionally to export the full structured JSON report.
