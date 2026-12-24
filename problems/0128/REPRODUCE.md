# Reproduction Guide — Erdős Problem #128

All proofs in [`DENSITY_AND_PETERSEN.md`](DENSITY_AND_PETERSEN.md) and [`PROOF.md`](PROOF.md) are completely analytical and self-contained. The five standard-library Python scripts below independently verify every algebraic inequality, table margin, discrete averaging identity, negative mutation control, and finite weighted-graph stress test in exact integer/`fractions.Fraction` arithmetic.

## Requirements

- Python 3.10 or newer (tested on Python 3.13.1), **standard library only**.

## 1. Part II Checkers (Theorems A–D: Density $0.1985$, $n^2/2000$ Radius, Petersen)

From `problems/0128/`:

```bash
python -I -B checks/check_density_c3.py
python -I -B checks/verify_radio_c3.py
python -I -B checks/verify_petersen_c3.py
```

- `checks/check_density_c3.py` (~0.1 s): verifies every exact rational inequality in Theorems A & B (`0.1985`, `1.991`, both rows of the reassignment table, all 381 grid points, pair-product counts, plus 4 negative controls and 4 mutation controls).
- `checks/verify_radio_c3.py` (~1.0 s): verifies the $1/2000$ deletion-radius constants and stress controls.
- `checks/verify_petersen_c3.py` (~0.8 s): verifies all Petersen graph combinatorial identities (cut lower bound $\ge 3$, 5-halves cost identity, absorption margins across all $k=0..3$ cases, and negative controls).

## 2. Part I Checkers (Preserved for Submission `mpbdze`)

From `problems/0128/`:

```bash
python -I -B checks/verify_128.py
python -I -B checks/stress_128.py
```

- `checks/verify_128.py` (~0.1 s): verifies all 381 integer 5-tuples summing to 100 in $[18, 22]^5$ and exact constants of Part I.
- `checks/stress_128.py` (~30 s): exhaustive check of all $19^5 = 2{,}476{,}099$ integer 5-tuples in $[0,18]^5$ and $1{,}873{,}890$ weighted triangle-free graphs with 1–3 extra vertices.
