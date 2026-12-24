# Reproduction Guide — Erdős Problem #668 ($n = 27, 28, 29, 30$)

All proofs in [`PROOF.md`](PROOF.md) are self-contained and analytical. The six standard-library Python scripts below independently verify every algebraic identity, finite circumradius count, coordinate realization over $\mathbb{Z}[\sqrt{33}]$ / $\mathbb{Q}(\sqrt{33})$, congruence separation invariant, and negative/mutation control in exact arithmetic (no floating-point decisions).

## Requirements

- Python 3.10 or newer (tested on Python 3.13.1), **standard library only**.

## Running All Six Checkers

From `problems/0668/`:

```bash
python -I -B checks/verify_triple_27.py
python -I -B checks/verify_wheel_28.py
python -I -B checks/check_radii_mod.py
python -I -B checks/check_circumcenters_30.py
python -I -B checks/verify_four_30.py
python -I -B checks/verify_central_lemma.py
```

### What Each Script Certifies

1. `checks/verify_triple_27.py` (~3.0 s): verifies $X_+$ and $X_-$ over $\mathbb{Q}(\sqrt{33})$, exact contact counts (81 and 85), all 3 exterior 4-contact points and their pairwise non-adjacency, and **42 positive + 14 negative controls** (`ok: true`).
2. `checks/verify_wheel_28.py` (~0.2 s): verifies the $W_7 \square D$ realization (28 points, 85 contacts, $\delta \ge 5$), exact separation from the two $H$-extensions, and all negative controls (`ok: true`).
3. `checks/check_radii_mod.py` (~0.1 s): verifies the modular Heron circumradius bound ($\le 552$ triples out of $\binom{27}{3}=2925$ for $h \in \{10000, 10061, 10103\}$) and rejects the mutated control (`492`).
4. `checks/check_circumcenters_30.py` (~2.5 s): independent exact $\mathbb{Q}(\sqrt{33})$ circumcenter enumeration over all 2862 non-collinear triples of $X_\sigma$ (confirming 0 exterior degree-3 points).
5. `checks/verify_four_30.py` (~0.3 s): blind exact verifier confirming all **4 distinct 30-point classes** with 93 contacts (both $(4,4,4)$ and $(5,5,4)$ patterns for $\sigma=\pm 1$), pairwise separation on all 6 pairs via exact degree histograms and squared-distance multisets, and negative controls (`ok_global: true`).
6. `checks/verify_central_lemma.py` (~0.15 s): blind combinatorial & algebraic verifier for Lemma 4 across all 2925 triples and 15 positive/negative controls (`ok: true`).
