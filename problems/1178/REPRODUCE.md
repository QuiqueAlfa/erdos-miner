# Reproducing Verification — Erdős Problem #1178

## Requirements

- Python 3.10+ (standard library only; no external packages, no network access, no floating-point decisions).

## Command

Run from the root of the repository:

```bash
python -I -B problems/1178/checks/verify_b7_10_111.py
```

## What Is Verified

1. **Exact arithmetic of all discharging & density inequalities:**
   - Verifies minimum-degree threshold $1/12 < 10/111$, final bound $30/333 = 10/111 < 13/144$ with exact gap $1/5328$, tree balances $37 - 7s$ for $s \in \{1, \dots, 6\}$, family balances ($u=1: +5$, $u=2: -2$, $u=3: +12$, size-$\le 4$ bonus $+7$), and the private-point incidence margin $19/120 < 1/6$.
2. **Exhaustive enumeration of all 1,458 canonical sealed 6-triple families:**
   - Generates all $6^4 = 1{,}296$ Prüfer trees on $6$ vertices, canonicalizes them under $S_6$ into the $6$ unlabeled trees, and enumerates all $3^5 = 243$ root-vertex assignments ($6 \times 243 = 1{,}458$ canonical presentations).
   - Verifies $u \le 3$ everywhere (`{1: 930, 2: 408, 3: 120}`), all $1{,}080$ loaded trees at $u=3$ have size exactly $4$, and all $126$ critical families ($u=2$, four trees of size $5$) partition disjointly into **30** Branch (i) prism families (with explicit verified witness) and **96** Branch (ii) double families (with explicit isomorphism to $\{012, 034, 135, 136, 147, 148\}$ and verified unique repeated pair + private vertex).
   - Verifies by exact $S_6$-orbit weighting that the canonical counts match the full labeled enumeration of all **$314{,}928$** presentations (**3,240 prism** and **1,080 double**).
3. **Exhaustive twin-root implication checks (`2,184` checks):**
   - Across all $1{,}458$ families and all pairs $(f, g)$ sharing a repeated pair, verifies that whenever a mark $h \ne f$ hits $f$'s private vertex inside $f$'s loaded tree, $g$ is never a full root and $g$'s loaded tree has size $\le 4$ (`0` failures).
4. **Adversarial mutation controls:**
   - Tests positive Branch (i) and Branch (ii) certificates and confirms rejection of 3 deliberately corrupted certificates (branch flag flip, corrupted loose-triangle tip, swapped isomorphism vertices).

Expected exit code: `0` (takes ~1–2 seconds on 1 CPU core).
