# Erdős Miner — Verified Mathematical Results

Reproducible, independently checked partial results and proofs on open problems from [Erdős Problems](https://www.erdosproblems.com/).

Every entry in this repository contains:
- A complete, self-contained mathematical proof (`PROOF.md`) stating exact conventions and scope.
- Exact rational or discrete certificates (`certificates/`).
- Independent, standard-library-only verification scripts (`checks/`) with positive and negative mutation controls.
- Full transparency on AI tools used and verification boundaries.

## Index of Results

| Problem | Status | Summary | Directory |
|---|---|---|---|
| **Erdős #644** | Verified partial result | Explicit upper bounds on $f(k,r)$ for $r \in \{11, 12, 13, 14\}$ holding for all $k \ge 1$ (`0.635`, `0.605`, `0.580`, `0.555`), with exact rational polytope-covering certificates | [`problems/0644/`](problems/0644/) |
| **Erdős #128** ($250) | Verified partial results | Global density threshold **$e(G) \ge 0.1985\,n^2 \Rightarrow \beta(G) \le 1/50$** (15× larger margin below $1/5$ than $0.1999$), pentagon degree-sum criterion ($\ge 1.991\,n$), $C_5$ deletion radius $n^2/2000$, and unilateral local stability around $C_5$ and the Petersen graph | [`problems/0128/`](problems/0128/) |

## Methodology & Verification Standards

1. **Exact arithmetic:** All final certificate verifications use exact arbitrary-precision integers and `fractions.Fraction` (no floating-point decisions).
2. **Independent blind checking:** Each result is verified by a second checker written strictly from the mathematical specification, without seeing the search code, and tested against adversarial mutations.
3. **Adversarial review:** Before publication, the written proof and certificates undergo a separate read-only adversarial audit aimed at finding counterexamples, convention gaps, or parser bugs.
4. **Honest scope:** We explicitly distinguish partial bounds, exact finite calculations, and full resolutions, and document any paywalled or inaccessible references.

## License

Software and verification scripts are released under the [MIT License](LICENSE).
