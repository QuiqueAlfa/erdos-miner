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
| **Erdős #668** | Verified partial results | Exact congruence classification of $H = K_3 \square K_3 \square K_3$ realizations (2 connected components), exact extensions for $n=28, 29, 30$ (2 isolated $H$-extensions + 1 isolated $W_7 \square D$ class with 85 contacts; 2 classes at $n=29$ with 89; $\ge 4$ classes at $n=30$ with 93), and conditional $C(28) \ge 3$ | [`problems/0668/`](problems/0668/) |
| **Erdős #329** | Verified partial result | Strict **$7/10 = 0.70 < 1/\sqrt{2}$** asymptotic ceiling on the contribution of any variable-base Erdős–Turán parabolic block $R = \{T+x+B(Q(x)\bmod p)\}$ (with arbitrary thinning) to any fixed infinite Sidon set $S$, forcing $\ge (0.30 - o(1))\sqrt{X}$ external marks to reach density $1$ | [`problems/0329/`](problems/0329/) |
| **Erdős #39** ($500) | Verified partial result | Nested sparse prefixes of $(x,x^2)$ over any odd-characteristic field satisfy **$\limsup (7v_j+2d_j)/a_j \ge 12$** (and finite-horizon uniform version), plus Frobenius fiber bound $|X| \le 2^v p^{d-v}$, forcing a strict **$9/19 < 1/2$** power ceiling for separate-coordinate and mixed carry-free integer encodings | [`problems/0039/`](problems/0039/) |
| **Erdős #1178** | Verified partial result | Strict new asymptotic upper bound **$f_3(n, 10, 7) \le \frac{10}{111}n^2 + O(n)$** ($b_7 \le 10/111 < 13/144$, gap $1/5328$) for **all simple 3-graphs** without linearity assumption, via $30s - 37\ell$ discharging, prism + 7th-triple compensation, and private-point twin incidence accounting | [`problems/1178/`](problems/1178/) |
| **Erdős #568** | Verified partial result | Uniform sub-$3/2$ Ramsey bound under the exact quadratic clique test: **$R(G, K_n) = O_G(n^2) \Rightarrow R(G, H) = O_G(m^{3/2 - \delta_0})$** with an **absolute constant $\delta_0 > 0$ independent of $G$** ($\delta_0 = 3\times 10^{-20}$ general, $\delta_3 = 10^{-9}$ for $\chi(G) \le 3$, and $O_G(m^{36/25}(\ln m)^{24/25})$ for bipartite $G$), powered by uniform $K_k$-supersaturation for $k$-partite $r$-degenerate graphs | [`problems/0568/`](problems/0568/) |
| **Erdős #554** | Verified partial result | Structural barrier theorems for the remaining open core $n = 2$ ($C_5$ vs. $K_3$): exact **$2d \ge j$** lower bound for the adaptive two-player feedback guessing game (pure Lean 4.36) and universal non-uniform spherical-packing ceiling **$N_s \le (40\sqrt{k/\log k})^k$** across all block schedules $t_1,\dots,t_s$ in the OpenAI / Davis / Soriano recursive palette-history framework | [`problems/0554/`](problems/0554/) |
| **Erdős #545** | Verified partial results | Self-contained 3-theorem suite on diagonal Ramsey numbers of near-complete graphs: exact **$R(\widehat{K}_{n,2} + t\text{ pendants}) = R(K_n)$** ($2t+p'\le n-3$), anchored small-deficiency absorption **$R(K_{n-s}\cup W) < R(K_n)$** for all fixed $s \ge 4$, $s=3$, and $s=2$ full-edge-budget brooms, plus median threshold separation **$R_{\mathrm{rand}}(K_{n+1}\setminus K_r)/R_{\mathrm{rand}}(H_{n,t}) \ge 2^{1/2-\alpha}$** (up to $\approx 1.310368$) in $G(N,1/2)$ | [`problems/0545/`](problems/0545/) |
| **Erdős #256** | Verified partial result | Sharp unconditional asymptotic & explicit upper bound for distinct-exponent Erdős–Szekeres products: for every $n \ge 2$, $\exists S \subset \{1,\dots,2n\}$ with $|S|=n$ such that **$\log f^*(n) \le \sqrt{\frac{\pi^2}{12}(2n+1)(\log(\pi e n(3n+1))+1/2)} + \log 2 = \frac{\pi}{\sqrt{3}}\sqrt{n\log n} + O(\sqrt{n/\log n})$**, eliminating the $\log\log n$ factor of Bourgain–Chang (2018) with explicit constant $\pi/\sqrt{3}$ | [`problems/0256/`](problems/0256/) |
| **Erdős #660** | Verified partial result | Uniform **$\Omega_\varepsilon(n^{6/7 - \varepsilon})$** ($6/7 \approx 0.8571$) distinct-distances lower bound across all five irreducible non-spherical quadrics of revolution in $\mathbb{R}^3$ (unconditional on circular cylinders, circular paraboloids, and spheroids; under convex position / no 3 collinear on circular cones and 1-sheeted hyperboloids), improving both Sharir–Solomon (2017, $7/9$) and Mathialagan–Sheffer (DCG 2023, $32/39$) | [`problems/0660/`](problems/0660/) |
| **Erdős #589** | Verified partial results | Strict new global upper bound **$g(N) = f(N, 3) = O(N^{5/6}(\log N)^{1/6})$** (eliminating the $N^{o(1)}$ factor of Balogh–Solymosi 2018), log-free uniform bound **$f(N, s) = O(N^{5/6}/\sqrt{s})$** for $4 \le s \le N^{1/3}$ (eliminating $N^{o(1)}$ in Balogh–Clemen–Dumitrescu–Liu 2026), exact log-free order **$\alpha([n]^3_p) = \Theta(\min(pn^3, p^{1/3}n^2))$**, and exact resolution **$\alpha(R_{\mathrm{BS}}) = \Theta(N^{5/6}(\log N)^{1/4})$** w.h.p. | [`problems/0589/`](problems/0589/) |
| **Erdős #1208** | Verified partial results | Strict unconditional polynomial exponent improvement in **all dimensions $d \ge 3$** over CFGHUZ (2015): **$F_3(n) \gg_\varepsilon n^{2/11 - \varepsilon}$** ($s_3(t) \ll_\varepsilon t^{11/2 + \varepsilon}$) and **$F_d(n) \gg_{d,\varepsilon} n^{2/(6d-7) - \varepsilon}$** ($s_d(t), H_d(t) \ll_{d,\varepsilon} t^{3d - 7/2 + \varepsilon}$), via antipode-free stereographic projection $\mathbb{S}^3 \to \mathbb{R}^3$, Basit–Sheffer (2014) $k$-non-degenerate sphere incidences, and self-contained rainbow-$K_t$ induction | [`problems/1208/`](problems/1208/) |

## Methodology & Verification Standards

1. **Exact arithmetic:** All final certificate verifications use exact arbitrary-precision integers and `fractions.Fraction` (no floating-point decisions).
2. **Independent blind checking:** Each result is verified by a second checker written strictly from the mathematical specification, without seeing the search code, and tested against adversarial mutations.
3. **Adversarial review:** Before publication, the written proof and certificates undergo a separate read-only adversarial audit aimed at finding counterexamples, convention gaps, or parser bugs.
4. **Honest scope:** We explicitly distinguish partial bounds, exact finite calculations, and full resolutions, and document any paywalled or inaccessible references.

## License

Software and verification scripts are released under the [MIT License](LICENSE).
