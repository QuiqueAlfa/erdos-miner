# Reproduction Guide — Erdős Problem #644

## Requirements

- Python 3.10 or newer (tested on Python 3.13.1), **standard library only**.
- Run **without** `-O` (`checks/verify.py` explicitly rejects `-O`; `checks/independent_verify.py` does not rely on `assert`).

## 1. Exact Primary Verifier + Built-in Negative Controls

From `problems/0644/`:

```bash
python -I -B checks/verify.py \
  certificates/r11_127_200.txt \
  certificates/r12_121_200.txt \
  certificates/r13_29_50.txt \
  certificates/r14_111_200.txt
```

Expected output:

```text
OK r=11 c=127/200=0.63500 hojas=27 planes=17 K=6: f(k,11) <= ceil(127/200*k)+6
   controles negativos rechazados: 6/6
OK r=12 c=121/200=0.60500 hojas=18 planes=18 K=9: f(k,12) <= ceil(121/200*k)+9
   controles negativos rechazados: 6/6
OK r=13 c=29/50=0.58000 hojas=28 planes=26 K=11: f(k,13) <= ceil(29/50*k)+11
   controles negativos rechazados: 6/6
OK r=14 c=111/200=0.55500 hojas=34 planes=27 K=13: f(k,14) <= ceil(111/200*k)+13
   controles negativos rechazados: 6/6
```

## 2. Independent Exact Verifier (Zero Shared Code, No `assert`)

From `problems/0644/`:

```bash
python -I -B checks/independent_verify.py certificates/r11_127_200.txt
python -I -B checks/independent_verify.py certificates/r12_121_200.txt
python -I -B checks/independent_verify.py certificates/r13_29_50.txt
python -I -B checks/independent_verify.py certificates/r14_111_200.txt
```

Each invocation runs in under 0.5 s and verifies:
1. Exact header, plan cross-intersection property, and preorder tree consumption.
2. All leaf vertices lie inside $Q_c$; the 4 root tetrahedra have pairwise disjoint interiors; the exact rational sum of leaf volumes equals $\operatorname{Vol}(Q_c)$ computed independently by polynomial integration.
3. Exact integer cross-multiplication feasibility at every leaf vertex (nonnegative weights, cell coverage $\ge p(Z)$, element loads $\le c$).
4. Exact barycentric leaf lookup and interpolated feasibility at 3,200 deterministic rational points in $Q_c$ (7 vertices, 180 boundary points, 3,013 interior points; seed `6442026`).

Every command exits with status `0` and prints `RESULTADO: CUMPLE`.

## 3. Certificate SHA-256 Checksums

```text
5b374a10272b605f6f7b2e605e1a2eb52055aeb610121bd08364311dd75f1b7f  certificates/r11_127_200.txt
0bd58156271643c08e447485e4d8e542a3be341be92c0695e56b0459e9fb3275  certificates/r12_121_200.txt
89a0cec07b5819e773e465a0a54141420af982d47e802b177800ff31f7971ec6  certificates/r13_29_50.txt
bacbc74fd856318b0355cb3794900d3e76b4913745918bdbf6d46fb3cc4f8860  certificates/r14_111_200.txt
```
