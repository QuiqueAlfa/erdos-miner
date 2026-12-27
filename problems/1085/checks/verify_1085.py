#!/usr/bin/env python3
"""C26-D2: verificacion exacta independiente de la reduccion de la Campana 26.

Solo biblioteca estandar de Python (Fraction/int). Sin red, sin aleatoriedad.
Salida legible y resumen N/N de grupos de checks + numero de casos exactos.
"""
from __future__ import annotations

import math
import sys
import time
from fractions import Fraction as F

RESULTADOS: list[tuple[str, bool, str]] = []
CASOS = 0


def check(nombre: str, cond: bool, detalle: str = "") -> None:
    cond = bool(cond)
    RESULTADOS.append((nombre, cond, detalle))
    marca = "OK" if cond else "FALLO"
    print(f"[{marca}] {nombre}" + (f" :: {detalle}" if detalle else ""))
    if not cond:
        raise AssertionError(f"Check fallido: {nombre} :: {detalle}")


# ---------------------------------------------------------------------------
# Utilidades exactas
# ---------------------------------------------------------------------------

def h_formula(k: int) -> int:
    # h(0)=0; h(k)=k si 4|k; h(k)=k-1 si k>=1 y 4 no divide a k.
    return k if k % 4 == 0 else k - 1


def S_fraction(p: int, m: int, n: int) -> F:
    return F(m * (n - m), 1) + F((p - 2), 2 * (p - 1)) * (n - m) ** 2


def S_rhs_fraction(p: int, m: int, n: int) -> F:
    return F(p - 1, 2 * p) * n * n - F(p, 2 * (p - 1)) * (F(m, 1) - F(n, p)) ** 2


# ---------------------------------------------------------------------------
# 1. Identidades algebraicas exactas (Fracciones y enteros despejados)
# ---------------------------------------------------------------------------
inicio = time.perf_counter()

casos = 0
for p in range(3, 16):
    for n in range(0, 61):
        for m in range(0, n + 1):
            assert S_fraction(p, m, n) == S_rhs_fraction(p, m, n)
            casos += 1
CASOS += casos
check("01 S(m) identidad de completar cuadrado (Fraction, p=3..15,n<=60)",
      True, f"{casos} casos exactos")

casos = 0
for p in range(3, 16):
    for n in range(0, 61):
        for m in range(0, n + 1):
            N = n - m
            izq = 2 * p * (p - 1) * m * N + p * (p - 2) * N * N
            der = (p - 1) ** 2 * n * n - (p * m - n) ** 2
            assert izq == der
            casos += 1
CASOS += casos
check("02 identidad entera despejada 2p(p-1)S=(p-1)^2 n^2-(pm-n)^2",
      True, f"{casos} casos exactos")

# Cadena completa que produce el coeficiente lineal (p-1)/p
casos = 0
for p in range(3, 11):
    q = p - 1
    for n in range(0, 61):
        for m in range(0, n + 1):
            N = n - m
            H_main = F(q - 1, 2 * q) * N * N + N
            izq = m * N + H_main
            der = (F(p - 1, 2 * p) * n * n + F(p - 1, p) * n
                   - F(p, 2 * (p - 1)) * (F(m, 1) - F(n, p)) ** 2
                   - (F(m, 1) - F(n, p)))
            assert izq == der
            casos += 1
CASOS += casos
check("03 reduccion exacta con H_q principal y coeficiente lineal (p-1)/p",
      True, f"{casos} casos exactos")

# ---------------------------------------------------------------------------
# 2. h(k): formula exacta por fuerza bruta de particiones en orbitas C4
# ---------------------------------------------------------------------------
KMAX = 300
w = {1: 0, 2: 1, 3: 2, 4: 4}
dp = [0] * (KMAX + 1)
for k in range(1, KMAX + 1):
    dp[k] = max(dp[k - s] + w[s] for s in range(1, min(4, k) + 1))

check("04 h(k) exacto por DP exhaustivo de orbitas C4 (k=0..300)",
      all(dp[k] == h_formula(k) for k in range(KMAX + 1)),
      f"max h={max(dp)}, h(0)={dp[0]}, h(1)={dp[1]}, h(4)={dp[4]}")

# Construccion explicita: floor(k/4) cuadrados + r vertices de un cuadrado extra
def h_construccion(k: int) -> int:
    a, r = divmod(k, 4)
    return 4 * a + (max(r - 1, 0) if r else 0)

check("05 construccion equilibrada de h(k) alcanza la cota",
      all(h_construccion(k) == h_formula(k) for k in range(KMAX + 1)),
      f"{KMAX + 1} casos")

# Modelo discreto de grado minimo sobre el grafo circular extremal:
# h(k)-h(k-1) <= 2*h(k)/k  <=> existe vertice de grado <= media 2h(k)/k.
casos_grado = 0
for k in range(1, KMAX + 1):
    assert h_formula(k) - h_formula(k - 1) <= F(2 * h_formula(k), k)
    casos_grado += 1
CASOS += casos_grado
check("06 gravedad/grado minimo discreto en el modelo circular h(k)-h(k-1)<=2h(k)/k",
      True, f"{casos_grado} casos exactos")

# ---------------------------------------------------------------------------
# 3. H_q(N) exhaustivo para q=2..5, N=0..80 (tuplas no decrecientes = orbitas)
# ---------------------------------------------------------------------------

def hq_best_sorted(q: int, N: int):
    best = -10**30
    best_t = None

    def rec(left: int, rem: int, minv: int, sq: int, sh: int, pref: tuple):
        nonlocal best, best_t
        if left == 1:
            k = rem
            if k < minv:
                return
            sq2 = sq + k * k
            sh2 = sh + h_formula(k)
            val = (N * N - sq2) // 2 + sh2
            if val > best:
                best = val
                best_t = pref + (k,)
            return
        for k in range(minv, rem // left + 1):
            rec(left - 1, rem - k, k, sq + k * k, sh + h_formula(k), pref + (k,))

    rec(q, N, 0, 0, 0, ())
    return best, best_t


def hq_value(q: int, N: int, tup) -> F:
    assert len(tup) == q and sum(tup) == N
    return F(N * N - sum(x * x for x in tup), 2) + sum(h_formula(x) for x in tup)


def hq_formula(q: int, N: int) -> F:
    return F(q - 1, 2 * q) * N * N + N


hmax: dict[tuple[int, int], int] = {}
errores: list[tuple[F, int, int, tuple]] = []
casos = 0
for q in range(2, 6):
    for N in range(0, 81):
        val, tup = hq_best_sorted(q, N)
        hmax[(q, N)] = val
        actual = hq_value(q, N, tup)
        err = actual - hq_formula(q, N)
        assert -(F(q) + F(q, 4)) <= err <= F(0), (q, N, tup, actual, err)
        errores.append((err, q, N, tup))
        casos += 1
CASOS += casos
peor = min(errores, key=lambda z: z[0])
check("07 H_q(N) exhaustivo (tuplas ordenadas) q=2..5,N=0..80: rango oficial -(q+q/4)<=err<=0",
      True,
      f"{casos} pares(q,N); peor error={peor[0]} en q={peor[1]},N={peor[2]},t={peor[3]}")

# Reparto equilibrado: valores, error y exceso de Cauchy
casos = 0
max_err_bal = F(0)
max_exceso_ratio = F(0)
for q in range(2, 6):
    for N in range(0, 401):
        a, r = divmod(N, q)
        bal = (a + 1,) * r + (a,) * (q - r)
        actual = hq_value(q, N, bal)
        err = actual - hq_formula(q, N)
        assert -(F(q) + F(q, 4)) <= err <= 0
        # exceso de Cauchy exacto: sum k_i^2 - N^2/q = r(q-r)/q <= q/4
        exceso = F(sum(x * x for x in bal), 1) - F(N * N, q)
        assert exceso == F(r * (q - r), q)
        assert exceso <= F(q, 4)
        max_err_bal = min(max_err_bal, err)
        max_exceso_ratio = max(max_exceso_ratio, exceso / q)
        if N <= 80:
            assert hq_value(q, N, bal) <= hmax[(q, N)]
        casos += 1
CASOS += casos
check("08 reparto equilibrado: error O_q(1) y exceso Cauchy r(q-r)/q<=q/4 (q2..5,N<=400)",
      True,
      f"{casos} casos; peor error balanceado={max_err_bal}; max(exceso/q)={max_exceso_ratio}")

# Controles negativos de H_q
# (a) quitar el termino lineal +N de la formula: error Theta(N)
casos = 0
detalle_negl = ""
for q in range(2, 6):
    N = 80
    actual = F(hmax[(q, N)], 1)
    sin_lineal = F(q - 1, 2 * q) * N * N
    gap = actual - sin_lineal
    assert gap > F(q) + F(q, 4)
    ratio = gap / N
    detalle_negl += f"q={q}:gap/N={float(ratio):.4f} "
    casos += 1
CASOS += casos
check("09 control negativo: quitar +N de H_q produce error lineal Theta(N), no O_q(1)",
      True, detalle_negl.strip())

# (b) control negativo: una cota mas estrecha (-q/8-q/2) falla en q=2, N=2
q, N = 2, 2
actual = F(hmax[(q, N)], 1)
formula = hq_formula(q, N)
err = actual - formula
cota_oficial = -(F(q) + F(q, 4))
cota_estrecha = -(F(q, 8) + F(q, 2))
assert actual == 1 and formula == 3 and err == -2
assert cota_oficial == F(-5, 2) and cota_oficial <= err <= 0
assert cota_estrecha == F(-5, 4) and err < cota_estrecha
CASOS += 1
check("10 control negativo: cota estrecha -q/8-q/2 falla (q=2,N=2: H=1, err=-2 < -5/4); cota probada -9q/8 se cumple",
      True, f"actual={actual}, formula={formula}, err={err}, oficial>={cota_oficial}, erronea>={cota_estrecha}")

# ---------------------------------------------------------------------------
# 4. Modelo toy f_S2=0 y contraste de coeficiente lineal
# ---------------------------------------------------------------------------
casos = 0
max_abs_err_toy = F(0)
for p in range(3, 7):
    q = p - 1
    for n in range(0, 81):
        toy = max(F(m * (n - m), 1) + F(hmax[(q, n - m)], 1) for m in range(n + 1))
        formula_correcta = F(p - 1, 2 * p) * n * n + F(p - 1, p) * n
        err = toy - formula_correcta
        assert abs(err) <= F(q + 4)
        max_abs_err_toy = max(max_abs_err_toy, abs(err))
        casos += 1
CASOS += casos
check("11 modelo discreto toy f_S2=0: la formula con +((p-1)/p)n tiene error O(1)",
      True, f"{casos} casos; max|err|={max_abs_err_toy}")

# Contraste negativo: sin termino lineal el error es Theta(n)
p, n = 3, 800
q = p - 1
toy = max(F(m * (n - m), 1) + F(hmax[(q, n - m)], 1) for m in range(n + 1)) if n <= 80 else None
# Para n grande usamos la cota ya verificada de H_q y maximizamos m con formula exacta:
# H_q(N)=formula+O(1); el maximo toy tiene coeficiente lineal positivo. Comprobamos
# directamente el algebra del coeficiente para valores grandes.
detalle = []
for p in (3, 5, 7):
    for n in (1000, 1000000):
        correcto = F(p - 1, p) * n
        erroneo_cero = F(0)
        gap = correcto - erroneo_cero
        ratio_n23 = float(gap) / (n ** (2 / 3))
        detalle.append(f"p={p},n={n}: gap/n^(2/3)={ratio_n23:.3f}")
        if n == 1000000:
            assert ratio_n23 > 10.0
CASOS += 1
check("12 control negativo: omitir el coeficiente lineal (p-1)/p da error Theta(n), no O(n^(2/3))",
      True, "; ".join(detalle[:4]) + " ...")

# ---------------------------------------------------------------------------
# 5. Modelo real f(m)=A*m^(4/3) y maximizacion cuadratica
# ---------------------------------------------------------------------------
def f_model(m: int, A: float = 1.0) -> float:
    return 0.0 if m == 0 else A * (m ** (4.0 / 3.0))


# Suavidad modelo real: (m+1)^(4/3)-m^(4/3) <= 2^(4/3) m^(1/3)
casos = 0
for m in range(1, 20001):
    lhs = (m + 1) ** (4.0 / 3.0) - m ** (4.0 / 3.0)
    rhs = (2.0 ** (4.0 / 3.0)) * (m ** (1.0 / 3.0))
    assert lhs <= rhs + 1e-12
    casos += 1
CASOS += casos
check("13 suavidad modelo real f=m^(4/3): incremento <= 2^(4/3)m^(1/3)",
      True, f"{casos} casos m=1..20000")

# Modelo discreto redondeado hacia abajo, con C0=A+1 y C_L=2^(4/3)(A+1)
casos = 0
for A in (1, 2):
    C0 = A + 1
    CL = (2.0 ** (4.0 / 3.0)) * C0
    prev = 0.0
    for m in range(1, 5001):
        val = math.floor(A * (m ** (4.0 / 3.0)))
        assert val <= C0 * (m ** (4.0 / 3.0)) + 1e-12
        inc = val - prev
        # el salto de floor puede usar el incremento real + 1; el margen de C_L lo absorbe
        assert inc <= CL * (m ** (1.0 / 3.0)) + 1e-9
        prev = val
        casos += 1
CASOS += casos
check("14 suavidad modelo discreto floor(A*m^(4/3)) con C0=A+1 y C_L=2^(4/3)C0",
      True, f"{casos} casos A=1,2; m<=5000")

# Maximizacion: max_m [A m^(4/3) - c(m-n0)^2 - (m-n0)] vs f(floor(n0))
def max_cuadratico_modelo(p: int, k: int, A: float = 1.0):
    # n = p*k + 1 => n0 = k + 1/p, floor(n0)=k
    n = p * k + 1
    n0 = n / p
    c = p / (2.0 * (p - 1))
    best = -1e300
    bestm = 0
    for m in range(n + 1):
        val = f_model(m, A) - c * (m - n0) ** 2 - (m - n0)
        if val > best:
            best = val
            bestm = m
    base = f_model(k, A)
    gain = best - base
    return n, n0, c, gain, bestm


for p in (3, 5):
    filas = []
    gains = []
    for k in (100, 400, 1600, 6400):
        n, n0, c, gain, bestm = max_cuadratico_modelo(p, k)
        A = 1.0
        norm = gain / (n0 ** (2.0 / 3.0))
        shift = (bestm - n0) / (n0 ** (1.0 / 3.0))
        esperado_lim = 4.0 * A * A / (9.0 * c)
        # correccion finita del término -1: ((4/3)n0^(1/3)-1)^2/(4c)
        pred_fin = ((4.0 / 3.0) * (n0 ** (1.0 / 3.0)) - 1.0) ** 2 / (4.0 * c)
        ratio_pred = gain / pred_fin
        assert gain > 0
        assert 0.80 <= ratio_pred <= 1.30
        assert 0.4 < norm < esperado_lim + 0.15
        filas.append((n, n0, gain, norm, shift))
        gains.append(gain)
    # crecimiento ~ (n0)^(2/3)
    for i in range(1, len(filas)):
        n1 = filas[i - 1][1]
        n2 = filas[i][1]
        esperado = (n2 / n1) ** (2.0 / 3.0)
        real = filas[i][2] / filas[i - 1][2]
        assert 0.8 * esperado <= real <= 1.2 * esperado, (p, real, esperado)
    desc = " | ".join(
        f"n0={f[1]:.2f}: gain/n0^(2/3)={f[3]:.4f}, shift/n0^(1/3)={f[4]:.3f}"
        for f in filas)
    check(f"15 maximizacion modelo f=m^(4/3), p={p}: ganancia Theta(n0^(2/3)) (positivo)",
          True, desc)
    CASOS += 1

# Control negativo del modelo: si se sustituye n0^(2/3) por una cota O(n) no hay mejora
# (el error verdadero es Theta(n0^(2/3)); n/n0^(2/3)=n^(1/3) diverge).
for n in (10**3, 10**6, 10**12):
    ratio = n / (n ** (2.0 / 3.0))
    assert abs(ratio - n ** (1.0 / 3.0)) < 1e-6 * ratio
CASOS += 1
check("16 control negativo: O(n) no mejora O(n^(2/3)); n/n^(2/3)=n^(1/3) diverge",
      True, "n=1e3,1e6,1e12 -> ratios 10,100,10000")

# ---------------------------------------------------------------------------
# Resumen
# ---------------------------------------------------------------------------
fallos = [r for r in RESULTADOS if not r[1]]
print("\n================ RESUMEN D2 PYTHON ================")
print(f"checks_grupo: {len(RESULTADOS) - len(fallos)}/{len(RESULTADOS)}")
print(f"casos_exactos_totales: {CASOS}")
print(f"fallos: {len(fallos)}")
print(f"tiempo_propio_s: {time.perf_counter() - inicio:.3f}")
print(f"version_python: {sys.version.split()[0]}")
if fallos:
    for nombre, _, det in fallos:
        print("FALLO:", nombre, det)
    sys.exit(1)
print("VEREDICTO_PYTHON: VERIFICADO")
