#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Comprobador independiente y exacto para los certificados de la carpeta ciego.

Usa SOLO biblioteca estandar de Python 3.13.
Toda la aritmetica de decision es entera o fractions.Fraction (sin float).
No se usa assert para decidir: todos los fallos se plantean con Rechazo.
"""

import sys
import random
from fractions import Fraction

SEED_FIJA = 6442026
PUNTOS_POR_DEFECTO = 3200


class Rechazo(Exception):
    """Fallo de verificacion (rechazo del certificado)."""
    pass


def exige(cond, msg):
    if not cond:
        raise Rechazo(msg)


def entero(tok, que):
    try:
        # int() admite signos y espacios ya separados por split(); rechazamos
        # representaciones raras con '_' o bases no decimales.
        if tok.strip() != tok or tok == "" or "_" in tok:
            raise ValueError
        if tok.startswith(("+", "-")):
            cuerpo = tok[1:]
        else:
            cuerpo = tok
        if not cuerpo.isdigit():
            raise ValueError
        return int(tok, 10)
    except Exception:
        raise Rechazo(f"entero invalido para {que}: {tok!r}")


def parsear_fichero(path):
    with open(path, "r", encoding="utf-8") as f:
        texto = f.read()
    # splitlines() quita CR/LF; no aceptamos lineas vacias sueltas.
    lineas = texto.splitlines()
    exige(len(lineas) >= 6, "fichero demasiado corto")

    # r R
    t = lineas[0].split()
    exige(len(t) == 2 and t[0] == "r", "linea 1 debe ser 'r R'")
    r = entero(t[1], "r")
    exige(r >= 4, f"r debe ser >= 4 (r={r})")
    m = r - 3

    # c num den
    t = lineas[1].split()
    exige(len(t) == 3 and t[0] == "c", "linea 2 debe ser 'c num den'")
    c_num = entero(t[1], "c.num")
    c_den = entero(t[2], "c.den")
    exige(c_den > 0, "denominador de c debe ser > 0")
    c = Fraction(c_num, c_den)
    exige(Fraction(1, 2) <= c < 1, f"c debe cumplir 1/2 <= c < 1 (c={c})")

    # den D
    t = lineas[2].split()
    exige(len(t) == 2 and t[0] == "den", "linea 3 debe ser 'den D'")
    D = entero(t[1], "den")
    exige(D > 0, f"D debe ser > 0 (D={D})")

    # planes N
    t = lineas[3].split()
    exige(len(t) == 2 and t[0] == "planes", "linea 4 debe ser 'planes N'")
    N = entero(t[1], "planes")
    exige(N >= 1, f"numero de planes debe ser >= 1 (N={N})")

    pos = 4
    exige(pos + N <= len(lineas), "no hay lineas suficientes para los planes")
    planes = []
    for pi in range(N):
        linea = lineas[pos]
        pos += 1
        bloques = linea.split(" ; ")
        exige(len(bloques) == 6,
              f"plan {pi}: se esperaban 6 bloques separados por ' ; ' (hay {len(bloques)})")
        plan = []
        for ci, bloque in enumerate(bloques):
            toks = bloque.split()
            exige(len(toks) >= 2, f"plan {pi} celda {ci}: bloque incompleto")
            k = entero(toks[0], f"plan {pi} celda {ci} cuantos")
            exige(k >= 1, f"plan {pi} celda {ci}: lista de tipos vacia")
            exige(len(toks) == k + 1,
                  f"plan {pi} celda {ci}: cuantos={k} pero hay {len(toks)-1} mascaras")
            mascaras = []
            for mt in toks[1:]:
                mk = entero(mt, f"plan {pi} celda {ci} mascara")
                exige(1 <= mk < (1 << m),
                      f"plan {pi} celda {ci}: mascara {mk} fuera de 1..{(1<<m)-1}")
                mascaras.append(mk)
            exige(len(set(mascaras)) == len(mascaras),
                  f"plan {pi} celda {ci}: mascaras repetidas")
            plan.append(mascaras)
        # Pares en conflicto: PA-PB, PA-PC, PB-PC, PA-SA, PB-SB, PC-SC
        pares_conflicto = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5))
        for a, b in pares_conflicto:
            for ma in plan[a]:
                for mb in plan[b]:
                    exige((ma & mb) != 0,
                          f"plan {pi}: celda {a} mascara {ma} no corta a celda {b} mascara {mb}")
        planes.append(plan)

    exige(pos < len(lineas), "falta la linea 'arbol M'")
    t = lineas[pos].split()
    exige(len(t) == 2 and t[0] == "arbol", "se esperaba 'arbol M'")
    M = entero(t[1], "arbol")
    exige(M >= 1, f"M debe ser >= 1 (M={M})")
    pos += 1
    exige(len(lineas) - pos == M,
          f"arbol declara M={M} lineas pero quedan {len(lineas)-pos}")
    fin = len(lineas)

    # Tamano total (numero de pesos por vertice) de cada plan y offsets por celda.
    plan_offsets = []
    plan_total = []
    plan_flat = []
    for plan in planes:
        offs = [0]
        flat = []
        for ci, mascaras in enumerate(plan):
            for mk in mascaras:
                flat.append((ci, mk))
            offs.append(len(flat))
        plan_offsets.append(offs)
        plan_total.append(len(flat))
        plan_flat.append(flat)

    # Parseo estricto en preorden de exactamente cuatro arboles.
    idx = [pos]
    max_depth = [0]

    def parse_nodo(depth):
        if depth > max_depth[0]:
            max_depth[0] = depth
        if idx[0] >= fin:
            raise Rechazo("arbol incompleto: se acaban las lineas antes de completar la preorden")
        toks = lineas[idx[0]].split()
        exige(len(toks) >= 1, f"linea de arbol vacia en linea {idx[0]+1}")
        idx[0] += 1
        if toks[0] == "S":
            exige(len(toks) == 3, f"S debe tener 3 tokens (linea {idx[0]})")
            i = entero(toks[1], "S.i")
            j = entero(toks[2], "S.j")
            exige(0 <= i <= 3 and 0 <= j <= 3,
                  f"S con indices fuera de 0..3: S {i} {j}")
            exige(i != j, f"S con vertices iguales: S {i} {j}")
            izq = parse_nodo(depth + 1)
            der = parse_nodo(depth + 1)
            return {"tipo": "S", "i": i, "j": j, "izq": izq, "der": der, "depth": depth}
        elif toks[0] == "L":
            exige(len(toks) >= 2, f"L incompleta (linea {idx[0]})")
            p = entero(toks[1], "L.p")
            exige(0 <= p < N, f"L con indice de plan fuera de rango: {p} (planes={N})")
            npes = plan_total[p]
            exige(len(toks) == 2 + 4 * npes,
                  f"L plan {p}: se esperaban {4*npes} pesos y hay {len(toks)-2}")
            ws = [entero(tok, "peso") for tok in toks[2:]]
            for w in ws:
                exige(w >= 0, f"L plan {p}: peso negativo {w}")
            return {"tipo": "L", "p": p, "ws": ws, "depth": depth}
        else:
            raise Rechazo(f"linea de arbol desconocida: {toks[0]!r} (linea {idx[0]})")

    arboles = []
    for _ in range(4):
        if idx[0] >= fin:
            raise Rechazo("se acabaron las lineas antes de los cuatro arboles")
        arboles.append(parse_nodo(0))
    exige(idx[0] == fin,
          f"el bosque de cuatro arboles no consume todas las lineas (quedan {fin-idx[0]})")

    return {
        "path": path, "r": r, "m": m, "c": c, "D": D, "N": N,
        "planes": planes, "plan_offsets": plan_offsets,
        "plan_total": plan_total, "plan_flat": plan_flat,
        "M": M, "arboles": arboles, "max_depth": max_depth[0],
    }


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def restar(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def suma(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def baricentricas(vs, X):
    """Devuelve (Delta, [n0,n1,n2,n3]) con lambda_k = n_k/Delta, Delta>0.
    Si el tetraedro es degenerado devuelve None."""
    v0, v1, v2, v3 = vs
    e0 = restar(v0, v3)
    e1 = restar(v1, v3)
    e2 = restar(v2, v3)
    Delta = det3(e0, e1, e2)
    if Delta == 0:
        return None
    x = restar(X, v3)
    n0 = det3(x, e1, e2)
    n1 = det3(e0, x, e2)
    n2 = det3(e0, e1, x)
    n3 = Delta - n0 - n1 - n2
    if Delta < 0:
        Delta = -Delta
        n0, n1, n2, n3 = -n0, -n1, -n2, -n3
    return Delta, [n0, n1, n2, n3]


def main():
    args = sys.argv[1:]
    if len(args) < 1:
        print("uso: comprueba.py FICHERO")
        return 2
    path = args[0]
    seed = SEED_FIJA
    n_puntos = PUNTOS_POR_DEFECTO
    i = 1
    while i < len(args):
        if args[i] == "--seed" and i + 1 < len(args):
            seed = int(args[i + 1]); i += 2
        elif args[i] == "--puntos" and i + 1 < len(args):
            n_puntos = int(args[i + 1]); i += 2
        else:
            print(f"argumento no reconocido: {args[i]}")
            return 2
    exige(n_puntos >= 3000, "por especificacion se exigen al menos 3000 puntos")

    d = parsear_fichero(path)
    r, m, c, D, N = d["r"], d["m"], d["c"], d["D"], d["N"]
    planes = d["planes"]
    plan_offsets = d["plan_offsets"]
    plan_total = d["plan_total"]
    plan_flat = d["plan_flat"]
    cnum, cden = c.numerator, c.denominator
    s = 1 - c
    u = (2 - c) / 2

    # ---------- Geometria entera de Q_c ----------
    # Denominador BASE = 2*cden: todos los vertices de las raices son enteros sobre BASE.
    BASE = 2 * cden
    q = cden
    p = cnum
    O = (0, 0, 0)
    s0 = (2 * (q - p), 0, 0)
    s1 = (2 * (q - p), q, 0)
    s2 = (2 * (q - p), q, q)
    u0 = (0, 2 * q - p, 0)
    u1 = (0, 2 * q - p, p)
    h = (0, q, q)
    # comprobacion de que corresponden a las formulas de la especificacion
    exige(Fraction(s0[0], BASE) == s and Fraction(s1[0], BASE) == s and Fraction(s2[0], BASE) == s,
          "error interno formulas s")
    exige(Fraction(u0[1], BASE) == u and Fraction(u1[1], BASE) == u and
          Fraction(u1[2], BASE) == 1 - u, "error interno formulas u")
    exige(Fraction(h[1], BASE) == Fraction(1, 2) and Fraction(h[2], BASE) == Fraction(1, 2),
          "error interno formulas h")

    VERT = {"O": O, "s0": s0, "s1": s1, "s2": s2, "u0": u0, "u1": u1, "h": h}
    raices_nombres = [
        ("O", "s0", "s1", "s2"),
        ("O", "u0", "u1", "s2"),
        ("O", "u0", "s1", "s2"),
        ("O", "u1", "h", "s2"),
    ]
    ESC = 1 << d["max_depth"]
    TD = BASE * ESC  # denominador comun de todos los vertices del arbol

    def escalar(v, f):
        return (v[0] * f, v[1] * f, v[2] * f)

    raices_vert = [tuple(escalar(VERT[n], ESC) for n in rn) for rn in raices_nombres]

    # ---------- Desigualdades de Q_c (exactas, enteras sobre TD) ----------
    def en_Qc(v):
        g, a, b = v
        # 0<=g<=1-c ; 0<=b<=a ; 2a+g <= 2-c ; a+b <= 1 ; (a>=0 implicita)
        return (g >= 0 and q * g <= (q - p) * TD and
                a >= 0 and b >= 0 and b <= a and
                q * (2 * a + g) <= (2 * q - p) * TD and
                a + b <= TD)

    def facetas_tight(v):
        g, a, b = v
        ts = []
        if g == 0: ts.append("g=0")
        if q * g == (q - p) * TD: ts.append("g=1-c")
        if b == 0: ts.append("b=0")
        if b == a: ts.append("b=a")
        if q * (2 * a + g) == (2 * q - p) * TD: ts.append("2a+g=2-c")
        if a + b == TD: ts.append("a+b=1")
        return ts

    # Los 7 vertices de Q_c satisfacen las desigualdades
    for nombre, v in VERT.items():
        vv = escalar(v, ESC)
        exige(en_Qc(vv), f"vertice {nombre} no cumple Q_c (error interno)")

    # ---------- Volumen exacto de Q_c por integracion ----------
    # Area de la seccion a g fijo: A(g) = M - M^2/2 - 1/4, M = u - g/2.
    # Integramos exactamente el polinomio en g entre 0 y s.
    # A(g) = (-u^2/2 + u - 1/4) + (u/2 - 1/2) g - g^2/8
    a0 = -u * u / 2 + u - Fraction(1, 4)
    a1 = u / 2 - Fraction(1, 2)
    a2 = Fraction(-1, 8)
    vol_Qc = a0 * s + a1 * s * s / 2 + a2 * s * s * s / 3
    # Construccion equivalente cerrada para doble comprobacion
    vol_Qc_cerrada = 2 * (u * u / 2 - u ** 3 / 6 - u / 4 + Fraction(1, 48))
    exige(vol_Qc == vol_Qc_cerrada, "error interno integracion volumen Q_c")

    # ---------- Construir geometria de los arboles ----------
    hojas = []
    hojas_por_raiz = [0, 0, 0, 0]

    def construir(nodo, verts, numero_raiz):
        nodo["verts"] = verts
        if nodo["tipo"] == "L":
            vol = Fraction(abs(det3(restar(verts[1], verts[0]),
                                    restar(verts[2], verts[0]),
                                    restar(verts[3], verts[0]))),
                           6 * TD ** 3)
            exige(vol > 0, f"hoja degenerada (volumen 0) con plan {nodo['p']}")
            nodo["vol"] = vol
            nodo["id"] = len(hojas)
            hojas.append(nodo)
            hojas_por_raiz[numero_raiz] += 1
            return
        i, j = nodo["i"], nodo["j"]
        vi, vj = verts[i], verts[j]
        M = []
        for k in range(3):
            sm = vi[k] + vj[k]
            exige(sm % 2 == 0, "error interno: punto medio no entero (profundidad)")
            M.append(sm // 2)
        M = tuple(M)
        c1 = list(verts); c1[j] = M; c1 = tuple(c1)
        c2 = list(verts); c2[i] = M; c2 = tuple(c2)
        construir(nodo["izq"], c1, numero_raiz)
        construir(nodo["der"], c2, numero_raiz)

    for ri, (arbol, verts) in enumerate(zip(d["arboles"], raices_vert)):
        # volumen positivo de la raiz
        vr = Fraction(abs(det3(restar(verts[1], verts[0]),
                               restar(verts[2], verts[0]),
                               restar(verts[3], verts[0]))),
                      6 * TD ** 3)
        exige(vr > 0, f"raiz {ri} degenerada")
        construir(arbol, verts, ri)

    # ---------- (a) todos los vertices de hoja cumplen Q_c ----------
    for nd in hojas:
        for k, v in enumerate(nd["verts"]):
            exige(en_Qc(v),
                  f"hoja {nd['id']} (plan {nd['p']}) vertice {k} fuera de Q_c: coords sobre {TD} = {v}")

    # ---------- Raices: dentro de Q_c, volumen total y separacion ----------
    for ri, rv in enumerate(raices_vert):
        for k, v in enumerate(rv):
            exige(en_Qc(v), f"raiz {ri} vertice {k} fuera de Q_c")

    def separadas_interiores(A, B):
        # Busca un plano de cara de A o de B que separe los interiores.
        for P, Q in ((A, B), (B, A)):
            for omit in range(4):
                f = [P[t] for t in range(4) if t != omit]
                p0, p1, p2 = f
                e1 = restar(p1, p0)
                e2 = restar(p2, p0)
                n = (e1[1] * e2[2] - e1[2] * e2[1],
                     e1[2] * e2[0] - e1[0] * e2[2],
                     e1[0] * e2[1] - e1[1] * e2[0])
                def val(x):
                    d = restar(x, p0)
                    return n[0] * d[0] + n[1] * d[1] + n[2] * d[2]
                vop = val(P[omit])
                if vop == 0:
                    continue
                if all(val(x) * vop <= 0 for x in Q):
                    return True
        return False

    for i in range(4):
        for j in range(i + 1, 4):
            exige(separadas_interiores(raices_vert[i], raices_vert[j]),
                  f"raices {i} y {j} no estan separadas por una cara (posible solape)")

    vol_hojas = sum((nd["vol"] for nd in hojas), Fraction(0))
    vol_raices = []
    for ri, rv in enumerate(raices_vert):
        vr = Fraction(abs(det3(restar(rv[1], rv[0]), restar(rv[2], rv[0]), restar(rv[3], rv[0]))),
                      6 * TD ** 3)
        vol_raices.append(vr)
    vol_hojas_por_raiz = [Fraction(0)] * 4
    for nd in hojas:
        # determinar raiz por pertenencia de su primer vertice? mejor acumular por recorrido:
        pass
    # recalcular volumen por raiz recorriendo de nuevo
    def vol_arbol(nodo):
        if nodo["tipo"] == "L":
            return nodo["vol"]
        return vol_arbol(nodo["izq"]) + vol_arbol(nodo["der"])
    for ri, arbol in enumerate(d["arboles"]):
        vol_hojas_por_raiz[ri] = vol_arbol(arbol)
        exige(vol_hojas_por_raiz[ri] == vol_raices[ri],
              f"el arbol {ri} no conserva el volumen de su raiz")
    exige(sum(vol_raices) == vol_Qc,
          f"la suma de volumenes de las cuatro raices ({sum(vol_raices)}) != volumen Q_c ({vol_Qc})")
    exige(vol_hojas == vol_Qc,
          f"(b) suma de volumenes de hojas ({vol_hojas}) != volumen exacto de Q_c ({vol_Qc})")

    # ---------- Comprobacion de factibilidad en vertices de hojas ----------
    # Flat entries: (celda, mascara). Offsets por celda.
    for nd in hojas:
        p_plan = nd["p"]
        flat = plan_flat[p_plan]
        offs = plan_offsets[p_plan]
        npes = plan_total[p_plan]
        ws = nd["ws"]
        exige(len(ws) == 4 * npes, "error interno longitud pesos")
        for k in range(4):
            nums = ws[k * npes:(k + 1) * npes]
            g, a, b = nd["verts"][k]
            tamanos = [a, b, g, TD - b - g, TD - a - g, TD - a - b]
            # suma de pesos por celda >= tamano
            for ci in range(6):
                s_num = sum(nums[offs[ci]:offs[ci + 1]])
                # s_num / D >= tamanos[ci] / TD
                exige(s_num * TD >= D * tamanos[ci],
                      f"hoja {nd['id']} plan {p_plan} vertice {k} celda {ci}: "
                      f"suma pesos {s_num}/{D} < tamano {tamanos[ci]}/{TD}")
            # cargas por elemento <= c
            for bit in range(m):
                maskbit = 1 << bit
                l_num = 0
                for j, (ci, mk) in enumerate(flat):
                    if mk & maskbit:
                        l_num += nums[j]
                # l_num / D <= p/q
                exige(l_num * cden <= p * D,
                      f"hoja {nd['id']} plan {p_plan} vertice {k} elemento {bit+1}: "
                      f"carga {l_num}/{D} > c={p}/{cden}")

    # ---------- (2) parametro K ----------
    planes_usados = sorted(set(nd["p"] for nd in hojas))
    max_count = 0
    min_count = None
    detalle_counts = {}
    for pi in planes_usados:
        flat = plan_flat[pi]
        counts = []
        for bit in range(m):
            maskbit = 1 << bit
            cnt = sum(1 for (ci, mk) in flat if mk & maskbit)
            counts.append(cnt)
            if cnt > max_count:
                max_count = cnt
            if min_count is None or cnt < min_count:
                min_count = cnt
        detalle_counts[pi] = counts
    # K minimo (y al menos 1) tal que para cada plan usado y cada i: count <= K+1
    K = max(1, max_count - 1)
    for pi in planes_usados:
        for cnt in detalle_counts[pi]:
            exige(cnt <= K + 1,
                  f"(2) plan usado {pi}: recuento {cnt} > K+1={K+1}")
    # comprobacion de que K es minimo con la restriccion K>=1
    if K > 1:
        exige(max_count > K, "error interno minimalidad de K")  # max_count = K+1

    # ---------- (c) puntos racionales de Q_c con semilla fija ----------
    # Muestreo exacto como combinacion convexa entera de los 7 vertices de Q_c.
    # Con coeficientes enteros que suman NN, la coordenada sobre G = TD*NN es
    # directamente sum k_j * (coord del vertice sobre TD).
    NN = 1_000_000
    G = TD * NN
    verts_Q = [VERT[n] for n in ("O", "u0", "u1", "h", "s0", "s1", "s2")]
    verts_Q_TD = [escalar(v, ESC) for v in verts_Q]

    def composicion_aleatoria(rng, total, partes):
        # partes enteros positivos que suman total
        if partes == 1:
            return [total]
        cortes = sorted(rng.sample(range(1, total), partes - 1))
        res = []
        prev = 0
        for ct in cortes:
            res.append(ct - prev)
            prev = ct
        res.append(total - prev)
        for x in res:
            exige(x > 0, "error interno composicion")
        return res

    def punto_combinacion(coefs, indices):
        # devuelve coordenadas enteras sobre G
        gx = ax = bx = 0
        for coef, j in zip(coefs, indices):
            v = verts_Q_TD[j]
            gx += coef * v[0]
            ax += coef * v[1]
            bx += coef * v[2]
        return (gx, ax, bx)

    def es_punto_valido_Qc(X):
        g, a, b = X
        return (g >= 0 and q * g <= (q - p) * G and
                a >= 0 and b >= 0 and b <= a and
                q * (2 * a + g) <= (2 * q - p) * G and
                a + b <= G)

    def es_borde(X):
        g, a, b = X
        return (g == 0 or q * g == (q - p) * G or b == 0 or b == a or
                q * (2 * a + g) == (2 * q - p) * G or a + b == G)

    rng = random.Random(seed)
    puntos = []  # (X, categoria)
    vistos = set()

    def anadir_punto(X, cat, forzar_borde=None):
        exige(es_punto_valido_Qc(X), f"punto generado fuera de Q_c: {X}")
        if cat == "vertices":
            pass
        elif cat == "borde":
            exige(es_borde(X), "punto de borde generado no esta en el borde")
        elif cat == "interior":
            exige(not es_borde(X), "punto interior generado esta en el borde")
        if forzar_borde is not None:
            pass
        if X not in vistos:
            vistos.add(X)
            puntos.append((X, cat))
            return True
        return False

    # 1) Los siete vertices de Q_c
    for j in range(7):
        coefs = [0] * 7; coefs[j] = NN
        X = punto_combinacion(coefs, range(7))
        anadir_punto(X, "vertices")

    # 2) Puntos del borde: 30 en el interior relativo de cada una de las 6 facetas
    #    (indices en verts_Q: 0 O,1 u0,2 u1,3 h,4 s0,5 s1,6 s2)
    facetas = [
        ("g=0", [0, 1, 2, 3]),
        ("g=1-c", [4, 5, 6]),
        ("b=0", [0, 1, 4, 5]),
        ("b=a", [0, 3, 4, 6]),
        ("a+b=1", [2, 3, 6]),
        ("2a+g=2-c", [1, 2, 5, 6]),
    ]
    # comprobar que los conjuntos de vertices de faceta son correctos
    def val_ineq_faceta(nombre, v):
        g, a, b = v
        if nombre == "g=0": return g == 0
        if nombre == "g=1-c": return q * g == (q - p) * TD
        if nombre == "b=0": return b == 0
        if nombre == "b=a": return b == a
        if nombre == "a+b=1": return a + b == TD
        if nombre == "2a+g=2-c": return q * (2 * a + g) == (2 * q - p) * TD
        return False
    for nombre, inds in facetas:
        for j, v in enumerate(verts_Q_TD):
            if j in inds:
                exige(val_ineq_faceta(nombre, v), f"vertice {j} no pertenece a faceta {nombre}")
            else:
                exige(not val_ineq_faceta(nombre, v), f"vertice {j} pertenece de sobra a faceta {nombre}")
    PUNTOS_BORDE = 30
    for nombre, inds in facetas:
        for _ in range(PUNTOS_BORDE):
            while True:
                coefs = composicion_aleatoria(rng, NN, len(inds))
                X = punto_combinacion(coefs, inds)
                if anadir_punto(X, "borde"):
                    break

    # 3) Puntos interiores hasta completar n_puntos
    while len(puntos) < n_puntos:
        coefs = composicion_aleatoria(rng, NN, 7)
        X = punto_combinacion(coefs, range(7))
        anadir_punto(X, "interior")

    # replicas de vertices sobre G (para baricentricas)
    def a_G(v):
        return (v[0] * NN, v[1] * NN, v[2] * NN)

    def preparar_G(nodo):
        nodo["vertsG"] = tuple(a_G(v) for v in nodo["verts"])
        if nodo["tipo"] == "S":
            preparar_G(nodo["izq"])
            preparar_G(nodo["der"])
    for arbol in d["arboles"]:
        preparar_G(arbol)
    raices_G = [tuple(a_G(v) for v in rv) for rv in raices_vert]

    def localizar_hoja(X):
        # buscar raiz que contiene X por baricentricas exactas
        raiz_sel = None
        for ri, rg in enumerate(raices_G):
            res = baricentricas(rg, X)
            if res is None:
                continue
            Delta, ns = res
            if all(n >= 0 for n in ns):
                raiz_sel = ri
                break
        if raiz_sel is None:
            return None
        nodo = d["arboles"][raiz_sel]
        # descenso por el arbol
        while nodo["tipo"] == "S":
            elegido = None
            for ch in (nodo["izq"], nodo["der"]):
                res = baricentricas(ch["vertsG"], X)
                if res is not None:
                    Delta, ns = res
                    if all(n >= 0 for n in ns):
                        elegido = ch
                        break
            if elegido is None:
                return None
            nodo = elegido
        res = baricentricas(nodo["vertsG"], X)
        if res is None:
            return None
        Delta, ns = res
        if not all(n >= 0 for n in ns):
            return None
        exige(sum(ns) == Delta, "error interno baricentricas")
        return nodo, Delta, ns

    puntos_probados = 0
    puntos_borde_probados = 0
    puntos_vertices_probados = 0
    puntos_interior_probados = 0
    for X, cat in puntos:
        loc = localizar_hoja(X)
        exige(loc is not None, f"(c) punto X (sobre {G})={X} no esta en ninguna hoja")
        nodo, Delta, ns = loc
        puntos_probados += 1
        if cat == "borde": puntos_borde_probados += 1
        elif cat == "vertices": puntos_vertices_probados += 1
        else: puntos_interior_probados += 1
        p_plan = nodo["p"]
        flat = plan_flat[p_plan]
        offs = plan_offsets[p_plan]
        npes = plan_total[p_plan]
        ws = nodo["ws"]
        # pesos interpolados: avg_num[j] / (D*Delta), avg_num[j]=sum_k n_k * num_{k,j}
        avg = [0] * npes
        for k in range(4):
            nk = ns[k]
            if nk == 0:
                continue
            base = k * npes
            for j in range(npes):
                avg[j] += nk * ws[base + j]
        exige(all(a >= 0 for a in avg), "peso interpolado negativo")
        g, a, b = X
        tamanos_X = [a, b, g, G - b - g, G - a - g, G - a - b]
        # celdas
        for ci in range(6):
            s_num = sum(avg[offs[ci]:offs[ci + 1]])
            # s_num / (D Delta) >= tamano_X / G
            exige(s_num * G >= D * Delta * tamanos_X[ci],
                  f"(c) punto X={X}: hoja {nodo['id']} plan {p_plan} celda {ci} no factible "
                  f"({s_num}*G < D*Delta*tamano)")
        # cargas
        for bit in range(m):
            maskbit = 1 << bit
            l_num = 0
            for j, (ci, mk) in enumerate(flat):
                if mk & maskbit:
                    l_num += avg[j]
            # l_num / (D Delta) <= p/q
            exige(l_num * cden <= p * D * Delta,
                  f"(c) punto X={X}: hoja {nodo['id']} plan {p_plan} elemento {bit+1} sobrecarga")

    # ---------- salida ----------
    print(f"fichero: {path}")
    print(f"r: {r} m: {m} c: {c.numerator}/{c.denominator} den: {D}")
    print(f"planes: {N} planes_usados: {len(planes_usados)} hojas: {len(hojas)} M: {d['M']}")
    print(f"hojas_por_raiz: {hojas_por_raiz}")
    print(f"max_recuento_plan_i: {max_count} min_recuento_plan_i: {min_count} K: {K}")
    print(f"vol_Qc: {vol_Qc.numerator}/{vol_Qc.denominator}")
    print(f"vol_hojas: {vol_hojas.numerator}/{vol_hojas.denominator}")
    for ri in range(4):
        print(f"vol_raiz_{ri}: {vol_raices[ri].numerator}/{vol_raices[ri].denominator} "
              f"vol_hojas_raiz_{ri}: {vol_hojas_por_raiz[ri].numerator}/{vol_hojas_por_raiz[ri].denominator}")
    print(f"puntos_probados: {puntos_probados} (vertices={puntos_vertices_probados}, "
          f"borde={puntos_borde_probados}, interior={puntos_interior_probados}) semilla={seed}")
    print("RESULTADO: CUMPLE")
    return 0


if __name__ == "__main__":
    try:
        rc = main()
        sys.exit(rc)
    except Rechazo as e:
        print(f"FALLO: {e}")
        print("RESULTADO: NO CUMPLE")
        sys.exit(1)
    except FileNotFoundError as e:
        print(f"FALLO: no se encuentra el fichero: {e}")
        print("RESULTADO: NO CUMPLE")
        sys.exit(1)
    except Exception as e:
        # Cualquier anomalia de formato no prevista tambien es rechazo.
        print(f"FALLO: excepcion no prevista: {type(e).__name__}: {e}")
        print("RESULTADO: NO CUMPLE")
        sys.exit(1)
