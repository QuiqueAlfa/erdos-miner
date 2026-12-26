# Erdős #589: Orden exacto sin factores logarítmicos para $\alpha([n]^3_p)$, nueva cota superior $g(N) = O(N^{5/6}(\log N)^{1/6})$ y eliminación de $N^{o(1)}$ en $f(N, s)$

- **Autor:** `QuiqueAlfa`

**Problema de Erdős #589.** Para enteros $N \ge 3$ y $s \ge 3$, sea $f(N, s)$ el máximo entero tal que todo conjunto de $N$ puntos en $\mathbb{R}^2$ con a lo sumo $s$ puntos colineales contiene un subconjunto de tamaño $f(N, s)$ en posición general (sin $3$ puntos colineales). En particular, $g(N) := f(N, 3)$ es la función de Erdős #589 (conjuntos planos sin $4$ puntos colineales).

Para un subconjunto finito $R \subseteq \mathbb{R}^d$, denotamos por $\alpha(R)$ el tamaño máximo de un subconjunto de $R$ sin $3$ puntos colineales, y por $t(R)$ (resp. $Q_k(R)$) el número de ternas colineales (resp. $k$-uplas colineales) no ordenadas en $R$. Para $n \in \mathbb{N}$ y $p \in [0, 1]$, denotamos por $[n]^3_p$ el subconjunto aleatorio de $[n]^3 := \{1, \dots, n\}^3$ en el que cada punto se incluye independientemente con probabilidad $p$.

---

## 1. Teoremas principales

**Teorema 1 (Orden exacto sin factores logarítmicos de $\alpha([n]^3_p)$).**
Existen constantes absolutas $0 < c_1 < c_2$ y $n_0 \in \mathbb{N}$ tales que para todo $n \ge n_0$ y todo $p = p(n) \in (0, 1]$ con $p n^3 \to \infty$, el subconjunto aleatorio $R_0 \sim [n]^3_p$ satisface con probabilidad $1 - o(1)$ (cuando $n \to \infty$):
$$c_1 \min\!\left(p n^3,\; p^{1/3} n^2\right) \le \alpha(R_0) \le c_2 \min\!\left(p n^3,\; p^{1/3} n^2\right).$$
Más precisamente, para $p \ge n^{-3/2}$ la cota superior $\alpha(R_0) \le c_2 p^{1/3} n^2$ se cumple con probabilidad $1 - \exp\!\left(-\Omega(p^{1/3} n^2)\right)$.

**Teorema 2 (Mejora asintótica estricta de la cota superior de Erdős #589).**
Existe una constante absoluta $C > 0$ tal que para todo entero $N \ge 2$,
$$g(N) = f(N, 3) \le C\, N^{5/6} (\log N)^{1/6}.$$
*(Esto mejora estrictamente el récord vigente $g(N) \le N^{5/6 + o(1)}$ de Balogh–Solymosi, Discrete Analysis 2018:16, eliminando todo el factor $N^{o(1)}$ y reduciendo el exceso logarítmico al exponente $1/6$.)*

**Teorema 3 (Eliminación completa de $N^{o(1)}$ y de factores logarítmicos para $s \ge 4$).**
Existe una constante absoluta $C' > 0$ tal que para todo entero $N \ge 4$ y todo entero $s$ con $4 \le s \le N^{1/3}$,
$$f(N, s) \le C'\, \frac{N^{5/6}}{\sqrt{s}}.$$
En particular, para conjuntos planos de $N$ puntos sin $5$ puntos colineales ($s = 4$),
$$f(N, 4) \le C'\, N^{5/6}.$$
*(Esto elimina el factor $N^{o(1)}$ de la cota $O(N^{5/6+o(1)}/\sqrt{s})$ de Balogh–Clemen–Dumitrescu–Liu, EJC 2026, para todo $4 \le s \le N^{1/3}$.)*

**Teorema 4 (Orden exacto de las construcciones aleatorias en $[n]^3$).**
Para $n \to \infty$:
1. *(Conjunto original de Balogh–Solymosi 2018)* Sea $R_{\mathrm{BS}}$ el conjunto plano sin $4$ puntos colineales obtenido muestreando $R_0 \sim [n]^3_p$ con $p = n^{-1} (\log n)^{-1/2}$, borrando un punto de cada cuádrupla colineal de $R_0$ y proyectando genéricamente a $\mathbb{R}^2$. Entonces con probabilidad $1 - o(1)$, $N := |R_{\mathrm{BS}}| = \Theta(n^2 (\log n)^{-1/2})$ y
   $$\alpha(R_{\mathrm{BS}}) = \Theta\!\left(N^{5/6} (\log N)^{1/4}\right).$$
2. *(Conjunto con el umbral $p \asymp n^{-1}(\log n)^{-1/3}$ del Teorema 2)* Sea $R_{\mathrm{umb}}$ obtenido análogamente con $p = \frac{1}{10} n^{-1} (\log n)^{-1/3}$. Entonces con probabilidad $1 - o(1)$, $N := |R_{\mathrm{umb}}| = \Theta(n^2 (\log n)^{-1/3})$ y
   $$\alpha(R_{\mathrm{umb}}) = \Theta\!\left(N^{5/6} (\log N)^{1/6}\right).$$
3. *(Conjuntos con a lo sumo $s$ colineales en $[n]^3$)* Para $4 \le s \le n / 20$ y $p = \frac{s}{20 n}$, si $R_s \subseteq R_0 \sim [n]^3_p$ es cualquier subconjunto de tamaño $N = |R_s| \ge \frac{1}{2} p n^3$ (en particular, el obtenido borrando un punto de cada $(s+1)$-upla colineal, lo cual ocurre con probabilidad $\ge \frac{1}{2} - o(1)$, y con probabilidad $1 - o(1)$ si $s \ge 10 \log n$), entonces con probabilidad $1 - o(1)$ sobre $R_0$,
   $$\alpha(R_s) = \Theta\!\left(\frac{N^{5/6}}{\sqrt{s}}\right).$$

*Observación.* La parte (1) del Teorema 4 resuelve con exactitud la cuestión planteada por Balogh y Solymosi (2018) sobre si $5/6$ es el exponente verdadero de su construcción en $[n]^3$: su conjunto aleatorio satisface $\alpha(R_{\mathrm{BS}}) = \Theta(N^{5/6}(\log N)^{1/4})$. Más generalmente, para cualquier $p \in [n^{-3/2}, 1]$ y cualquier subconjunto $R \subseteq R_0 \sim [n]^3_p$ sin $4$ puntos colineales que conserve $|R| \ge \frac{1}{2} p n^3$:
- como cada recta paralela a un eje contiene a lo sumo $3$ puntos de $R$, se tiene $\frac{1}{2} p n^3 \le |R| \le 3 n^2$, luego $p n \le 6$; combinando la Proposición 4.2(1) con $|R| \le |R_0| \le 2 p n^3$ (w.h.p. por Chernoff, pues $p n^3 \ge n^{3/2} \to \infty$), resulta w.h.p. $\alpha(R) = \Omega(p^{1/3} n^2) = \Omega\!\left((p n)^{-1/2} |R|^{5/6}\right) = \Omega(|R|^{5/6})$;
- además, en todo el régimen $n^{-3/2} \le p \le C n^{-1} (\log n)^{-1/3}$ donde la esperanza $\mathbb{E}[Q_4(R_0)]$ no domina a $\mathbb{E}[|R_0|]$, la misma cota da $\alpha(R) = \Omega\!\left(|R|^{5/6} (\log |R|)^{1/6}\right)$.
(Para $p \gg n^{-1}(\log n)^{-1/3}$ con un borrado que reduzca $|R|$ a $o(p n^3)$, la Proposición 4.2(1) no aplica.)

---

## 2. Supersaturación lineal casi-regular en $[n]^3$ sin factores logarítmicos

A diferencia de Balogh–Solymosi (2018) y Balogh–Clemen–Dumitrescu–Liu (2026), que restringen la primera coordenada del vector director a ser un número primo (perdiendo un factor $\log n$ por el teorema de los números primos), usamos directamente **vectores primitivos** en $\mathbb{Z}^3$.

### Lema 2.1 (Densidad de vectores primitivos en una caja)
Para todo entero $M \ge 30$, sea
$$B(M) := \{M, M+1, \dots, 2M\} \times \{-M, \dots, M\}^2, \qquad V(M) := \{v = (a, b, c) \in B(M) : \gcd(a, b, c) = 1\}.$$
Entonces:
1. $2 M^3 < |V(M)| < 5 M^3$.
2. Ningún par de vectores distintos en $V(M)$ es proporcional en $\mathbb{R}^3$.

*Demostración.*
La afirmación (2) es inmediata: si $v, v' \in V(M)$ cumplen $v' = \lambda v$ con $\lambda \in \mathbb{Q}$, al ser ambos primitivos en $\mathbb{Z}^3$ debe ser $\lambda = \pm 1$; como sus primeras coordenadas satisfacen $a, a' \ge M > 0$, necesariamente $\lambda = 1$ y $v' = v$.

Para (1), nótese que $|B(M)| = (M+1)(2M+1)^2 = 4 M^3 + 8 M^2 + 5 M + 1$. Para $M \ge 30$,
$$4 M^3 < |B(M)| \le 4 M^3 \cdot \frac{31}{30} \cdot \left(\frac{61}{60}\right)^2 < 4.3 M^3 < 5 M^3,$$
lo cual da $|V(M)| < 5 M^3$.

Para la cota inferior, todo $(a, b, c) \in B(M) \setminus V(M)$ tiene algún divisor primo común $r \ge 2$. Como $M \le a \le 2M$, necesariamente $2 \le r \le 2M$.
- Si $M < r \le 2M$, el único múltiplo de $r$ en $[-M, M]$ es $0$, por lo que $b = c = 0$. Hay exactamente $M + 1$ ternas en $B(M)$ con $b = c = 0$.
- Si $2 \le r \le M$, el número de múltiplos de $r$ en $\{M, \dots, 2M\}$ es a lo sumo $\frac{M}{r} + 1$, y el número de múltiplos de $r$ en $\{-M, \dots, M\}$ es $2\lfloor M/r \rfloor + 1 \le \frac{2M}{r} + 1$. Luego el número de elementos de $B(M)$ divisibles por $r$ es a lo sumo
  $$\left(\frac{M}{r} + 1\right)\left(\frac{2M}{r} + 1\right)^2 = \frac{4 M^3}{r^3} + \frac{8 M^2}{r^2} + \frac{5 M}{r} + 1.$$

Sumando sobre todos los enteros $r = 2, \dots, M$ y usando las cotas integrales elementales
$$\sum_{r=2}^{M} \frac{1}{r^3} < \frac{1}{8} + \frac{1}{27} + \int_3^\infty \frac{dx}{x^3} = \frac{1}{8} + \frac{1}{27} + \frac{1}{18} < 0.22,$$
$$\sum_{r=2}^{M} \frac{1}{r^2} < \frac{1}{4} + \frac{1}{9} + \int_3^\infty \frac{dx}{x^2} = \frac{1}{4} + \frac{1}{9} + \frac{1}{3} < 0.70,$$
$$\sum_{r=2}^{M} \frac{1}{r} \le \int_1^M \frac{dx}{x} = \log M,$$
obtenemos
$$|B(M) \setminus V(M)| \le 0.88 M^3 + 5.6 M^2 + 5 M \log M + (M - 1) + (M + 1) = 0.88 M^3 + 5.6 M^2 + 5 M \log M + 2 M.$$
Para $M \ge 30$, como $\frac{\log M}{M^2}$ es decreciente en $[2, \infty)$, se cumple
$$5.6 M^2 \le \frac{5.6}{30} M^3 < 0.19 M^3, \qquad 5 M \log M \le \frac{5 \log 30}{900} M^3 < 0.02 M^3, \qquad 2 M \le \frac{2}{900} M^3 < 0.01 M^3.$$
Por tanto $|B(M) \setminus V(M)| < 1.10 M^3 < 2 M^3$, y así $|V(M)| = |B(M)| - |B(M) \setminus V(M)| > 4 M^3 - 2 M^3 = 2 M^3$. $\square$

### Lema 2.2 (Supersaturación lineal casi-regular en $[n]^3$)
Sean $n \ge 600$ y $S \subseteq [n]^3$ con $|S| \ge 600 n^2$. Sea $M := \lfloor |S| / (20 n^2) \rfloor \ge 30$ y $D := |V(M)| \in (2 M^3, 5 M^3)$. Entonces existe un 3-grafo $\mathcal{H}' = (S, E')$ cuyas aristas son ternas colineales de $S$ tal que:
1. $\Delta_2(\mathcal{H}') \le 1$ (es decir, $\mathcal{H}'$ es lineal: cada par de vértices pertenece a a lo sumo una arista),
2. $\Delta_1(\mathcal{H}') \le D$,
3. $e(\mathcal{H}') \ge \frac{1}{5} D |S|$ (y por tanto el grado medio es $d(\mathcal{H}') \ge \frac{3}{5} D$).

*Demostración.*
Sea $\mathcal{L}(M)$ el conjunto de todas las rectas afines $\ell = x + \mathbb{R} v$ en $\mathbb{R}^3$ con dirección $v \in V(M)$ tales que $\ell \cap [n]^3 \neq \varnothing$. Por el Lema 2.1(2), cada recta $\ell \in \mathcal{L}(M)$ tiene una única dirección $v \in V(M)$, y cada punto $x \in [n]^3$ pertenece a exactamente $D = |V(M)|$ rectas de $\mathcal{L}(M)$ (una por cada $v \in V(M)$).

Acotemos $|\mathcal{L}(M)|$. Fijemos $v = (a, b, c) \in V(M)$. Si $\ell$ es una recta de dirección $v$ con $\ell \cap [n]^3 \neq \varnothing$, sea $x_0 \in \ell \cap [n]^3$ el único punto de $\ell \cap [n]^3$ con primera coordenada mínima (único porque $a > 0$). Si $y \in \ell \cap \mathbb{Z}^3$, entonces $y - x_0 = t v$ para algún $t \in \mathbb{Q}$; como $\gcd(a, b, c) = 1$ y $t v \in \mathbb{Z}^3$, necesariamente $t \in \mathbb{Z}$. En particular $x_0 - v \in \ell \cap \mathbb{Z}^3$, pero $x_0 - v \notin [n]^3$ por minimalidad de la primera coordenada de $x_0$. Así, la asignación $\ell \mapsto x_0$ es inyectiva en el conjunto $\{x \in [n]^3 : x - v \notin [n]^3\}$. Un punto $x = (x_1, x_2, x_3) \in [n]^3$ cumple $x - v \notin [n]^3$ solo si alguna coordenada sale de $[1, n]$:
- $x_1 - a < 1$: a lo sumo $a n^2 \le 2 M n^2$ puntos;
- $x_2 - b \notin [1, n]$: a lo sumo $|b| n^2 \le M n^2$ puntos;
- $x_3 - c \notin [1, n]$: a lo sumo $|c| n^2 \le M n^2$ puntos.

Sumando, cada $v \in V(M)$ determina a lo sumo $4 M n^2$ rectas en $\mathcal{L}(M)$, por lo que
$$|\mathcal{L}(M)| \le 4 M n^2 D.$$

Para construir $\mathcal{H}' = (S, E')$, en cada recta $\ell \in \mathcal{L}(M)$ elegimos arbitrariamente $\lfloor |S \cap \ell| / 3 \rfloor$ ternas dos a dos disjuntas dentro de $S \cap \ell$, y definimos $E'$ como la unión de estas ternas sobre todas las $\ell \in \mathcal{L}(M)$.
- **Linealidad:** dos puntos distintos $u, w \in S$ determinan una única recta $\overline{uw}$ en $\mathbb{R}^3$. Por tanto, $\{u, w\}$ solo puede aparecer en aristas procedentes de $\ell = \overline{uw}$ (si $\overline{uw} \in \mathcal{L}(M)$), y al ser las ternas dentro de $\ell$ dos a dos disjuntas por vértices, $\{u, w\}$ está contenido en a lo sumo una arista de $E'$. Así $\Delta_2(\mathcal{H}') \le 1$.
- **Grado máximo:** cada $x \in S$ pertenece exactamente a $D$ rectas de $\mathcal{L}(M)$ y a lo sumo a una arista de $E'$ en cada recta, luego $\Delta_1(\mathcal{H}') \le D$.
- **Número de aristas:** usando $\lfloor r / 3 \rfloor \ge (r - 2)/3$ para todo $r \ge 0$, la identidad exacta $\sum_{\ell \in \mathcal{L}(M)} |S \cap \ell| = |S| D$ y $M \le |S| / (20 n^2)$,
  $$e(\mathcal{H}') = \sum_{\ell \in \mathcal{L}(M)} \left\lfloor \frac{|S \cap \ell|}{3} \right\rfloor \ge \frac{1}{3}\left(|S| D - 2 |\mathcal{L}(M)|\right) \ge \frac{1}{3}\left(|S| D - 8 M n^2 D\right) \ge \frac{1}{3}\left(1 - \frac{8}{20}\right) |S| D = \frac{1}{5} D |S|.$$
$\square$

---

## 3. Lema de contenedores autocontenido de un paso y cota superior sin logaritmos

En lugar de invocar teoremas iterados de contenedores como caja negra (que suelen introducir factores $\log(1/\tau)$ acumulados), probamos directamente un lema de contenedores de un paso (en la línea del algoritmo *scythe* de Balogh–Morris–Samotij 2015) específico para 3-grafos lineales casi-regulares, y luego acotamos la probabilidad por inducción hacia arriba sobre el árbol de huellas disjuntas.

### Lema 3.1 (Contenedor de un paso con huella $(T_1, T_2)$)
Sea $\mathcal{H} = (S, E)$ un 3-grafo con $|S| = s \ge 1$, $\Delta_2(\mathcal{H}) \le 1$, $\Delta_1(\mathcal{H}) \le D$ y $e(\mathcal{H}) \ge \frac{1}{5} D s$, donde $D \ge 40000$. Entonces existe una asignación que a cada conjunto independiente $I \subseteq S$ en $\mathcal{H}$ le asocia dos subconjuntos disjuntos $T_1, T_2 \subseteq I$ y un conjunto $C(T_1, T_2) \subseteq S \setminus (T_1 \cup T_2)$ (que depende **exclusivamente** de $\mathcal{H}$ y del par ordenado $(T_1, T_2)$, no de $I$) tales que:
1. $I \setminus (T_1 \cup T_2) \subseteq C(T_1, T_2)$,
2. $|T_1| + |T_2| \le \frac{52}{\sqrt{D}}\, s$,
3. $|C(T_1, T_2)| \le \frac{99}{100}\, s$.

*Demostración.*
Fijemos un orden total en $S$ para desempatar determinísticamente cualquier selección de vértice de grado máximo. Sea $r := \lceil \sqrt{D} \rceil$. Como $D \ge 40000$, se tiene $200 \le \sqrt{D} \le r \le 1.005 \sqrt{D}$.

**Fase 1 (reducción a un grafo auxiliar $G$).** Inicializamos $A \leftarrow S$, $\mathcal{H}_A \leftarrow \mathcal{H}$, $G \leftarrow (S, \varnothing)$, $T_1 \leftarrow \varnothing$, $S_{\mathrm{out}} \leftarrow \varnothing$ y $S_{\mathrm{sat}} \leftarrow \varnothing$. Mientras $e(\mathcal{H}_A) > \frac{1}{2} e(\mathcal{H})$, repetimos:
1. Elegimos $v \in A$ de grado máximo en $\mathcal{H}_A$ (desempatando según el orden de $S$). Como $|A| \le s$,
   $$d_{\mathcal{H}_A}(v) \ge \frac{3 e(\mathcal{H}_A)}{|A|} > \frac{3}{2 s} e(\mathcal{H}) \ge \frac{3}{10} D.$$
2. Si $v \notin I$: añadimos $v$ a $S_{\mathrm{out}}$, eliminamos $v$ de $A$ y actualizamos $\mathcal{H}_A \leftarrow \mathcal{H}[A]$.
3. Si $v \in I$: añadimos $v$ a $T_1$ y consideramos su grafo de vecindario en $\mathcal{H}_A$,
   $$L_v := \{\{u, w\} \subseteq A \setminus \{v\} : \{v, u, w\} \in E(\mathcal{H}_A)\}.$$
   Observamos tres propiedades inmediatas de $\Delta_2(\mathcal{H}) \le 1$:
   - Ninguna arista de $L_v$ pertenecía previamente a $G$ (pues una arista previa provendría de un $v' \in T_1 \setminus \{v\}$ con $\{v', u, w\} \in E(\mathcal{H})$, violando $\Delta_2(\mathcal{H}) \le 1$). Luego $E(G)$ aumenta en exactamente $|L_v| = d_{\mathcal{H}_A}(v) > \frac{3}{10} D$ aristas nuevas.
   - $L_v$ es un emparejamiento (*matching*) sobre $A \setminus \{v\}$ (si $\{u, w_1\}, \{u, w_2\} \in L_v$ con $w_1 \neq w_2$, el par $\{v, u\}$ estaría en dos aristas de $\mathcal{H}$). Por tanto, al añadir $L_v$ a $E(G)$, el grado en $G$ de cada $u \in A \setminus \{v\}$ crece en a lo sumo $1$, mientras que el grado de los vértices fuera de $A$ no cambia.
   - Como todo vértice que alcanza grado $r$ en $G$ es eliminado inmediatamente de $A$, la invariante $\Delta(G) \le r$ se preserva durante toda la Fase 1. Además, puesto que $v \in I$ e $I$ es independiente en $\mathcal{H}$, ninguna arista de $L_v$ está contenida en $I$; así $I$ es independiente en $G$.

   Añadimos $L_v$ a $E(G)$, eliminamos $v$ de $A$, definimos $W := \{u \in A : d_G(u) = r\}$, añadimos $W$ a $S_{\mathrm{sat}}$, eliminamos $W$ de $A$ y actualizamos $\mathcal{H}_A \leftarrow \mathcal{H}[A]$.

Cuando termina el bucle de la Fase 1 ($e(\mathcal{H}_A) \le \frac{1}{2} e(\mathcal{H})$):
- Como $e(G) \le \frac{1}{2} s r$ y cada $v \in T_1$ aportó más de $\frac{3}{10} D$ aristas nuevas a $G$,
  $$|T_1| < \frac{\frac{1}{2} s r}{\frac{3}{10} D} = \frac{5 r}{3 D} s \le \frac{5 \cdot 1.005}{3 \sqrt{D}} s < \frac{2}{\sqrt{D}} s \le \frac{1}{100} s.$$
- Se eliminaron al menos $\frac{1}{2} e(\mathcal{H}) \ge \frac{1}{10} D s$ aristas de $\mathcal{H}$. Como toda arista eliminada incide en algún vértice de $S_{\mathrm{out}} \cup T_1 \cup S_{\mathrm{sat}}$ y $\Delta_1(\mathcal{H}) \le D$,
  $$|S_{\mathrm{out}}| + |T_1| + |S_{\mathrm{sat}}| \ge \frac{1}{10} s.$$

Distinguimos dos casos:
- **Caso 1A ($|S_{\mathrm{out}}| \ge \frac{1}{100} s$).** Ponemos $T_2 := \varnothing$ y $C := S \setminus (S_{\mathrm{out}} \cup T_1)$. Entonces $I \setminus T_1 \subseteq C \subseteq S \setminus T_1$ (pues $S_{\mathrm{out}} \cap I = \varnothing$), $|T_1| + |T_2| < \frac{2}{\sqrt{D}} s$ y $|C| \le \frac{99}{100} s$.
- **Caso 1B ($|S_{\mathrm{out}}| < \frac{1}{100} s$).** Entonces $|S_{\mathrm{sat}}| \ge (\frac{1}{10} - \frac{1}{100} - \frac{1}{100}) s = \frac{8}{100} s$. Como todo vértice de $S_{\mathrm{sat}}$ tiene grado $r$ en $G$, resulta $e(G) \ge \frac{1}{2} |S_{\mathrm{sat}}| r \ge \frac{4}{100} s r$. Definimos $U := S \setminus (S_{\mathrm{out}} \cup T_1)$ y $G' := G[U]$. Al ser $\Delta(G) \le r$, eliminar $S_{\mathrm{out}} \cup T_1$ suprime a lo sumo $(|S_{\mathrm{out}}| + |T_1|) r < \frac{2}{100} s r$ aristas de $G$, luego
  $$e(G') \ge \frac{1}{50} s r, \qquad \Delta(G') \le r,$$
  y $I' := I \setminus T_1 \subseteq U$ es independiente en $G'$.

**Fase 2 (solo en el Caso 1B; reducción codiciosa de $G'$).** Inicializamos $B \leftarrow U$ y $T_2 \leftarrow \varnothing$. Mientras $e(G'[B]) > \frac{1}{2} e(G')$, repetimos:
1. Elegimos $u \in B$ de grado máximo en $G'[B]$ (desempatando por el orden de $S$). Se cumple $d_{G'[B]}(u) \ge \frac{2 e(G'[B])}{|B|} > \frac{e(G')}{s} \ge \frac{1}{50} r$.
2. Si $u \notin I'$: eliminamos $u$ de $B$.
3. Si $u \in I'$: añadimos $u$ a $T_2$ y eliminamos de $B$ tanto a $u$ como a todos sus vecinos en $G'[B]$. (Como $I'$ es independiente en $G'$, ningún vecino de $u$ pertenece a $I'$, preservando $I' \setminus T_2 \subseteq B$.)

Al terminar la Fase 2 ($e(G'[B]) \le \frac{1}{2} e(G')$):
- Cada inserción en $T_2$ elimina más de $\frac{1}{50} r$ vértices de $B$, luego $|T_2| < \frac{50 s}{r} \le \frac{50}{\sqrt{D}} s$, y por tanto $|T_1| + |T_2| \le \frac{52}{\sqrt{D}} s$.
- Se han eliminado al menos $\frac{1}{2} e(G') \ge \frac{1}{100} s r$ aristas de $G'$; como $\Delta(G') \le r$, se eliminaron al menos $\frac{1}{100} s$ vértices de $U$, luego $C := B$ satisface $|C| \le |U| - \frac{1}{100} s \le \frac{99}{100} s$.
- Claramente $T_1 \cap T_2 = \varnothing$ (pues $T_2 \subseteq U \subseteq S \setminus T_1$) e $I \setminus (T_1 \cup T_2) \subseteq C \subseteq S \setminus (T_1 \cup T_2)$.

**Determinismo respecto a $(T_1, T_2)$.** En la Fase 1, cada vértice $v \in A$ elegido se inspecciona una sola vez: si $v \in I$, pasa a $T_1$; si $v \notin I$, se descarta para siempre y no entra en $T_1$. Por tanto, durante toda la Fase 1 la condición «$v \in I$» es idéntica a «$v \in T_1$». Así, dado $T_1$, la ejecución completa de la Fase 1 —y con ella $S_{\mathrm{out}}$, $S_{\mathrm{sat}}$, $U$ y $G'$— queda determinada únicamente por $\mathcal{H}$ y $T_1$. Análogamente, en la Fase 2 la condición «$u \in I'$» es idéntica a «$u \in T_2$», luego $C = B$ queda determinado únicamente por $\mathcal{H}$ y $(T_1, T_2)$. $\square$

### Proposición 3.2 (Cota superior del Teorema 1 sin factores logarítmicos)
Sea $c_2 := 2 \cdot 10^9$. Para todo $n \ge 1000$ y todo $p \in [n^{-3/2}, 1]$,
$$\Pr\!\left[\alpha([n]^3_p) \ge c_2\, p^{1/3} n^2\right] \le \exp\!\left(- \frac{1}{10} p^{1/3} n^2\right).$$
Además, si $0 < p \le n^{-3/2}$, entonces $\Pr\!\left[\alpha([n]^3_p) \ge 2 p n^3\right] \le \exp\!\left(- \frac{1}{3} p n^3\right)$.

*Demostración.*
Fijemos $B := 10^6$ y $A := 10^7$, y definamos $s_* := B p^{-2/3} n^2$.
- **Caso $0 < p \le B^{3/2} n^{-3/2}$:** Si $p \le n^{-3/2}$, por Chernoff estándar sobre $|R_0| \sim \operatorname{Bin}(n^3, p)$,
  $$\Pr[\alpha(R_0) \ge 2 p n^3] \le \Pr[|R_0| \ge 2 p n^3] \le \exp\!\left(- \frac{1}{3} p n^3\right).$$
  Si $n^{-3/2} \le p \le B^{3/2} n^{-3/2}$, entonces $2 p n^3 \le 2 B^{3/2} p^{1/3} n^2 = c_2 p^{1/3} n^2$ y $p n^3 \ge p^{1/3} n^2$, por lo que la misma cota de Chernoff da $\Pr[\alpha(R_0) \ge c_2 p^{1/3} n^2] \le \exp(-\frac{1}{3} p n^3) \le \exp(-\frac{1}{10} p^{1/3} n^2)$.

- **Caso $B^{3/2} n^{-3/2} < p \le 1$:** Ahora $600 n^2 < B n^2 \le s_* < n^3$. Acotaremos $\Pr[\alpha(R_0) \ge m]$ con $m := \lceil A p^{1/3} n^2 \rceil \le c_2 p^{1/3} n^2$.

Construimos un árbol enraizado finito $\mathcal{T}$ que codifica la iteración del Lema 3.1. A cada nodo $u$ del árbol asociamos un conjunto candidato $C_u \subseteq [n]^3$ y una huella acumulada $T(u) \subseteq [n]^3 \setminus C_u$:
- En la raíz $\varnothing$: $C_\varnothing := [n]^3$ y $T(\varnothing) := \varnothing$.
- Un nodo $u$ es una **hoja** de $\mathcal{T}$ si $|C_u| \le s_*$.
- Si $u$ es un **nodo interno** ($s := |C_u| > s_* > 600 n^2$), aplicamos el Lema 2.2 a $C_u$ con $M = \lfloor s / (20 n^2) \rfloor \ge 30$ y $D = |V(M)| > 2 M^3 \ge 54000 > 40000$, obteniendo el 3-grafo $\mathcal{H}'(C_u)$ que satisface todas las hipótesis del Lema 3.1. Como $\frac{s}{20 n^2} \ge 30$, se cumple $M > \frac{s}{20 n^2} - 1 \ge \frac{29}{30}\frac{s}{20 n^2} > \frac{s}{21 n^2}$, luego
  $$\frac{52}{\sqrt{D}} < \frac{52}{\sqrt{2}\, M^{3/2}} < \frac{52 \cdot 21^{3/2}}{\sqrt{2}} \left(\frac{n^2}{s}\right)^{3/2} < 3600 \left(\frac{n^2}{s}\right)^{3/2} =: \tau(s).$$
  Los hijos de $u$ en $\mathcal{T}$ corresponden a todos los pares $(T_1, T_2)$ de subconjuntos disjuntos de $C_u$ con $|T_1| + |T_2| \le \lfloor \tau(s) s \rfloor$ que aparecen como salida del Lema 3.1 para algún conjunto independiente en $\mathcal{H}'(C_u)$; para cada hijo $u' = (u, T_1, T_2)$ fijamos $C_{u'} := C(T_1, T_2) \subseteq C_u \setminus (T_1 \cup T_2)$ (de tamaño $|C_{u'}| \le 0.99 |C_u|$) y $T(u') := T(u) \cup T_1 \cup T_2$.

Por construcción, si $I \subseteq R_0$ es cualquier conjunto independiente en $[n]^3$ de tamaño $|I| = m$, iterando el Lema 3.1 a lo largo de $\mathcal{T}$ se llega a una hoja $v \in \mathcal{L}(\mathcal{T})$ tal que
$$T(v) \subseteq I \subseteq R_0 \qquad \text{y} \qquad I \setminus T(v) \subseteq C_v \cap R_0,$$
con $T(v) \cap C_v = \varnothing$ (pues en cada paso $C_{u'} \subseteq C_u \setminus (T_1 \cup T_2)$). En particular, los eventos $\{T(v) \subseteq R_0\}$ y $\{|C_v \cap R_0| \ge m - |T(v)|\}$ son independientes, luego
$$\Pr[\alpha(R_0) \ge m] \le \sum_{v \in \mathcal{L}(\mathcal{T})} p^{|T(v)|} \Pr\!\left[|C_v \cap R_0| \ge m - |T(v)|\right].$$

**Estimación a lo largo de cualquier rama de $\mathcal{T}$.** Sea $v$ una hoja a profundidad $L$ con antecesores $u_0 = \varnothing, u_1, \dots, u_{L-1}, u_L = v$, y sean $s_i := |C_{u_i}|$ y $\lambda_i := s_i / s_*$. Para $0 \le i \le L - 1$, $u_i$ es interno, luego $s_{L-1} > s_*$ y $s_{i+1} \le 0.99 s_i$ para todo $i < L - 1$. Por inducción hacia atrás, para $j = 0, 1, \dots, L - 1$:
$$\lambda_{L - 1 - j} > (100/99)^j.$$
Además $0.99^{L-1} n^3 \ge s_{L-1} > s_* \ge B n^2$, de donde $L \le 1 + \frac{\log n}{\log(100/99)} < 101 \log n$.

Para cualquier $s > s_*$ con $\lambda = s / s_* > 1$, tenemos:
$$\tau(s) = 3600 \left(\frac{n^2}{B \lambda p^{-2/3} n^2}\right)^{3/2} = \frac{3600}{B^{3/2} \lambda^{3/2}} p = 3.6 \cdot 10^{-6} \lambda^{-3/2} p,$$
$$\tau(s) s = 3.6 \lambda^{-1/2} p^{1/3} n^2.$$
Con $\rho := \sqrt{99/100} < 0.995$, el tamaño total de la huella en cualquier hoja $v$ satisface
$$|T(v)| \le \sum_{i=0}^{L-1} \tau(s_i) s_i \le 3.6 p^{1/3} n^2 \sum_{j=0}^{\infty} \rho^j < 3.6 \cdot 200\, p^{1/3} n^2 = 720\, p^{1/3} n^2.$$
Por tanto, $m' := m - |T(v)| \ge (10^7 - 720) p^{1/3} n^2 > 9.99 \cdot 10^6 p^{1/3} n^2$. Como $|C_v| \le s_* = 10^6 p^{-2/3} n^2$, tenemos $e p |C_v| \le 2.72 \cdot 10^6 p^{1/3} n^2$, y la cota de la unión sobre subconjuntos de $C_v$ de tamaño $m'$ da
$$\Pr\!\left[|C_v \cap R_0| \ge m'\right] \le \binom{|C_v|}{m'} p^{m'} \le \left(\frac{e p |C_v|}{m'}\right)^{m'} < \left(\frac{2.72}{9.99}\right)^{9.99 \cdot 10^6 p^{1/3} n^2} < \exp\!\left(-1.2 \cdot 10^7 p^{1/3} n^2\right).$$

**Inducción hacia arriba en $\mathcal{T}$.** Para cada nodo $u \in \mathcal{T}$, definamos
$$W(u) := \sum_{\substack{v \in \mathcal{L}(\mathcal{T}) \\ v \succeq u}} p^{|T(v) \setminus T(u)|} \Pr\!\left[|C_v \cap R_0| \ge m - |T(v)|\right],$$
de modo que $\Pr[\alpha(R_0) \ge m] \le W(\varnothing)$. En un nodo interno $u$ con $s = |C_u| > s_*$ y $t_{\max} := \lfloor \tau(s) s \rfloor$, los hijos $(T_1, T_2)$ de $u$ son pares de subconjuntos disjuntos de $C_u$ de tamaño total $t = |T_1| + |T_2| \le t_{\max}$; el número de tales pares con tamaño total $t$ es $\binom{s}{t} 2^t$. Por tanto,
$$W(u) \le \left(\sum_{t=0}^{t_{\max}} \binom{s}{t} (2 p)^t\right) \max_{u' \text{ hijo de } u} W(u').$$
Evaluemos el factor $\Phi(s) := \sum_{t=0}^{t_{\max}} \binom{s}{t} (2 p)^t$. Si $t_{\max} = 0$, $\Phi(s) = 1$. Si $t_{\max} \ge 1$, para $1 \le t \le t_{\max}$ la razón de términos consecutivos es
$$\frac{\binom{s}{t}(2p)^t}{\binom{s}{t-1}(2p)^{t-1}} = \frac{s - t + 1}{t} 2p \ge \frac{1 - \tau(s)}{\tau(s)} 2p > 10^5 > 2,$$
así que la suma está acotada por el doble de su último término. Como $x \mapsto (2 e s p / x)^x$ es creciente en $(0, 2 s p]$ y $t_{\max} \le \tau(s) s < 2 s p$, vale en todos los casos ($t_{\max} = 0$ incluido):
$$\Phi(s) \le 2 \left(\frac{2 e p}{\tau(s)}\right)^{\tau(s) s} = 2 \exp\!\left(3.6 p^{1/3} n^2 \cdot \frac{\log\!\left(\frac{2 e \cdot 10^9}{3600}\right) + \frac{3}{2} \log \lambda}{\sqrt{\lambda}}\right).$$
Como $a := \log\!\left(\frac{2 e \cdot 10^9}{3600}\right) < 14.3$ satisface $a > 2 \cdot \frac{3}{2}$, la función $g(\lambda) := \frac{a + \frac{3}{2}\log \lambda}{\sqrt{\lambda}}$ es estrictamente decreciente en $[1, \infty)$.

Aplicando la desigualdad recursiva desde la raíz hasta una hoja que maximiza el producto a lo largo de su rama $u_0, \dots, u_L = v$, obtenemos:
$$W(\varnothing) \le \left(\prod_{i=0}^{L-1} \Phi(s_i)\right) \Pr\!\left[|C_v \cap R_0| \ge m - |T(v)|\right].$$
Usando $\lambda_{L-1-j} > (100/99)^j$ y la decrecencia de $g$:
$$\sum_{i=0}^{L-1} \log \Phi(s_i) \le L \log 2 + 3.6 p^{1/3} n^2 \sum_{j=0}^{\infty} \left(14.3\, \rho^j + \frac{3}{2} \log\!\left(\frac{100}{99}\right) j \rho^j\right).$$
Con $\rho < 0.995$, $\sum_{j \ge 0} \rho^j < 200$, $\sum_{j \ge 0} j \rho^j < 40000$ y $\log(100/99) < 0.0101$, el coeficiente de $p^{1/3} n^2$ es menor que $3.6(2860 + 610) = 12492 < 12500$. Además, para $n \ge 1000$ y $p \ge n^{-3/2}$, $L \log 2 < 71 \log n < p^{1/3} n^2$. Combinando con la cota sobre $\Pr[|C_v \cap R_0| \ge m']$,
$$\Pr[\alpha(R_0) \ge m] \le \exp\!\left((12501 - 1.2 \cdot 10^7) p^{1/3} n^2\right) < \exp\!\left(- p^{1/3} n^2\right).$$
$\square$

---

## 4. Cota inferior exacta vía paraboloides módulo $q \equiv 3 \pmod 4$

### Lema 4.1 (Conteo de ternas y grados en paraboloides levantados)
Sea $q \equiv 3 \pmod 4$ un número primo, sea $A := \{(x, y, x^2 + y^2) : x, y \in \mathbb{F}_q\} \subset \mathbb{F}_q^3$, y para cada $v \in \mathbb{F}_q^3$ defínase
$$S_v := \{x \in [n]^3 : (x - v) \bmod q \in A\}.$$
1. Para todo subconjunto $R \subseteq [n]^3$, $\frac{1}{q^3} \sum_{v \in \mathbb{F}_q^3} |S_v \cap R| = \frac{|R|}{q}$.
2. Si $q \ge n$, entonces $t(S_v) = 0$ para todo $v \in \mathbb{F}_q^3$.
3. Si $q < n$ y $r := \lceil n / q \rceil \ge 2$, entonces para todo $v \in \mathbb{F}_q^3$:
   - cada vértice de $S_v$ pertenece a menos de $104 r^3$ ternas colineales de $S_v$;
   - $t(S_v) \le 35 q^2 r^6$;
   - el número de pares ordenados de ternas colineales $(T_1, T_2)$ en $S_v$ con $|T_1 \cap T_2| = 2$ es a lo sumo $832 q^2 r^6 (\log r + 1)$, y con $|T_1 \cap T_2| = 1$ es a lo sumo $11000 q^2 r^9$.

*Demostración.*
**(1)** Para cada $x \in R$, existen exactamente $|A| = q^2$ vectores $v \in \mathbb{F}_q^3$ tales que $x - v \equiv a \pmod q$ para algún $a \in A$. Sumando sobre $x \in R$ y dividiendo por $q^3$ se obtiene la identidad exacta.

**Propiedad fundamental de $A + v$ en $\mathbb{F}_q^3$.** Toda recta afín $\ell_0 = \{p_0 + t u : t \in \mathbb{F}_q\}$ ($u = (u_1, u_2, u_3) \in \mathbb{F}_q^3 \setminus \{0\}$) interseca a $A + v$ en a lo sumo $2$ puntos. En efecto, trasladando por $-v$, la condición $(x_0 + t u_1, y_0 + t u_2, z_0 + t u_3) \in A$ es la ecuación
$$(u_1^2 + u_2^2) t^2 + (2 x_0 u_1 + 2 y_0 u_2 - u_3) t + (x_0^2 + y_0^2 - z_0) = 0 \quad \text{en } \mathbb{F}_q.$$
Si $u_1^2 + u_2^2 \neq 0$, tiene a lo sumo $2$ raíces en $\mathbb{F}_q$. Si $u_1^2 + u_2^2 = 0$, como $q \equiv 3 \pmod 4$ implica que $-1$ no es cuadrado en $\mathbb{F}_q$, se deduce $u_1 = u_2 = 0$; al ser $u \neq 0$ debe ser $u_3 \neq 0$, y la ecuación lineal $-u_3 t + (x_0^2 + y_0^2 - z_0) = 0$ tiene a lo sumo $1$ raíz en $\mathbb{F}_q$.

**(2) y (3): Intersección de una recta entera con $\widetilde{S}_v$.** Sea $\widetilde{S}_v := \{x \in \{1, \dots, q r\}^3 : (x - v) \bmod q \in A\}$ (con $r = 1$ si $q \ge n$, y $r = \lceil n / q \rceil$ si $q < n$). Claramente $S_v \subseteq \widetilde{S}_v$ y $|\widetilde{S}_v| = q^2 r^3$.
Sea $\ell$ una recta en $\mathbb{R}^3$ que pasa por algún $x \in \widetilde{S}_v$ con vector director primitivo $u \in \mathbb{Z}^3 \setminus \{0\}$ y $\|u\|_\infty = k \ge 1$. Como $u$ es primitivo, $u \not\equiv 0 \pmod q$ y los puntos de $\ell \cap \mathbb{Z}^3$ son $x + t u$ ($t \in \mathbb{Z}$). El número de enteros $t$ tales que $x + t u \in \{1, \dots, q r\}^3$ es a lo sumo $\lfloor \frac{q r - 1}{k} \rfloor + 1$:
- Si $k \ge r$ (lo que incluye el caso $r = 1$ cuando $q \ge n$, para todo $k \ge 1$): $\lfloor \frac{q r - 1}{k} \rfloor + 1 \le \lfloor \frac{q r - 1}{r} \rfloor + 1 = q$. Estos a lo sumo $q$ valores consecutivos de $t$ tienen residuos distintos módulo $q$. Por la propiedad de $A + v$, a lo sumo $2$ de ellos satisfacen $(x + t u - v) \bmod q \in A$. Luego $|\ell \cap \widetilde{S}_v| \le 2$. En particular, si $q \ge n$ entonces $r = 1$ y ninguna recta contiene $3$ puntos de $\widetilde{S}_v$, probando (2).
- Si $1 \le k \le r - 1$: $\lfloor \frac{q r - 1}{k} \rfloor + 1 \le q \lceil r / k \rceil$. Particionando estos valores consecutivos de $t$ en $\lceil r / k \rceil$ bloques de longitud $q$, cada bloque aporta a lo sumo $2$ puntos de $\widetilde{S}_v$, luego
  $$|\ell \cap \widetilde{S}_v| \le 2 \left\lceil \frac{r}{k} \right\rceil \le \frac{4 r}{k}.$$

Ahora fijemos $x \in \widetilde{S}_v$. Toda terna colineal $\{x, y, z\} \subseteq \widetilde{S}_v$ yace en una recta $\ell = x + \mathbb{R} u$ con vector primitivo $u$ (único salvo signo) de norma $k = \|u\|_\infty \le r - 1$. El número de vectores enteros en $[-k, k]^3$ con norma $\infty$ igual a $k$, salvo signo, es $\frac{1}{2}((2k+1)^3 - (2k-1)^3) = 12 k^2 + 1 \le 13 k^2$. En cada tal recta hay a lo sumo $\binom{\lfloor 4r/k \rfloor}{2} \le \frac{8 r^2}{k^2}$ pares $\{y, z\} \subseteq (\ell \cap \widetilde{S}_v) \setminus \{x\}$. Por tanto, el grado de $x$ en el 3-grafo de ternas colineales de $\widetilde{S}_v$ cumple
$$d(x) \le \sum_{k=1}^{r-1} 13 k^2 \cdot \frac{8 r^2}{k^2} = 104 r^2 (r - 1) < 104 r^3.$$
Sumando sobre los $|\widetilde{S}_v| = q^2 r^3$ vértices y dividiendo por $3$,
$$t(S_v) \le t(\widetilde{S}_v) = \frac{1}{3} \sum_{x \in \widetilde{S}_v} d(x) < \frac{104}{3} q^2 r^6 < 35 q^2 r^6.$$
Para pares ordenados $(T_1, T_2)$ en $\widetilde{S}_v$ con $|T_1 \cap T_2| = 1$, sumando $d(x)^2$ sobre $x \in \widetilde{S}_v$ resulta a lo sumo $q^2 r^3 (104 r^3)^2 = 10816 q^2 r^9 < 11000 q^2 r^9$. Para $|T_1 \cap T_2| = 2$, fijando $x \in T_1 \cap T_2$ y la dirección primitiva $u$ de la recta común $\ell$ ($1 \le k \le r - 1$), hay a lo sumo $(4 r / k)^3$ elecciones ordenadas de $(y, z_1, z_2)$ en $\ell \cap \widetilde{S}_v$ con $T_1 = \{x, y, z_1\}$ y $T_2 = \{x, y, z_2\}$; sumando sobre $x$ y $u$:
$$\#\{(T_1, T_2) : |T_1 \cap T_2| = 2\} \le |\widetilde{S}_v| \sum_{k=1}^{r-1} 13 k^2 \left(\frac{4 r}{k}\right)^3 = 832 q^2 r^6 \sum_{k=1}^{r-1} \frac{1}{k} \le 832 q^2 r^6 (\log r + 1).$$
Como $S_v \subseteq \widetilde{S}_v$, todas las cotas se heredan para $S_v$. $\square$

### Proposición 4.2 (Cota inferior del Teorema 1 y persistencia bajo subconjuntos densos)
Existe una constante absoluta $c_1 > 0$ tal que para $n \to \infty$ y $p = p(n) \in (0, 1]$ con $p n^3 \to \infty$:
1. Si $p \ge n^{-3/2}$, existe un evento $\mathcal{E}(n, p)$ sobre $R_0 \sim [n]^3_p$ de probabilidad $1 - o(1)$ tal que **todo** subconjunto $R \subseteq R_0$ de tamaño $|R| \ge \frac{1}{2} p n^3$ satisface $\alpha(R) \ge c_1 p^{1/3} n^2$.
2. Si $p \le n^{-3/2}$ con $p n^3 \to \infty$, entonces $\alpha(R_0) \ge c_1 p n^3$ con probabilidad $1 - o(1)$.

*Demostración.*
Por el teorema de los números primos en progresiones aritméticas, existe una constante absoluta $Q_0 \ge 100$ tal que para todo real $X \ge Q_0$ existe al menos un primo $q \equiv 3 \pmod 4$ en $[X, 2X]$.

**Región 1 ($p \ge (60)^{-3/2}$, es decir $15 p^{2/3} n \ge n / 4$).** Para $n \ge Q_0$, elegimos un primo $q \equiv 3 \pmod 4$ en $[n, 2n]$. Por el Lema 4.1(1)–(2), para **todo** $R \subseteq [n]^3$ de tamaño $|R| \ge \frac{1}{2} p n^3$, existe $v \in \mathbb{F}_q^3$ tal que $S_v \cap R$ no tiene ternas colineales y
$$|S_v \cap R| \ge \frac{|R|}{q} \ge \frac{p n^3}{4 n} = \frac{1}{4} p n^2 \ge \frac{1}{4} 60^{-1} p^{1/3} n^2 = \frac{1}{240} p^{1/3} n^2.$$
Aquí el evento $\mathcal{E}(n, p)$ es el espacio muestral completo (probabilidad $1$).

**Región 2 ($Q_0 / 15 < p^{2/3} n < n / 60$, es decir $Q_0 < 15 p^{2/3} n < n / 4$).** Elegimos un primo $q \equiv 3 \pmod 4$ en $[15 p^{2/3} n, 30 p^{2/3} n]$; entonces $q < n / 2$ y $r := \lceil n / q \rceil \le \frac{n}{q} + 1 < \frac{3 n}{2 q}$ (por lo que $r^6 < 12 (n/q)^6$ y $r^9 < 39 (n/q)^9$).
Definimos la variable aleatoria
$$Y := \frac{1}{q^3} \sum_{v \in \mathbb{F}_q^3} t(S_v \cap R_0).$$
Por el Lema 4.1(3),
$$\mathbb{E}[Y] \le 35 p^3 q^2 r^6 < 420 p^3 \frac{n^6}{q^4} \le \frac{420}{15^3} \frac{p n^3}{q} = \frac{420}{3375} \frac{p n^3}{q} < \frac{1}{8} \frac{p n^3}{q}.$$
Por Cauchy–Schwarz, $\operatorname{Var}(Y) \le \max_{v \in \mathbb{F}_q^3} \operatorname{Var}(t(S_v \cap R_0))$. Expandiendo la varianza de $t(S_v \cap R_0) = \sum_{T} \mathbf{1}_{T \subseteq R_0}$ sobre pares de ternas $T_1, T_2 \subseteq S_v$ con $|T_1 \cap T_2| \in \{1, 2, 3\}$ y aplicando el Lema 4.1(3):
$$\operatorname{Var}(t(S_v \cap R_0)) \le 35 p^3 q^2 r^6 + 832 p^4 q^2 r^6 (\log r + 1) + 11000 p^5 q^2 r^9 = O\!\left(p^3 \frac{n^6}{q^4} + p^4 \frac{n^6 \log n}{q^4} + p^5 \frac{n^9}{q^7}\right).$$
Como $q \asymp p^{2/3} n$, los tres sumandos son respectivamente $O(p^{1/3} n^2)$, $O(p^{4/3} n^2 \log n)$ y $O(p^{1/3} n^2)$. Poniendo $\mu_0 := \frac{1}{4} \frac{p n^3}{q} \asymp p^{1/3} n^2$, la desigualdad de Chebyshev da
$$\Pr[Y \ge \mu_0] \le \Pr\!\left[Y - \mathbb{E}[Y] \ge \frac{1}{2} \mu_0\right] \le \frac{4 \operatorname{Var}(Y)}{\mu_0^2} = O\!\left(\frac{1}{p^{1/3} n^2} + \frac{p^{2/3} \log n}{n^2}\right) = O\!\left(\frac{\log n}{n^{3/2}}\right) = o(1).$$
Sea $\mathcal{E}(n, p) := \{Y < \mu_0\}$. Sobre $\mathcal{E}(n, p)$, para **todo** subconjunto $R \subseteq R_0$ con $|R| \ge \frac{1}{2} p n^3$, como $t(S_v \cap R) \le t(S_v \cap R_0)$, el Lema 4.1(1) implica
$$\frac{1}{q^3} \sum_{v \in \mathbb{F}_q^3} \big(|S_v \cap R| - t(S_v \cap R)\big) \ge \frac{|R|}{q} - Y > \frac{1}{2} \frac{p n^3}{q} - \frac{1}{4} \frac{p n^3}{q} = \frac{1}{4} \frac{p n^3}{q} \ge \frac{1}{120} p^{1/3} n^2.$$
Por tanto existe $v \in \mathbb{F}_q^3$ con $|S_v \cap R| - t(S_v \cap R) \ge \frac{1}{120} p^{1/3} n^2$. Eliminando un punto de cada terna colineal de $S_v \cap R$, obtenemos un subconjunto en posición general de $R$ de tamaño al menos $\frac{1}{120} p^{1/3} n^2$.

**Región 3 ($0 < p \le (Q_0 / 15)^{3/2} n^{-3/2}$ con $p n^3 \to \infty$).**
Observemos primero el conteo de ternas en $[n]^3$: para cualquier $x \in [n]^3$ y cada dirección primitiva $u$ (salvo signo, a lo sumo $13 k^2$ con $\|u\|_\infty = k \le n$), la recta $x + \mathbb{R} u$ contiene a lo sumo $\frac{2 n}{k}$ puntos de $[n]^3$ (para $k \le n/2$; y a lo sumo $2$ puntos si $k > n/2$, que no forman ternas), luego el grado de $x$ en el 3-grafo de ternas colineales de $[n]^3$ es
$$d_3(x) \le \sum_{k=1}^{\lfloor n/2 \rfloor} 13 k^2 \binom{\lfloor 2n/k \rfloor}{2} \le \sum_{k=1}^{\lfloor n/2 \rfloor} 13 k^2 \cdot \frac{2 n^2}{k^2} \le 13 n^3,$$
y por tanto $t([n]^3) \le \frac{13}{3} n^6 < 5 n^6$. De modo análogo, el número de pares $(T_1, T_2)$ en $[n]^3$ con $|T_1 \cap T_2| = 1$ es a lo sumo $n^3 (13 n^3)^2 = O(n^9)$, y con $|T_1 \cap T_2| = 2$ es a lo sumo $n^3 \sum_{k=1}^n 13 k^2 (2n/k)^3 = O(n^6 \log n)$.
Así, para cualquier $p' \in (0, 1]$ con $R' \sim [n]^3_{p'}$:
$$\mathbb{E}[t(R')] < 5 (p')^3 n^6, \qquad \operatorname{Var}(t(R')) = O\!\left((p')^3 n^6 + (p')^4 n^6 \log n + (p')^5 n^9\right).$$
Si $p' \le \frac{1}{5} n^{-3/2}$, entonces $\mathbb{E}[t(R')] < \frac{1}{5} p' n^3$, y por Chebyshev
$$\Pr\!\left[t(R') \ge \frac{1}{3} p' n^3\right] \le \frac{O((p')^3 n^6 + (p')^4 n^6 \log n + (p')^5 n^9)}{\Omega((p')^2 n^6)} = O\!\left(p' + (p')^2 \log n + (p')^3 n^3\right) = O(n^{-3/2}) = o(1).$$
- Si $p \le \frac{1}{5} n^{-3/2}$ y $p n^3 \to \infty$: por Chernoff $|R_0| \ge \frac{1}{2} p n^3$ con prob. $1 - o(1)$, y $t(R_0) < \frac{1}{3} p n^3$ con prob. $1 - o(1)$, de modo que borrando un punto de cada terna colineal queda $\alpha(R_0) \ge |R_0| - t(R_0) \ge \frac{1}{6} p n^3$.
- Si $\frac{1}{5} n^{-3/2} < p \le (Q_0 / 15)^{3/2} n^{-3/2}$: para cualquier subconjunto $R \subseteq R_0$ con $|R| \ge \frac{1}{2} p n^3$, como $\mathbb{E}[t(R_0)] \le 5 p^3 n^6 \le 5 (Q_0/15)^3 p n^3$ y $\operatorname{Var}(t(R_0)) / (p n^3)^2 = O_{Q_0}(n^{-3/2}) = o(1)$, en el evento $\mathcal{E}(n, p) := \{t(R_0) \le 6 (Q_0/15)^3 p n^3\}$ (de prob. $1 - o(1)$) todo subconjunto $R \subseteq R_0$ con $|R| \ge \frac{1}{2} p n^3$ tiene $t(R) \le t(R_0) \le C_0 |R|$ (para $C_0 := 12 (Q_0/15)^3$). Por el teorema elemental de alteración probabilística (reteniendo cada punto de $R$ con probabilidad $\eta := (3 C_0)^{-1/2}$ y borrando un punto por terna sobreviviente), $\alpha(R) \ge \frac{2}{3} \eta |R| = \Omega_{Q_0}(p n^3) = \Omega_{Q_0}(p^{1/3} n^2)$.

Tomando $c_1 > 0$ igual al mínimo de las constantes absolutas de las tres regiones se concluye la demostración. $\square$

*Demostración del Teorema 1.* Combina inmediatamente la Proposición 3.2 y la Proposición 4.2 (recordando que por Chernoff $|R_0| \ge \frac{1}{2} p n^3$ con probabilidad $1 - \exp(-\Omega(p n^3)) = 1 - o(1)$). $\square$

---

## 5. Conteo de $(s+1)$-uplas colineales y demostración de los Teoremas 2, 3 y 4

### Lema 5.1 (Cota uniforme sobre $Q_{s+1}([n]^3)$)
Para todo entero $n \ge 4$:
1. $Q_4([n]^3) \le 13 n^6 (\log n + 1)$, y en particular $Q_4([n]^3) \le 26 n^6 \log n$.
2. Para todo entero $s \ge 4$,
   $$Q_{s+1}([n]^3) \le \frac{78 e^2\, n^{s+3}}{(s+1)!}.$$

*Demostración.*
Sea $s \ge 3$. Toda $(s+1)$-upla colineal en $[n]^3$ yace en una única recta afín $\ell$ cuya dirección primitiva $u = (a, b, c) \in \mathbb{Z}^3 \setminus \{0\}$ (única salvo signo) tiene norma $k = \|u\|_\infty \ge 1$.
- El número de vectores primitivos $u$ (salvo signo) con $\|u\|_\infty = k$ es a lo sumo $13 k^2$.
- Para un $u$ fijo con $\|u\|_\infty = k$, el número de rectas $\ell$ de dirección $u$ que intersecan a $[n]^3$ es a lo sumo $(|a| + |b| + |c|) n^2 \le 3 k n^2$ (identificando cada recta por su punto de entrada $x_0 \in [n]^3$ con $x_0 - u \notin [n]^3$, como en el Lema 2.2).
- Por tanto, hay a lo sumo $39 k^3 n^2$ rectas de norma $k$ que intersecan a $[n]^3$.
- Cada tal recta contiene a lo sumo $L_k := \lfloor \frac{n-1}{k} \rfloor + 1$ puntos de $[n]^3$. Si $L_k < s + 1$ (en particular si $k > \frac{n-1}{s}$), no aporta ninguna $(s+1)$-upla. Para $1 \le k \le \lfloor (n-1)/s \rfloor$, se tiene
  $$L_k \le \frac{n}{k} + 1 \le \frac{n}{k}\left(1 + \frac{1}{s}\right),$$
  y como $(1 + 1/s)^{s+1} \le e^2$ para todo $s \ge 1$,
  $$\binom{L_k}{s+1} \le \frac{L_k^{s+1}}{(s+1)!} \le \frac{e^2}{(s+1)!} \left(\frac{n}{k}\right)^{s+1}.$$

Sumando sobre $1 \le k \le \lfloor (n-1)/s \rfloor$:
$$Q_{s+1}([n]^3) \le \sum_{k=1}^{\lfloor (n-1)/s \rfloor} 39 k^3 n^2 \cdot \frac{e^2}{(s+1)!} \frac{n^{s+1}}{k^{s+1}} = \frac{39 e^2\, n^{s+3}}{(s+1)!} \sum_{k=1}^{\lfloor (n-1)/s \rfloor} \frac{1}{k^{s-2}}.$$
- Para $s = 3$: $\frac{39 e^2}{24} < 12.01 < 13$ y $\sum_{k=1}^n \frac{1}{k} \le \log n + 1$ (y para $n \ge 4$, $\log n + 1 < 2 \log n$), lo que prueba (1).
- Para $s \ge 4$: $\sum_{k=1}^{\infty} \frac{1}{k^{s-2}} \le \sum_{k=1}^{\infty} \frac{1}{k^2} = \frac{\pi^2}{6} < 2$, lo que prueba (2). $\square$

### Lema 5.2 (Proyección genérica a $\mathbb{R}^2$)
Para todo conjunto finito $R \subset \mathbb{R}^3$, existe una proyección lineal $\pi: \mathbb{R}^3 \to \mathbb{R}^2$ que es inyectiva sobre $R$ y preserva exactamente la colinealidad: tres puntos $x, y, z \in R$ son colineales en $\mathbb{R}^3$ si y solo si $\pi(x), \pi(y), \pi(z)$ son colineales en $\mathbb{R}^2$. En particular, $\pi(R)$ tiene el mismo número máximo de puntos colineales que $R$ y $\alpha(\pi(R)) = \alpha(R)$.

*Demostración.*
Para una dirección de proyección $u \in \mathbb{R}^3 \setminus \{0\}$ (identificando $\pi_u$ con la proyección ortogonal sobre $u^\perp \cong \mathbb{R}^2$): dos puntos distintos $x, y \in R$ cumplen $\pi_u(x) = \pi_u(y)$ si y solo si $u \in \operatorname{span}(y - x)$; y tres puntos no colineales $x, y, z \in R$ tienen imágenes colineales si y solo si $u \in \operatorname{span}(y - x, z - x)$. Cada uno de estos subespacios propios de $\mathbb{R}^3$ tiene medida de Lebesgue cero, y al ser $R$ finito su unión no cubre $\mathbb{R}^3 \setminus \{0\}$. Cualquier $u$ fuera de esta unión sirve. $\square$

### Lema 5.3 (Concentración de $Q_4(R_0)$)
Para $p = c_0 n^{-1} (\log n)^{-1/3}$ ($c_0 > 0$ fijo) y $R_0 \sim [n]^3_p$, se cumple $\operatorname{Var}(Q_4(R_0)) = O_{c_0}(n^2 (\log n)^{-1/3})$.

*Demostración.*
Expandiendo $\operatorname{Var}(Q_4(R_0)) \le \sum_{j=1}^4 p^{8-j} N_j$, donde $N_j$ es el número de pares ordenados $(Q, Q')$ de cuádruplas colineales en $[n]^3$ con $|Q \cap Q'| = j$:
- $j = 4$: $N_4 = Q_4([n]^3) = O(n^6 \log n)$, aportando $p^4 N_4 = O(n^2 (\log n)^{-1/3})$.
- $j = 3$: $Q$ y $Q'$ yacen en la misma recta $\ell$ de norma $k$; sumando $39 k^3 n^2 (2n/k)^5$ sobre $1 \le k \le n$ se obtiene $N_3 = O(n^7)$, aportando $p^5 N_3 = O(n^2 (\log n)^{-5/3})$.
- $j = 2$: análogamente $N_2 \le \sum_{k=1}^n 39 k^3 n^2 (2n/k)^6 = O(n^8)$, aportando $p^6 N_2 = O(n^2 (\log n)^{-2})$.
- $j = 1$: un punto fijo $x \in [n]^3$ pertenece a a lo sumo $\sum_{k=1}^n 13 k^2 \binom{\lfloor 2n/k \rfloor}{3} = O(n^3 \log n)$ cuádruplas colineales; luego $N_1 = O(n^3 (n^3 \log n)^2) = O(n^9 \log^2 n)$, aportando $p^7 N_1 = O(n^2 (\log n)^{-1/3})$.

Sumando los cuatro términos resulta $\operatorname{Var}(Q_4(R_0)) = O_{c_0}(n^2 (\log n)^{-1/3})$. $\square$

---

### Demostración del Teorema 2 ($g(N) = O(N^{5/6}(\log N)^{1/6})$)
Basta probar la cota para $N \ge N_0$ suficientemente grande (los casos $2 \le N < N_0$ se absorben aumentando la constante $C$). Sea $n \ge 1000$ el menor entero tal que
$$\frac{1}{20} n^2 (\log n)^{-1/3} \ge N.$$
Entonces $n = \Theta\!\left(N^{1/2} (\log N)^{1/6}\right)$ y $\frac{1}{20} n^2 (\log n)^{-1/3} \le 2 N$ para $N \ge N_0$.
Tomemos $p := \frac{1}{10} n^{-1} (\log n)^{-1/3}$ y $R_0 \sim [n]^3_p$. Entonces $\mathbb{E}[|R_0|] = p n^3 = \frac{1}{10} n^2 (\log n)^{-1/3}$, y por el Lema 5.1(1):
$$\mathbb{E}[Q_4(R_0)] = p^4 Q_4([n]^3) \le 26 \cdot 10^{-4} n^2 (\log n)^{-1/3} = 0.026\, \mathbb{E}[|R_0|].$$
Por Chernoff, $|R_0| \ge \frac{3}{4} \mathbb{E}[|R_0|]$ con probabilidad $1 - o(1)$; por la desigualdad de Markov, $Q_4(R_0) \le \frac{1}{4} \mathbb{E}[|R_0|]$ con probabilidad al menos $1 - \frac{0.026}{0.25} > 0.89$ (de hecho con probabilidad $1 - o(1)$ por el Lema 5.3 y Chebyshev); y por la Proposición 3.2, $\alpha(R_0) \le c_2 p^{1/3} n^2$ con probabilidad $1 - o(1)$.

Por tanto, para $N \ge N_0$ existe una realización $R_0 \subseteq [n]^3$ que satisface simultáneamente las tres propiedades. Eliminando un punto de cada cuádrupla colineal de $R_0$, obtenemos un subconjunto $R \subseteq R_0$ sin $4$ puntos colineales de tamaño
$$|R| \ge |R_0| - Q_4(R_0) \ge \frac{1}{2} \mathbb{E}[|R_0|] = \frac{1}{20} n^2 (\log n)^{-1/3} \ge N.$$
Seleccionando un subconjunto $R' \subseteq R$ de tamaño exacto $|R'| = N$ y aplicando el Lema 5.2, obtenemos un conjunto $P := \pi(R') \subset \mathbb{R}^2$ de $N$ puntos sin $4$ puntos colineales tal que
$$\alpha(P) = \alpha(R') \le \alpha(R_0) \le c_2 p^{1/3} n^2 = c_2\, 10^{-1/3} n^{5/3} (\log n)^{-1/9}.$$
Como $n = O\!\left(N^{1/2} (\log N)^{1/6}\right)$ y $\log n = \Theta(\log N)$,
$$n^{5/3} (\log n)^{-1/9} = O\!\left(N^{5/6} (\log N)^{5/18 - 1/9}\right) = O\!\left(N^{5/6} (\log N)^{1/6}\right).$$
Luego $g(N) \le \alpha(P) = O\!\left(N^{5/6} (\log N)^{1/6}\right)$. $\square$

---

### Demostración del Teorema 3 ($f(N, s) = O(N^{5/6}/\sqrt{s})$ para $4 \le s \le N^{1/3}$)
Sea $N \ge N_0$ suficientemente grande (los valores $N < N_0$ se absorben en $C'$). Si $s > \frac{1}{400} N^{1/3}$, nótese que la cota elemental $f(N, s) \le 2 \lceil N / s \rceil$ (colocando a lo sumo $s$ puntos en cada una de $\lceil N/s \rceil$ rectas paralelas de forma genérica, es decir, eligiendo los puntos sucesivamente sobre cada recta fuera de las rectas determinadas por los pares de puntos ya elegidos en otras rectas, de modo que ninguna recta transversal contenga más de $2$ puntos y, al ser $s \ge 4$, ninguna recta contenga más de $s$ puntos; cualquier subconjunto en posición general contiene a lo sumo $2$ puntos de cada recta paralela) ya satisface $2 \lceil N/s \rceil = O\!\left(\frac{N^{5/6}}{\sqrt{s}}\right)$ porque $\sqrt{s} = \Theta(N^{1/6})$.

Supongamos pues $4 \le s \le \frac{1}{400} N^{1/3}$. Sea $n$ el menor entero tal que $\frac{1}{40} s n^2 \ge N$; entonces $n = \Theta\!\left((N/s)^{1/2}\right)$, $n \ge 1000$ (para $N \ge N_0$) y $s \le \frac{1}{400} N^{1/3} \implies p := \frac{s}{20 n} \le 1$ (de hecho, $\frac{s}{20 n} \le \frac{s^{3/2}}{20 \sqrt{40 N}} \le \frac{1}{20 \sqrt{40} \cdot 8000} < 1$).

Sea $R_0 \sim [n]^3_p$. Entonces $\mathbb{E}[|R_0|] = p n^3 = \frac{1}{20} s n^2 \ge 2 N$, y usando el Lema 5.1(2) junto con $(s+1)! > \left(\frac{s}{e}\right)^{s+1}$:
$$\mathbb{E}[Q_{s+1}(R_0)] = p^{s+1} Q_{s+1}([n]^3) \le 78 e^2 \left(\frac{s}{20 n}\right)^{s+1} \frac{n^{s+3}}{(s/e)^{s+1}} = 78 e^2 \left(\frac{e}{20}\right)^{s+1} n^2.$$
Como $s \ge 4$ y $\frac{e}{20} < 0.136$,
$$\frac{\mathbb{E}[Q_{s+1}(R_0)]}{\mathbb{E}[|R_0|]} \le \frac{78 e^2 \cdot 20}{s} \left(\frac{e}{20}\right)^{s+1} \le \frac{1560 e^2}{4} (0.136)^5 < 0.14 < \frac{1}{4}.$$
Por Markov, $\Pr\!\left[Q_{s+1}(R_0) \le \frac{1}{3} \mathbb{E}[|R_0|]\right] \ge 1 - \frac{0.14}{1/3} > \frac{1}{2}$. Por Chernoff, $\Pr\!\left[|R_0| \ge \frac{5}{6} \mathbb{E}[|R_0|]\right] = 1 - o(1)$, y por la Proposición 3.2 (como $p = \frac{s}{20 n} \gg n^{-3/2}$), $\Pr\!\left[\alpha(R_0) \le c_2 p^{1/3} n^2\right] = 1 - o(1)$.

Existe pues una realización $R_0 \subseteq [n]^3$ con $|R_0| - Q_{s+1}(R_0) \ge \frac{1}{2} \mathbb{E}[|R_0|] = \frac{1}{40} s n^2 \ge N$ y $\alpha(R_0) \le c_2 p^{1/3} n^2$. Borrando un punto de cada $(s+1)$-upla colineal de $R_0$, recortando a un subconjunto $R'$ de tamaño exacto $N$ y proyectando genéricamente a $\mathbb{R}^2$ por el Lema 5.2, obtenemos $P \subset \mathbb{R}^2$ de tamaño $N$ con a lo sumo $s$ puntos colineales y
$$\alpha(P) \le c_2 p^{1/3} n^2 = c_2\, 20^{-1/3} s^{1/3} n^{5/3} = O\!\left(s^{1/3} \left(\frac{N}{s}\right)^{5/6}\right) = O\!\left(\frac{N^{5/6}}{\sqrt{s}}\right),$$
con constante implícita completamente independiente de $N$ y $s$. $\square$

---

### Demostración del Teorema 4 (Exactitud de las construcciones en $[n]^3$)
1. **Conjunto de Balogh–Solymosi ($p = n^{-1} (\log n)^{-1/2}$):**
   Tenemos $\mathbb{E}[|R_0|] = n^2 (\log n)^{-1/2}$ y, por el Lema 5.1(1), $\mathbb{E}[Q_4(R_0)] \le 26 n^2 (\log n)^{-1} = o(\mathbb{E}[|R_0|])$. Por Chernoff y Markov, con probabilidad $1 - o(1)$, $|R_0| = (1 + o(1)) n^2 (\log n)^{-1/2}$ y $Q_4(R_0) = o(|R_0|)$, por lo que el conjunto borrado $R_{\mathrm{BS}}$ satisface $N = |R_{\mathrm{BS}}| = (1 + o(1)) n^2 (\log n)^{-1/2} \ge \frac{1}{2} p n^3$. Por la Proposición 3.2 y la Proposición 4.2(1), con probabilidad $1 - o(1)$,
   $$\alpha(R_{\mathrm{BS}}) = \Theta(p^{1/3} n^2) = \Theta\!\left(n^{5/3} (\log n)^{-1/6}\right).$$
   Como $n = \Theta(N^{1/2} (\log N)^{1/4})$ y $\log n = \Theta(\log N)$, resulta $n^{5/3} (\log n)^{-1/6} = \Theta\!\left(N^{5/6} (\log N)^{5/12 - 1/6}\right) = \Theta\!\left(N^{5/6} (\log N)^{1/4}\right)$.

2. **Conjunto con el umbral $p = \frac{1}{10} n^{-1} (\log n)^{-1/3}$:**
   Tenemos $\mathbb{E}[|R_0|] = \frac{1}{10} n^2 (\log n)^{-1/3}$ y $\mathbb{E}[Q_4(R_0)] \le 0.026\, \mathbb{E}[|R_0|]$. Por el Lema 5.3 y Chebyshev,
   $$\Pr\!\left[Q_4(R_0) > 0.13\, \mathbb{E}[|R_0|]\right] \le \frac{\operatorname{Var}(Q_4(R_0))}{(0.1\, \mathbb{E}[|R_0|])^2} = O\!\left(\frac{(\log n)^{1/3}}{n^2}\right) = o(1).$$
   Combinando con Chernoff, $|R_{\mathrm{umb}}| \ge |R_0| - Q_4(R_0) \ge \frac{1}{2} p n^3$ y $|R_{\mathrm{umb}}| \le |R_0| \le 2 p n^3$ con probabilidad $1 - o(1)$, luego $N = \Theta(n^2 (\log n)^{-1/3})$. Por las Proposiciones 3.2 y 4.2(1), con probabilidad $1 - o(1)$,
   $$\alpha(R_{\mathrm{umb}}) = \Theta(p^{1/3} n^2) = \Theta\!\left(n^{5/3} (\log n)^{-1/9}\right) = \Theta\!\left(N^{5/6} (\log N)^{1/6}\right).$$

3. **Conjuntos con a lo sumo $s$ colineales ($4 \le s \le n / 20$, $p = \frac{s}{20 n}$):**
   En la demostración del Teorema 3 ya se mostró que $|R_0| - Q_{s+1}(R_0) \ge \frac{1}{2} p n^3$ ocurre con probabilidad $\ge \frac{1}{2} - o(1)$. Si además $s \ge 10 \log n$, entonces $\mathbb{E}[Q_{s+1}(R_0)] \le 78 e^2 (0.136)^{10 \log n} n^2 < 78 e^2 n^{-17} = o(1)$, por lo que $Q_{s+1}(R_0) = 0$ con probabilidad $1 - o(1)$ y $|R_s| = |R_0| = (1 + o(1)) p n^3$ w.h.p. En todos los casos, sobre la intersección de los eventos de probabilidad $1 - o(1)$ de las Proposiciones 3.2 y 4.2(1) y de Chernoff ($|R_0| \le 2 p n^3$), todo subconjunto $R_s \subseteq R_0$ de tamaño $N \ge \frac{1}{2} p n^3$ cumple $N = \Theta(s n^2)$ y
   $$\alpha(R_s) = \Theta(p^{1/3} n^2) = \Theta(s^{1/3} n^{5/3}) = \Theta\!\left(\frac{N^{5/6}}{\sqrt{s}}\right).$$
$\square$
