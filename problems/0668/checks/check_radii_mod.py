import json
from itertools import combinations

# Points (xa,xb,ya,yb): (X,Y)=36*(Re(z)/sqrt(3),Im(z)), X=xa+xb*r, Y=ya+yb*r, r=sqrt(33); d2*36^2=3*dx^2+dy^2.

def padd(*ps):
    return tuple(map(sum, zip(*ps)))

def rmul(u, v):
    return (u[0]*v[0] + 33*u[1]*v[1], u[0]*v[1] + u[1]*v[0])

def d2(P, Q):
    dx, dy = (P[0]-Q[0], P[1]-Q[1]), (P[2]-Q[2], P[3]-Q[3])
    a, b = rmul(dx, dx), rmul(dy, dy)
    return (3*a[0] + b[0], 3*a[1] + b[1])

def make_X(s):
    D = [(0,0,0,0), (18,0,18,0), (18,0,-18,0)]
    V = [(0,0,0,0), (15,-1,15,3), (15,1,-15,3)]
    T = [(0,0,0,0), (6,0,0,-6), (3,3*s,9*s,-3)]
    return [padd(d, v, t) for d in D for v in V for t in T]

def neigh(u):
    i, j, k = u//9, (u//3)%3, u%3
    return ([9*((i+a)%3)+3*j+k for a in (1,2)] +
            [9*i+3*((j+a)%3)+k for a in (1,2)] +
            [9*i+3*j+((k+a)%3) for a in (1,2)])

def rot(P, M):  # 120 degrees around centroid M in scaled coordinates
    dx, dy = (P[0]-M[0], P[1]-M[1]), (P[2]-M[2], P[3]-M[3])
    a, b = dx[0]+dy[0], dx[1]+dy[1]
    c, d = 3*dx[0]-dy[0], 3*dx[1]-dy[1]
    assert a%2 == b%2 == c%2 == d%2 == 0
    return (M[0]-a//2, M[1]-b//2, M[2]+c//2, M[3]+d//2)

HS = (10000, 10061, 10103)

def check_mod(P, Q, R, h):
    m = h*h - 33
    def ev(z): return (z[0]+z[1]*h)%m, (z[2]+z[3]*h)%m
    x1, y1 = ev(P); x2, y2 = ev(Q); x3, y3 = ev(R)
    A = (3*(x1-x2)**2 + (y1-y2)**2) % m
    B = (3*(x2-x3)**2 + (y2-y3)**2) % m
    C = (3*(x3-x1)**2 + (y3-y1)**2) % m
    D = (2*A*B + 2*B*C + 2*C*A - A*A - B*B - C*C) % m
    return (A*B*C - 1296*D) % m == 0

def passes(pts, hs=HS):
    sets = []
    for h in hs:
        ok = {tr for tr in combinations(range(len(pts)), 3)
              if check_mod(pts[tr[0]], pts[tr[1]], pts[tr[2]], h)}
        sets.append(ok)
    return set.intersection(*sets), [len(s) for s in sets]

def outer(pts):
    assert all(sum(p[k] for p in pts) % 27 == 0 for k in range(4))
    M = tuple(sum(p[k] for p in pts)//27 for k in range(4))
    P0 = (36, 0, 0, 0)
    P1 = rot(P0, M); P2 = rot(P1, M)
    cs = [[i for i, q in enumerate(pts) if d2(P, q) == (1296, 0)]
          for P in (P0, P1, P2)]
    assert all(len(c) == 4 for c in cs)
    tri = {tuple(sorted(c3)) for c in cs for c3 in combinations(c, 3)}
    return cs, tri

res, pass_by_s = {}, {}
for s in (1, -1):
    pts = make_X(s)
    assert len(set(pts)) == 27
    good, per_h = passes(pts)
    pass_by_s[s] = good
    cs, outer_set = outer(pts)
    inner_set = {tuple(sorted(t)) for u in range(27)
                 for t in combinations(neigh(u), 3)}
    union = inner_set | outer_set
    res["X+" if s == 1 else "X-"] = {
        "total_triples": 2925, "circumradius_1": len(good), "per_h": per_h,
        "at_most_552": len(good) <= 552,
        "outer_contacts_per_center": [len(c) for c in cs],
        "inner_540_unique": len(inner_set) == 540,
        "outer_12_unique": len(outer_set) == 12,
        "disjoint": inner_set.isdisjoint(outer_set),
        "coverage": good == union,
        "missing": len(good - union), "extra": len(union - good),
    }
mut = list(make_X(1))
mut[0] = (mut[0][0]+1, mut[0][1], mut[0][2], mut[0][3])
mut_good, mut_per_h = passes(mut)
res["mutated_control"] = {
    "mutation": "X+ index 0: scaled X += 1",
    "circumradius_1": len(mut_good), "per_h": mut_per_h,
    "differs_from_X+": mut_good != pass_by_s[1],
    "rejected": len(mut_good) != 552,
}
res["both_forms_same_index_triples"] = len(pass_by_s[1] & pass_by_s[-1])
print(json.dumps(res, indent=2, sort_keys=True))
