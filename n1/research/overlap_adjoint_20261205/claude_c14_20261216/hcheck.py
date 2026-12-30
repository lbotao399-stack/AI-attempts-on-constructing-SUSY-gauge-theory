# Direct check of the deterministic bound h(y) <= 12[ l^-4 sum_x theta_xy + l^-4 sum_x o_x + o_y ],
# theta, o <= (sum sqrt A)(sum c^2/sqrt A), adjoint chord ||1-Ad g|| = 2|vec g|, ell = 9, random SU(2) links.
import numpy as np, itertools, math, sys, time
sys.path.insert(0, '.')
import paths
from paths import P, qmul, qinv, chord, hier_word, canon, gamma, sort_word, field
def lasso_bound(U, word, start=(0,0,0,0)):
    swaps, final = sort_word(word); sA = 0.0; sc = 0.0
    for (A, s, t) in swaps:
        PA, p = P(U, start, A)
        UR = qmul(P(U, p, [s, t])[0], qinv(P(U, p, [t, s])[0]))
        A_ = abs(s[1]*t[1]); sA += math.sqrt(A_); sc += chord(UR)**2/math.sqrt(A_)
    return sA*sc
t0 = time.time(); j = 2; l = 9
for eps in (0.05, 0.2):
    U = field(l, eps); O = (0,)*4
    pts = list(itertools.product(range(l), repeat=4))
    Pc = {x: P(U, O, canon(x))[0] for x in pts}; Ph = {x: P(U, O, hier_word(x, j))[0] for x in pts}
    ob = {x: lasso_bound(U, hier_word(x, j)) for x in pts}
    obar = sum(ob.values())/l**4
    for y in [(1,2,0,4), (8,8,8,8), (4,0,7,2)]:
        h = 0.0; tb = 0.0
        for x in pts:
            Pg = P(U, y, gamma(y, x))[0]
            PL = qmul(qmul(qinv(Ph[y]), Ph[x]), qinv(Pg))
            h += 4*(PL[1]**2+PL[2]**2+PL[3]**2)          # ||1-Ad hol||^2
            tb += lasso_bound(U, canon(y)+gamma(y, x))
        h /= l**4; bound = 12*(tb/l**4 + obar + ob[y])
        print(f"eps={eps} y={y}: h(y)={h:.4e}  bound={bound:.4e}  ratio={bound/h:.2f}", flush=True)
print(f"{time.time()-t0:.1f}s")
