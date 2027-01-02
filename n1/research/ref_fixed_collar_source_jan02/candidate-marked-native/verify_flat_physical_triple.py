"""Independent flat Wick detector using actual strength-compatible raw lambda triples.
Imports the already exact Gaussian integer breaking census for its coefficients.
"""
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('exact_flat_cubic.py').read())
import sympy as S
from itertools import permutations
E=S.sqrt(13)
# D^{-1} = I - (sqrt13-3)/4 * sum_mu gamma_mu T_mu.
A=add(W,sc(-3,ident(64)))
def symm(P):
    return S.Matrix(P[0].tolist())+S.I*S.Matrix(P[1].tolist())
Cs=symm(kron(ident(16),C));As=symm(A)
Cov=Cs-(E-3)/4*As*Cs # actual L(lambda lambda)=-M^-1
coeff=out[0]
# Return normalized L(O X) for sorted odd O triple, all colors distinct;
# block Wick cross only, Pf([[0,B],[-B^T,0]])=-det B for k=3.
def calc(o):
    total=0
    for w,(cr,ci) in coeff.items():
        if not(cr or ci):continue
        ciw={v%3:j for j,v in enumerate(w)}
        if len(ciw)!=3:continue
        p=[ciw[v%3] for v in o]
        sign=(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        val=1
        for i,j in enumerate(p):
            v=Cov[o[i]//3,w[j]//3]
            if not v:val=0;break
            val*=v
        if val:total-=sign*(cr+S.I*ci)*val
    return S.simplify(total/(208*E))
candidates=[]
# First test the local action witness coordinates and all their spin alternatives.
for a,b,c in [(0,1,2),(0,2,1),(1,2,0)]:
    for x,y,z0 in [(0,0,1),(0,0,0),(0,1,2),(0,1,4)]:
        for s in range(4):
            for u in range(4):
                for v in range(4):
                    w=tuple(sorted(((x*4+s)*3+a,(y*4+u)*3+b,(z0*4+v)*3+c)))
                    if len(set(w))==3:candidates.append(w)
for o in candidates:
    val=calc(o)
    if val!=0:
        print('strength-compatible flat raw test',tuple(slot(i) for i in o),'L(O X)=',val)
        print('PASS exact nonzero flat Wick triple with 3 distinct colors')
        break
else: raise AssertionError('no triple found')
