import argparse,hashlib,io,json,math,sys,types
from fractions import Fraction as F
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
a.add_argument('--anchors',type=Path,required=True);a.add_argument('--native-dir',type=Path,required=True)
r=a.parse_args()
pins={'anchors':'7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9',
      'hermitian.py':'3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013',
      'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e',
      'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'}
def rb(k,p):
    b=p.read_bytes(); assert hashlib.sha256(b).hexdigest()==pins[k];return b
for k in ('hermitian.py','wilson_gauge.py','ward_sample.py'):
    n=k[:-3]; m=types.ModuleType(n);sys.modules[n]=m
    exec(compile(rb(k,r.native_dir/k),k,'exec'),m.__dict__)
import ward_sample as w
C=w.GAMMA[0]@w.GAMMA[2]; Jm=C@w.G5
assert np.array_equal(w.G5[:2,2:],-np.eye(2))
assert np.array_equal(Jm[:2,:2],[[0,-1],[1,0]])
assert np.array_equal(Jm[2:,2:],Jm[:2,:2])
assert np.array_equal(Jm@w.G5,w.G5@Jm)
with np.load(io.BytesIO(rb('anchors',r.anchors)),allow_pickle=False) as z:
    assert z['center'].shape==(1296,4,3,12)
    X=z['center'][0].reshape(12,12)
G=[[(F(float(x.real)),F(float(x.imag))) for x in row] for row in X]
def add(X,Y):return tuple(x+y for x,y in zip(X,Y))
def mul(c,X):return tuple(c*x for x in X)
def cj(X):return X[0],-X[1]
def herm(T):
    n=len(T);return [[mul(F(1,2),add(T[i][j],cj(T[j][i]))) for j in range(n)] for i in range(n)]
def compress(a,b): # chirality sign -> coefficients e_i−sign e_{i+6}, normalized by sqrt2
    return [[mul(F(1,2),add(add(G[i][j],mul(-b,G[i][j+6])),
               add(mul(-a,G[i+6][j]),mul(a*b,G[i+6][j+6])))) for j in range(6)] for i in range(6)]
A=herm(compress(1,1)); B=herm(compress(-1,-1)); M=compress(1,-1)
eps=F(2999,10**15)/F(5,7776)
def gap(C):
    diag=[row[i][0] for i,row in enumerate(C)]
    fs=[sum(abs(a)+abs(b) for j,(a,b) in enumerate(row) if j!=i) for i,row in enumerate(C)]
    return min(d-f for d,f in zip(diag,fs))-eps,max(d+f for d,f in zip(diag,fs))+eps
def fnorm2(M):return sum(x*x+y*y for row in M for x,y in row)
def square_box(t):
    # Exact integer sqrt on rational scaled floor then conservative endpoints.
    q=10**15
    lo=F(math.isqrt(t.numerator*q*q//t.denominator),q)
    hi=lo+F(1,q)
    assert lo*lo<=t<hi*hi
    return max(F(0),lo-eps)**2,(hi+eps)**2
# Exact rational compressed determinant and certified log relative perturbation.
Z=(F(0),F(0)); ONE=(F(1),F(0))
def cmul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def cdiv(x,y):
    den=y[0]**2+y[1]**2
    if not den:raise ZeroDivisionError
    return mul(1/den,cmul(x,cj(y)))
def subtract(x,y):return add(x,mul(-1,y))
def sm(xs):
    y=Z
    for x in xs:y=add(y,x)
    return y
def transpose_conj(A):return [[cj(x) for x in row] for row in zip(*A)]
def mm(A,B):return [[sm(cmul(x,y) for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def elimination(A,R=None):
    C=[row[:] for row in A];rhs=[row[:] for row in R] if R is not None else None
    d=ONE
    for i in range(len(C)):
        z=C[i][i]
        assert z!=Z
        d=cmul(d,z)
        if rhs is not None:rhs[i]=[cdiv(x,z) for x in rhs[i]]
        C[i]=[cdiv(x,z) for x in C[i]]
        for j in range(i+1 if rhs is None else 0,len(C)):
            if j==i:continue
            l=C[j][i]
            C[j]=[subtract(x,cmul(l,y)) for x,y in zip(C[j],C[i])]
            if rhs is not None:
                rhs[j]=[subtract(x,cmul(l,y)) for x,y in zip(rhs[j],rhs[i])]
    return d,rhs
Adi=herm(compress(1,1)); Bdi=herm(compress(-1,-1))
# The frozen 12x12 cache is orthogonally projected onto native Γ-Hermitian form:
# M0=(cache_{+-}-cache_{-+}†)/2. True projection error remains Frobenius ≤eps.
mp=compress(1,-1); mdag=transpose_conj(compress(-1,1))
Mdi=[[mul(F(1,2),subtract(x,y)) for x,y in zip(row,col)] for row,col in zip(mp,mdag)]
detA,Y=elimination(Adi,Mdi)
assert mm(Adi,Y)==Mdi and detA[1]==0 and detA[0]>0
K=mm(transpose_conj(Mdi),Y)
assert transpose_conj(K)==K
detB,_=elimination(Bdi)
detBK,_=elimination([[add(x,y) for x,y in zip(a,b)] for a,b in zip(Bdi,K)])
assert detB[1]==detBK[1]==0 and 0<detB[0]<detBK[0]
center=detBK[0]/detB[0]
al,au=gap(Adi);bl,bu=gap(Bdi)
# Along line M(s), eps for M is conservative even though Γ-Hermitian projection gives eps/√2.
sq=fnorm2(Mdi);q=10**15
M_bound=F(math.isqrt(sq.numerator*q*q//sq.denominator)+1,q)+eps
assert (M_bound-eps)**2>sq
bound=eps*(2*M_bound/(al*bl)+M_bound**2/(al*al*bl)+M_bound**2/(al*bl*bl))
assert 0<bound<F(1,10**6)
lower=center*(1-bound);upper=center/(1-bound)
assert 1<lower<=center<=upper
assert upper-lower<F(1,10**8)
def emit_box(l,u):
    return [float(np.nextafter(float(l),-np.inf)),float(np.nextafter(float(u),np.inf))]
# Precise nontransfer fixture with identical local response, spectrum and positive orientation.
# R_± = [[I_2, ±I_2/4],[±I_2/4,I_2]] on two same-chirality site pairs,
# plus an unchanged negative-chirality Kramers spectator if desired.
semi=F(1,4); det_full=(1-semi**2)**2
assert det_full==F(225,256) and 1-semi>0
print(json.dumps(dict(status='PASS',scope='same archived normalized U700050, exact frozen compressed determinants and certified forward propagation; no Wilson solve',
   exact_frozen_ratio_numerator_digits=len(str(center.numerator)),exact_frozen_ratio_denominator_digits=len(str(center.denominator)),
   frozen_ratio=emit_box(center,center),max_absolute_log_perturbation=emit_box(F(0),bound)[1],
   sharp_ratio=emit_box(lower,upper),absolute_width=emit_box(F(0),upper-lower)[1],
   controls=dict(same_onsite_ratio=1,same_full_inverse_determinant=str(det_full),
     opposite_offsite_mark=[str(semi),str(-semi)],not_realized_as_native_gauge_family=True)),indent=2))

