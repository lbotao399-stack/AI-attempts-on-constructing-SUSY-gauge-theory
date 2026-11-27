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
al,au=gap(A);bl,bu=gap(B)
ml,mu=square_box(fnorm2(M))
assert min(al,bl,ml)>0
l,u=ml/(au*bu),mu/(al*bl)
assert 0<l<=u<1
T=(1+l,1/(1-u))
pair=[]
for c in range(3):
    i=(c,c+3)
    aa=sum(A[j][j][0] for j in i)/2
    bb=sum(B[j][j][0] for j in i)/2
    rb=tuple(t/2 for t in square_box(fnorm2([[M[j][k] for k in i] for j in i])))
    rr=rb[0]/((aa+eps)*(bb+eps)),rb[1]/((aa-eps)*(bb-eps))
    assert rr[0]>0
    pair.append(dict(color_frame=c,a=list(map(float,(aa-eps,aa+eps))),b=list(map(float,(bb-eps,bb+eps))),
          mixed_normalized_squared_ratio=list(map(float,rr)),
          determinant_ratio=list(map(float,((1+rr[0])**2,(1+rr[1])**2)))))
p0=sum(A[i][i][0] for i in range(6))/6; p1=sum(B[i][i][0] for i in range(6))/6
cf=(p0-eps)/(p1+eps),(p0+eps)/(p1-eps)
assert cf[1]<1 and T[0]>1
def out_num(x,sgn):
    f=float(x)
    return float(np.nextafter(f,-np.inf if sgn<0 else np.inf))
def vals(x):return [out_num(x[0],-1),out_num(x[1],1)]
for row in pair:
    for key in ('a','b','mixed_normalized_squared_ratio','determinant_ratio'):
        row[key]=vals(row[key]) # one extra outward ulp on display
print(json.dumps(dict(status='PASS',scope='original fixed normalized U700050, source origin0, no solve, raw response only',
    source_error_upper=out_num(eps,1),input_sha256=pins,
    lambda_plus=vals((al,au)),lambda_minus=vals((bl,bu)),mixed_fro_squared=vals((ml,mu)),
    full_same_site_gauge_invariant_det_ratio=vals(T),invariant_trace_plus_over_minus=vals(cf),
    fixed_adjoint_color_frame_pairs=pair,
    Pf_positivity='same-field orientation from prior holonomy proof only; not full retained determinant or a signed law'),indent=2))

