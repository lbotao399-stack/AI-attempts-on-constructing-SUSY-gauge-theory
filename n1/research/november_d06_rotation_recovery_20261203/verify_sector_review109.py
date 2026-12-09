"""R109 independent exact checks of symmetric rim transport, Haar counting and log change.

Binary tetrahedral group, noncommuting, not a simulation of a 4D measure.
"""
from itertools import product
from fractions import Fraction as F
from math import prod
from random import Random

# Unit quaternions doubled.  Finite 24-element subgroup.
G = [tuple(s*2*int(i == j) for i in range(4)) for j in range(4) for s in (1,-1)]
G += list(product((-1,1),repeat=4))
idx = {g:i for i,g in enumerate(G)}
def qmul(p,q):
    a,b,c,d=p; e,f,g,h=q
    v=(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    assert all(t%2==0 for t in v)
    return tuple(t//2 for t in v)
tab = [[idx[qmul(p,q)] for q in G] for p in G]
inv = [idx[(a,-b,-c,-d)] for a,b,c,d in G]
I=idx[(2,0,0,0)]; H=idx[(1,1,1,1)]; Hi=inv[H]
def qprod(qs):
    p=I
    for q in qs:p=tab[p][q]
    return p
def orm(q,s):return q if s==1 else inv[q]
def map_table(h):
    cs=[qprod((inv[p],h,p)) for p in range(24)]
    return {(s,p,q):orm(tab[cs[p]][orm(q,s)],s) for s,p,q in product((1,-1),range(24),range(24))}
plus=map_table(H); minus=map_table(Hi)
# Orientation +,+,-,- as on an actual square.
signs=(1,1,-1,-1)
def transform(original,table):
    p=I; out=[]; code=0
    for s,q in zip(signs,original):
        a=table[s,p,q]; out.append(a); code=24*code+a
        p=tab[p][orm(q,s)]
    return out,code,p
for s,p,q in product((1,-1),range(24),range(24)):
    a=G[plus[s,p,q]]; b=G[minus[s,p,q]]
    assert tuple(x+y for x,y in zip(a,b))==G[q] # 2 cos(theta)=1
N=24**4
seen_plus=bytearray(N); seen_minus=bytearray(N)
h4=qprod([H]*4); hi4=inv[h4]
for q in product(range(24),repeat=4):
    qp,ip,p=transform(q,plus); qm,im,p0=transform(q,minus)
    assert p0==p
    assert not seen_plus[ip] and not seen_minus[im]
    seen_plus[ip]=seen_minus[im]=1
    assert transform(qp,minus)[0]==list(q)
    assert qprod(orm(v,s) for v,s in zip(qp,signs)) == tab[h4][p]
    assert qprod(orm(v,s) for v,s in zip(qm,signs)) == tab[hi4][p]
assert all(seen_plus) and all(seen_minus)
# Exact sum of the two Wilson log-likelihood changes for arbitrary quaternion
# means with t<=1 (here each is arithmetic mean of 81 actual group elements).
rng=Random(3109)
for _ in range(512):
    q=[rng.randrange(24) for _ in range(4)]
    qp=transform(q,plus)[0]; qm=transform(q,minus)[0]
    M=[]
    for j in range(4):
        z=[G[rng.randrange(24)] for _ in range(81)]
        M.append(tuple(F(sum(r[l] for r in z),162) for l in range(4)))
    def exponent(links):
        return sum(sum(mk*vk for mk,vk in zip(m,G[v]))/2 for m,v in zip(M,links))
    e=exponent(q); a=exponent(qp); b=exponent(qm)
    assert (a+b)/2-e == -e/2 >= -2 # k=1 and beta=1, cos(theta)=1/2
# Verify sharp finite arithmetic of cap/lower costs (no transcendental rounding).
for j in range(1,65):
    delta=F(j,512); rho=delta/32
    z=(delta+2*rho)/2
    # arcsin(z) <= z / sqrt(1-z^2), 2 sin(asin(z)/4) <= asin(z)/2
    assert (z/2)**2 <= (2*delta/7)**2*(1-z*z)
    assert rho+3*(2*delta/7)<delta
print(f"PASS: {2*N} nonabelian full four-link Haar permutations, {N} inverse and {2*N} oriented Wilson words; 1152 paired quaternion chord identities, 512 exact 81-mode log likelihoods, 64 moving-threshold cap margins.")
# Geodesic upper cost on four group deviations: for rational SU(2) angles
# chosen so the reference threshold equals chord of a commuting fourfold,
# enumerate noncommuting words and the exact rational gauge action. Check
# positive-action optimality and its explicit equality case, without quadrature.
def qm(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
one=(F(1),F(0),F(0),F(0)); sharp=0; equal=0
for m in (128,192,256):
    c=F(m*m-1,m*m+1); sn=F(2*m,m*m+1)
    u=(c,sn,F(0),F(0)); u2=qm(u,u); u4=qm(u2,u2)
    assert 4*(1-u[0])>0 and u4[0]>0 and 2*(1-u4[0])<=F(1,64)
    gs=[one]
    for axis,sign in product((1,2),(-1,1)):
        for ct,st in ((c,sn),u2[:2]):
            vv=[ct,F(0),F(0),F(0)]; vv[axis]=sign*st; gs.append(tuple(vv))
    pairs=[(qm(a,b),2-a[0]-b[0]) for a,b in product(gs,repeat=2)]
    for (a,x),(b,y) in product(pairs,repeat=2):
        re=a[0]*b[0]-sum(a[i]*b[i] for i in range(1,4))
        if re<=u4[0]:
            assert x+y>=4*(1-c)
            if x+y==4*(1-c):
                assert re==u4[0]
                equal+=1
        sharp+=1
assert equal>0
print(f"PASS: {sharp} exact noncommuting four-link action/threshold cases; {equal} sharp aligned equality cases.")
