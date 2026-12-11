"""R152 exact finite verification, not a simulation or the Wilson gap/CT proof."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product, combinations
from pathlib import Path
from sys import argv

pins = {
    'pf_star151':'a5b439eed4d333f04b443cf172765492fcc8580f',
    'pf_star_review151':'699cb42b573d79208090515f07bf5cf2d74a4588',
    'ward141':'39ee8a6a75d999ead31524edeff52e23edb398d1',
    'clip_entropy134':'910b34a068585baa255d1135b4571d86ac7204f4',
    'collective134':'97ad7d945335f44be0571344c4142ff9559f9e96',
    'compressed_gibbs_heatbath':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
}
for name,h in pins.items():
    raw=(Path(argv[1])/(name+'.md')).read_bytes()
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h

# Pseudometric, including wrap-around and multiple stored directions at one base.
diamtests=0
def geometric(N,S,L):
    d=lambda x,y:min(abs(x-y),N-abs(x-y))
    parts=[]
    for e in S:
        joined=[c for c in parts if min(d(e,j) for j in c)<=L]
        parts=[c for c in parts if c not in joined]+[[e]+sum(joined,[])]
    dia=[max(d(e,f) for e in C for f in C) for C in parts]
    xdist=[[d(x,z) for z in range(N)] for x in range(N)]
    for C in parts:
        for i,j in product(C,repeat=2):
            xdist[i][j]=0
    for k in range(N):
        for i,j in product(range(N), repeat=2):
            xdist[i][j]=min(xdist[i][j],xdist[i][k]+xdist[k][j])
    assert sum(dia)<=(len(S)-len(parts))*L
    for i,j in product(range(N), repeat=2):
        assert 0<=xdist[i][j]<=d(i,j)<=xdist[i][j]+sum(dia)
    return N*N
for N in (7,9):
    for n in range(5):
        for S in combinations(range(N),n):
            diamtests+=geometric(N,S,1)
    diamtests+=geometric(N,[0,0,1,N-1,4,4],1)

# Interior three spins, two retained spins. Actual unnormalized positive test
# law at fixed outside (e,f). Conditional influences are deliberately asymmetric.
states=list(product(range(2),repeat=3)); N=len(states)
def wt(x,e,f):
    a,b,c=x
    return F((2+a)*(3+b)*(7+2*c)*(4+e)*(3+2*f))*F(17+a*b,17)*F(13+b*c,13)*F(19+a*c,19)*F(23+e*a+2*e*b,23)*F(29+f*b+3*f*c,29)*F(31+e*f,31)
def distn(e,f):
    ww=[wt(x,e,f) for x in states]; return [w/sum(ww) for w in ww]
def flip(x,i):
    return x[:i]+(1-x[i],)+x[i+1:]
def cond(x,i,e,f):
    u=x[:i]+(0,)+x[i+1:]; v=flip(u,i)
    return wt(v,e,f)/(wt(u,e,f)+wt(v,e,f))
def op(A,v): return [sum(a*x for a,x in zip(row,v)) for row in A]
def solve(A,b):
    tab=[[int(i==j)-A[i][j] for j in range(3)]+[b[i]] for i in range(3)]
    for i in range(3):
        lead=tab[i][i]
        assert lead
        tab[i]=[v/lead for v in tab[i]]
        for j in range(3):
            if j!=i:
                c=tab[j][i]
                tab[j]=[u-c*v for u,v in zip(tab[j],tab[i])]
    return [row[-1] for row in tab]
def avg(v,p): return sum(a*b for a,b in zip(v,p))
tests=0
for e,f in product(range(2),repeat=2):
    A=[[max(abs(cond(x,i,e,f)-cond(flip(x,j),i,e,f)) for x in states) for j in range(3)] for i in range(3)]
    assert A[0][1]!=A[1][0]
    H=[F(8,9)**k for k in (2,1,0)]
    assert all(2*x<=h for x,h in zip(op(A,H),H))
    b=[max(abs(cond(x,i,e,f)-cond(x,i,e,1-f)) for x in states) for i in range(3)]
    u=solve(A,b)
    assert all(0<=v<=2*max(t/h for t,h in zip(b,H))*h for v,h in zip(u,H))
    P,P1=distn(e,f),distn(e,1-f)
    for mask in range(1<<N):
        y=[(mask>>k)&1 for k in range(N)]
        delta=[max(abs(y[k]-y[states.index(flip(x,i))]) for k,x in enumerate(states)) for i in range(3)]
        assert abs(avg(y,P)-avg(y,P1))<=sum(r*t for r,t in zip(delta,u))
        tests+=1
    # Z(s,t)=sum W_x(1+s F_x+t G_x+st(F_x G_x+K_x)).
    # Includes a NONZERO direct mixed log contact K_x independent of gauge covariance.
    X=[F(3*x[0]+x[2]-1,7) for x in states]
    Y=[F(x[1]-5*x[2]+e+f,11) for x in states]
    C=[F(4+sum(x),13) for x in states]
    w=[wt(x,e,f) for x in states]
    Z=sum(w); ZX=avg(X,w); ZY=avg(Y,w); ZXY=avg([x*y+c for x,y,c in zip(X,Y,C)],w)
    pder=(Z*ZXY-ZX*ZY)/Z**2
    cov=avg([x*y for x,y in zip(X,Y)],P)-avg(X,P)*avg(Y,P)
    assert pder==cov+avg(C,P)!=cov
Z={(e,f):sum(wt(x,e,f) for x in states) for e,f in product(range(2),repeat=2)}
R=Z[1,1]*Z[0,0]/(Z[1,0]*Z[0,1])
# Direct two-state decimated TV vs oscillation log R /4:
# rational bound TV <= (|R-1|)/(1+sqrt(R))² <= |log R|/4;
# check the first inequality without extracting any floating roots.
assert R>1
tv=abs(Z[1,1]/(Z[1,1]+Z[0,1])-Z[1,0]/(Z[1,0]+Z[0,0]))
D=(R-1)-tv*(R+1)
assert D>=0 and D*D>=4*R*tv*tv and tv>0

# Actual center-link Wilson plaquette signs on a 4x4 periodic 2D fixture:
# at beta=log 2 the gauge factor is rational 2**sum(c_p), c_p=±1.
# Finitely many center signs are tested here, not the 4D Wilson matrix.
side=4
edge=lambda x,y,i:2*((x%side)*side+(y%side))+i
plaquettes=[(edge(x,y,0),edge(x+1,y,1),edge(x,y+1,0),edge(x,y,1))
            for x,y in product(range(side),repeat=2)]
S=(edge(0,0,0),edge(1,0,1),edge(2,2,0))
parts=(set(S[:2]),set(S[2:]))
ext=[j for j in range(2*side*side) if j not in S]
sm=sum(1<<j for j in S)
ps=[sum(1<<j for j in p) for p in plaquettes]
def cs(mask,p): return 1-2*((mask&p).bit_count()%2)
def weight(mask): return F(2)**sum(cs(mask,p) for p in ps)
inner=[sum(a<<j for a,j in zip(bits,S)) for bits in states]
base=sum(1<<j for j in ext if j%3==1)
# Test sparse, dense, locally flat and arbitrary deterministic patterns.
etas={0,sum(1<<j for j in ext)}|{1<<j for j in ext}|{
  sum(1<<j for j in ext if ((j+1)*n*83+53*j*j)%107<53) for n in range(1,109)}
center_count=0; quiet=0
for eta in etas:
    assert not eta&sm
    active=[p for p in ps if cs(eta,p)==-1 and p&sm]
    far=[p for p in ps if cs(eta,p)==-1 and not(p&sm)]
    w0=[weight(base|u) for u in inner]; w1=[weight((base^eta)|u) for u in inner]
    ratio=[w/z for w,z in zip(w1,w0)]
    for k,u in enumerate(inner):
        rooted=F(2)**sum(-2*cs(base|u,p) for p in active)
        fixed=F(2)**sum(-2*cs(base,p) for p in far)
        assert ratio[k]==fixed*rooted
    if not active:
        assert [w/sum(w1) for w in w1]==[w/sum(w0) for w in w0]
        quiet+=1
    for C in parts:
        cm=sum(1<<j for j in C)
        if not any(cm&p for p in active):
            for k,u in enumerate(inner):
                inds=[j for j,v in enumerate(inner) if not((v^u)&~cm)]
                assert w1[k]/sum(w1[j] for j in inds)==w0[k]/sum(w0[j] for j in inds)
    center_count+=1
assert quiet>1
print(f'PASS: {len(pins)} Git pins; {diamtests} periodic metric pairs; {tests} normalized event comparisons; four exact mixed/contact jets; nonzero retained TV; {center_count} center changes ({quiet} fully quiet).')
