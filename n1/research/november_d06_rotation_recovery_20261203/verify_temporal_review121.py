"""Independent R121 temporal audit fixtures. Stdlib only; toy checks are not transfer proofs."""
from pathlib import Path
from hashlib import sha1
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb, factorial
from collections import Counter

base=Path(__file__).resolve().parent
pins=dict([('temporal121.md','2bc525070f8057e655246a0d3e94c5aba62ac27a'),('Temporal121.lean','12b0f69ead8d5c36635a77334b7b438fde60db66'),('verify_temporal121.py','22eee5d62d01ea7b37bdd83771f4dfedcbb7931a')])
for f,p in pins.items():
    t=(base/f).read_bytes()
    assert sha1(f'blob {len(t)}\0'.encode()+t).hexdigest()==p
I=(1,0,0,0,1,0,0,0,1); O=(0,)*9
def mul(a,b): return tuple(sum(a[3*i+k]*b[3*k+j] for k in range(3)) for i in range(3) for j in range(3))
def T(a): return tuple(a[3*j+i] for i in range(3) for j in range(3))
def scale(c,a): return tuple(c*x for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return add(a,scale(-1,b))
def word(w):
    a=I
    for b in w: a=mul(a,b)
    return a
def split(X,Y,h):
    # Forward Taylor coefficients and a one-state absorbing residual (no subset enumeration).
    p,r=[I]+[O]*(h-1),O
    for x,y in zip(X,Y):
        d=sub(y,x)
        r=add(mul(r,y),mul(p[-1],d))
        p=[add(mul(a,x),mul(b,d)) for a,b in zip(p,[O]+p[:-1])]
    return tuple(map(sum,zip(*p))),r

# Adjoint matrices with exact entries in units of 1/25, not scalar test words.
# Every chronological leaf on a fixed word carries the same dropped 25^(-n).
P=(0,0,1,1,0,0,0,1,0); H=(0,-1,0,1,0,0,0,0,1)
rot=(25,0,0,0,-7,-24,0,24,-7)
U=[rot,word([P,rot,T(P)]),word([T(P),rot,P]),T(rot)]
A=[H,P,T(H),word([H,P])]
G=[I,H,T(P),word([P,H])]; K=[H,T(P),P,T(H)]
B=[T(U[(e+1)%4]) for e in range(4)]
# Two independent gauge frames (earlier u and later v), temporal connector bringing v into u.
def lists(eps,trav,changed=False):
    X=[]; Y=[]
    for e,sgn in trav:
        l,r=e,(e+1)%4;c,d=U[e],B[e]; al,ar=A[l],A[r]
        if changed:
            c=word([G[l],c,T(G[r])]); d=word([K[l],d,T(K[r])])
            al=word([G[l],al,T(K[l])]); ar=word([G[r],ar,T(K[r])])
        y=word([al,d,T(ar)])
        if sgn<0: c,y=T(c),T(y)
        X.append(scale(eps[e],c)); Y.append(scale(eps[e],y))
    return X,Y

def units(y):
    for m,v in enumerate(y):
        if v:
            yield v, tuple(int(m==j) for j in range(9))
def holes(x,y,slots):
    # contract fixed color indices outside each word, no enumeration at unmarked positions.
    t=O
    for chosen in product(*(list(units(y[i])) for i in slots)):
        f=list(x); wt=1
        for i,(v,E) in zip(slots,chosen): wt*=v; f[i]=E
        t=add(t,scale(wt,word(f)))
    fy=[y[i] if i in slots else a for i,a in enumerate(x)]
    return t==word(fy)
chrono=hole=reversed_edges=0
for n in range(1,10):
  for direction in [-1,1]:
    for start in range(4):
      trav=[((start+k)%4,1) if direction==1 else ((start-k-1)%4,-1) for k in range(n)]
      end=(start+n*direction)%4
      x,y=lists([1,1,1,-1],trav); xx,yy=lists([1,1,1,-1],trav,True)
      for h in range(1,n+2):
        a,b=split(x,y,h); c,d=split(xx,yy,h)
        assert add(a,b)==word(y)
        assert word([G[start],a,T(G[end])])==c and word([G[start],b,T(G[end])])==d
        chrono+=1; reversed_edges+=direction<0
      for ss in (*combinations(range(n),1),*combinations(range(n),2)):
        assert holes(x,y,ss)
        hole+=1

# Strongest correlation stress: near-diagonal / fully repeated face energies of a finite law.
p=[Q(1,11),Q(3,11),Q(7,11)]; F=[(Q(0),Q(2),Q(1)),(Q(2),Q(1,4),Q(0)),(Q(1,3),Q(1),Q(1,2))]
hold=0
for h in range(1,10):
  for n0 in range(h+1):
    for n1 in range(h-n0+1):
      marks=[n0,n1,h-n0-n1]
      E=lambda a:sum(w*x for w,x in zip(p,a))
      left=E([F[0][a]**marks[0]*F[1][a]**marks[1]*F[2][a]**marks[2] for a in range(3)])**h
      right=1
      for k,j in enumerate(marks): right*=E([v**h for v in F[k]])**j
      assert left<=right
      if max(marks)==h: assert left==right
      hold+=1

# Exact inequality separating occupation tilt, apparent binomial cost, and true moment.
z=Q(1,20000); sp=Q(13669,100000); sb=Q(13668,100000)
assert 0<4-5*sb and (4-5*sb)**2<11 and sb*(1+z)<sp
bc=0
for n in range(41):
    # Guaranteed original NB tilt remains on each source coefficient independently of h.
    for h in range(n+1):
        assert sb**n*comb(n,h)*z**h<=sp**n
        bc+=1
assert 16*(z*z/64)==z*z/4
# Truncated-rate strictness holds before saturation and is not a new H3 proof.
assert Q(96,32)==3 and Q(48,10)>3
print(f'OK frozen={len(pins)} gauge_covariant_stopped_jets={chrono} reverse={reversed_edges} sparse_color_hole_tensors={hole} Holder_profiles={hold} exact_tilt_pairs={bc}')
