"""Exact finite diagnostics of R129 (standard library, not a continuum proof)."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from math import prod
from random import Random

here = Path(__file__).resolve().parent
pins = {'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
        'coarse_clusters_candidate.md':('r107_research','f9f8b063a1907f69d3bbea3a09e2e775f8b64194'),
        'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
        'soft_overlap128.md':('r128_research','c62e85ce2430048b0a5d22850f8b41f80c07ce22'),
        'soft_overlap_review128.md':('r128_research','5e4abbf74053b87d6d2c0f4a9980f359fa0171a7')}
for fname,(folder,h) in pins.items():
    files=[here/fname,here.parent/folder/fname,here.parent/'r128_leads'/'flat_replay'/fname]
    assert any(p.is_file() and (lambda b:sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h)(p.read_bytes()) for p in files),fname
# Actual rational weak SU(2) links: all use denominator 101; max quaternion angle
# <.2, hence the exact gates below can be checked directly with integer numerators.
def qm(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y, w*Y-x*Z+y*W+z*X, w*Z+x*Y-y*X+z*W)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
Qpool=[(101,0,0,0)]+[tuple([99]+[20*sg*(ax==h) for h in range(3)]) for ax in range(3) for sg in (1,-1)]
@lru_cache(None)
def adj(a): # nine numerators with denominator 101^2, columns by conjugating i,j,k
    return tuple(qm(qm(a,(0,int(j==0),int(j==1),int(j==2))),qi(a))[1+i] for i in range(3) for j in range(3))
assert qm(Qpool[1],Qpool[3])!=qm(Qpool[3],Qpool[1])
# Euclidean gamma fibers over the Gaussian integers modulo 257 (i=16), enough
# to check every exact integer spin identity here (individual entries have size <8).
p=257; ii=16
def mat(t):return tuple(tuple(x%p for x in row) for row in t)
def kron(A,B):return mat([[A[i][j]*B[k][l] for j in range(len(A)) for l in range(len(B))] for i in range(len(A)) for k in range(len(B))])
@lru_cache(None)
def mm(a,b):return mat([[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a])
@lru_cache(None)
def scale(a,c):return mat([[x*c for x in row] for row in a])
one=mat(((1,0),(0,1)));X=mat(((0,1),(1,0)));Y=mat(((0,-ii),(ii,0)));Z=mat(((1,0),(0,-1)))
I=kron(one,one); gam=[kron(X,one),kron(Y,one),kron(Z,X),kron(Z,Y)]
g5=mm(mm(mm(gam[0],gam[1]),gam[2]),gam[3]);S=scale(mm(g5,gam[0]),ii)
assert mm(S,S)==I
for mu,g in enumerate(gam):
    assert mm(S,mm(g,S))==scale(g,(-1 if mu==0 else 1))
@lru_cache(None)
def hop(mu,sg): return mat([[I[i][j]-sg*gam[mu][i][j] for j in range(4)] for i in range(4)])
n=12;c=1-n//2;pts=list(product(range(n),repeat=4));rng=Random(100129)
links={(x,i):rng.choice(Qpool) for x in pts for i in range(4)}
def shift(x,i,d):return tuple(((h+d)%n if j==i else h) for j,h in enumerate(x))
def refl(x):return ((c-x[0])%n,)+x[1:]
def rs(x):return 1 if ((c-x[0])//n)%2==0 else -1
def ap(x,i,d):return -1 if not(0<=x[i]+d<n) else 1
def edge(L,x,i,d):return L[(x,i)] if d==1 else qi(L[(shift(x,i,-1),i)])
left={x for x in pts if x[0] in (n-1,0,1) and all(1<=a<=3 for a in x[1:])}
right={refl(x) for x in left};assert left.isdisjoint(right)
inside=left|right
def area_near(x):return x in inside and any(shift(x,i,d) not in inside for i in range(4) for d in [1,-1])
boundary={x for x in pts if area_near(x)}
def perm(x):return refl(x) if x in inside else x
def internal(x,y):return (x in left and y in left) or (x in right and y in right)
L2=links.copy()
for x in inside:
    for i in range(4):
        if internal(x,shift(x,i,1)):L2[x,i]=edge(links,refl(x),i,-1 if i==0 else 1)
# Matrix equality of J D J* and D' except boundary-incidence terms, interior AP
# seam lies in an exchanged box and is carried to a nonsingular local spin frame.
same=cross=ap_inside=0
for x in pts:
    for i in range(4):
        for d in [1,-1]:
            y=shift(x,i,d);xx=perm(x);yy=perm(y)
            if (x in inside)!=(y in inside):
                assert x in boundary or y in boundary
                assert xx in boundary or yy in boundary
                cross+=1;continue
            moved=x in inside; dd=(-d if moved and i==0 else d)
            assert yy==shift(xx,i,dd)
            bone=hop(i,d); oldsign=ap(x,i,d)
            if moved:
                bone=mm(S,mm(bone,S)); oldsign*=rs(x)*rs(y)
            assert scale(bone,oldsign)==scale(hop(i,dd),ap(xx,i,dd))
            assert adj(edge(links,x,i,d))==adj(edge(L2,xx,i,dd))
            same+=1;ap_inside+=int(moved and ap(x,i,d)!=ap(xx,i,dd))
assert cross and ap_inside and len(boundary)==2*(3**4-1)
def face(L,x,i,j):
    return qm(qm(L[x,i],L[shift(x,i,1),j]),qm(qi(L[shift(x,j,1),i]),qi(L[x,j])))[0]
old_global=new_global=delta_boundary=0;face_cross=face_int=0
for x in pts:
    for i in range(4):
        for j in range(i+1,4):
            quad=(x,shift(x,i,1),shift(x,j,1),shift(shift(x,i,1),j,1))
            old=face(links,x,i,j);new=face(L2,x,i,j)
            assert old>0 and new>0
            old_global+=old;new_global+=new
            if all(v in left for v in quad) or all(v in right for v in quad):
                anchor=refl(x)
                if i==0:anchor=shift(anchor,0,-1)
                assert new==face(links,anchor,i,j);face_int+=1
            elif any(v in inside for v in quad):
                assert any(v in boundary for v in quad)
                delta_boundary+=new-old;face_cross+=1
            else:assert new==old
assert delta_boundary==new_global-old_global and delta_boundary!=0
# Exact noncommuting rank-edited positive Gram traces for L_d, not a simulation.
def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def transp(A):return list(map(list,zip(*A)))
def rank(A):
    A=[list(map(F,r)) for r in A];row=0
    for col in range(len(A[0])):
        pivot=next((i for i in range(row,len(A)) if A[i][col]),None)
        if pivot is None:continue
        A[row],A[pivot]=A[pivot],A[row]
        for i in range(row+1,len(A)):
            b=A[i][col]/A[row][col]
            A[i]=[x-b*y for x,y in zip(A[i],A[row])]
        row+=1
        if row==len(A):break
    return row
def dtrace(A,B2,d):
    n=len(A);u=[[F(i==j)-F(A[i][j],B2) for j in range(n)] for i in range(n)]
    powU=u;ans=F(0)
    for h in range(1,d+1):
        ans-=sum(powU[i][i] for i in range(n))/h
        powU=mul(powU,u)
    return ans
tracecases=0
for t in range(27):
    dim=4;D=[[rng.randrange(-2,3) for _ in range(dim)] for _ in range(dim)]
    D2=[r.copy() for r in D];D2[t%4]=[rng.randrange(-2,3) for _ in range(dim)]
    A=mul(transp(D),D);B=mul(transp(D2),D2)
    E=[[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
    rk=rank(E); assert rk<=2
    if rk==0:continue
    BB=1+max(sum(sum(k*k for k in r) for r in z) for z in [D,D2])
    for d in (2,5,8):
        assert abs(dtrace(A,BB,d)-dtrace(B,BB,d))<=rk*sum(F(1,i) for i in range(1,d+1))
        tracecases+=1
# Conditional product sign redraw under multiple exteriors, including degenerate
# gates, genuinely nonlinear score, and scalar conditional observation loss.
bits=list(product((0,1),repeat=4));ob=range(3)
w={};sco={};conds={}
for o in ob:
    den=[(2+o,3),(0 if o==0 else 3,1+o),(5,1),(1,2)]
    for z in bits:
        w[o,z]=prod(den[k][b] for k,b in enumerate(z))
        sco[o,z]=1+z[0]*(1+3*z[2])-2*z[3]+(o-2)*z[1]
    norm=sum(w[o,z] for z in bits)
    conds[o]={z:F(w[o,z],norm) for z in bits}
mean=sum(w[o,z]*sco[o,z] for o in ob for z in bits)/F(sum(w.values()))
e=sum(w[o,z]*(sco[o,z]-mean)**2 for o in ob for z in bits)
delta=0;flips=0;var=0;clipped=0
for o in ob:
    P=conds[o];mean_o=sum(P[z]*sco[o,z] for z in bits)
    for z in bits:
        v=sco[o,z];var+=w[o,z]*(v-mean_o)**2
        for zz in bits:
            d=(v-sco[o,zz])**2;wt=w[o,z]*P[zz]
            delta+=wt*d;clipped+=wt*min(v*v,d);flips+=wt*(z!=zz)
assert delta==2*var and 0<var<e and clipped<=delta and flips>0
print(f'PASS {len(pins)} source pins; {same} actual directed noncommuting SU2/adjoint Wilson spin-block conjugations incl {ap_inside} AP-frame crossings and {cross} boundary-only hops; {face_int} internal Wilson face permutations, {face_cross} shell incidences and exact global action difference; {tracecases} rational monotone Gram trace edits; conditional biased many-box redraw/innovation including hard-zero gates.')
