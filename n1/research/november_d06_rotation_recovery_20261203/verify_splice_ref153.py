"""Independent rational normalized/gated covariance checks. No native rate is simulated."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys
D=Path(sys.argv[1])
for name,h in {
    "replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
    "smeared_transmission_referee152.md":"ac46579771a295793188ec3d834a920f7d89fb13",
}.items():
    b=(D/name).read_bytes();assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h

def odds(a,b):return F(a-b,a+b) if a+b else 0
out=[]
Kl=[[11,2],[1,9]]
Kr=[[9,1],[3,7]]
for w in [[[3,7],[2,9]], [[4,0],[3,2]], [[1,1],[1,1]]]:
    paths=[]
    for x,p,q,y in product(range(2),repeat=4):
        wt=Kl[x][p]*w[p][q]*Kr[q][y]*(x+1)*(y+2)
        paths.append((x,p,q,y,wt))
    Z=sum(z[-1] for z in paths); paths=[(*z[:-1],F(z[-1],Z)) for z in paths]
    raw=sum((x*y*wt for x,p,q,y,wt in paths),F(0))-sum(x*wt for x,p,q,y,wt in paths)*sum(y*wt for x,p,q,y,wt in paths)
    st=su=sraw=sgated=old=new=0
    dead=opp=unequal=0
    for (x,p,q,y,ma),(X,P,Q,Y,mb) in product(paths,repeat=2):
        if ma*mb==0:continue
        wd=(x-X)*(y-Y)*ma*mb/2
        A,B=Kl[x][p]*Kl[X][P],Kl[x][P]*Kl[X][p]
        C,E=Kr[q][y]*Kr[Q][Y],Kr[q][Y]*Kr[Q][y]
        L=odds(A,B)*odds(C,E); d=w[p][q]*w[P][Q]*(A+B)*(C+E)
        def prop(p,q,P,Q):return F(1+(p==q)+(P==Q),4)
        s0=prop(p,q,P,Q); s1=prop(P,q,p,Q)
        for select,r in enumerate([1-s0,s0]):
            if r==0:continue
            if select:
                dp=w[P][q]*w[p][Q]*(A+B)*(C+E)
                Lp=odds(B,A)*odds(C,E)
                assert Lp==-L
                rp=s1
                unequal+=int(s0!=s1)
            else: dp,Lp,rp=d,L,r
            d0,d1=d*r,dp*rp
            U=(d0*L+d1*Lp)/(d0+d1) if d0+d1 else F(0)
            if select:assert U==L*odds(d0,d1)
            dead+=int(d1==0); opp+=int(L*Lp<0 and d0*d1>0)
            st+=wd*r*L; su+=wd*r*U
            gate=abs(L)>=F(1,2) and abs(Lp)>=F(1,2) and abs(U)<=F(3,4)
            sraw+=wd*r*gate; sgated+=wd*r*U*gate
            old+=ma*mb*r*abs(L);new+=ma*mb*r*abs(U)
    assert st==raw==su and sraw==sgated and new<=old
    # Fixed retained state under actual orbit-symmetrized measure, not raw matching.
    Kb=[[sum(Kl[x][p]*w[p][q]*Kr[q][y] for p,q in product(range(2),repeat=2)) for y in range(2)] for x in range(2)]
    for x,X,y,Y in product(range(2),repeat=4):
        normal=sL=sU=sabs=sabsU=0
        for p,q,P,Q in product(range(2),repeat=4):
            A,B=Kl[x][p]*Kl[X][P],Kl[x][P]*Kl[X][p]
            C,E=Kr[q][y]*Kr[Q][Y],Kr[q][Y]*Kr[Q][y]
            l=odds(A,B)*odds(C,E)
            d=w[p][q]*w[P][Q]*(A+B)*(C+E)
            dp=w[P][q]*w[p][Q]*(A+B)*(C+E)
            for select,r in enumerate([1-prop(p,q,P,Q),prop(p,q,P,Q)]):
                d0=d*r
                d1=dp*prop(P,q,p,Q) if select else d0
                if not d0:continue
                u=l*odds(d0,d1) if select else l
                normal+=d0;sL+=d0*l;sU+=d0*u;sabs+=d0*abs(l);sabsU+=d0*abs(u)
        PB,QB=Kb[x][y]*Kb[X][Y],Kb[x][Y]*Kb[X][y]
        assert normal==2*(PB+QB) and sL==sU==2*(PB-QB) and abs(sU)<=sabsU<=sabs
    out.append((dead,opp,unequal,old-new))
assert any(d for d,*_ in out) and any(o and u and gain>0 for _,o,u,gain in out)
print("2 source pins; 3 normalized asymmetric/zero-gate fixtures: exact old/new signed covariance, old-strong restricted equality, unsigned monotonicity, forced splice reversal nonuniform forward/reverse proposals and 48 fixed-retained exact convolved Kbar/Jensen checks passed")
