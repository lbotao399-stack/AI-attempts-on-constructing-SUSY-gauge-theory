"""Outward mass jet of the exact finite leading PR81 pole model."""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ward_finite_tree_interval import iv, IDS, contractions, rational_pi, taylor_sin_cos

class Jet:
    __slots__=("x","d")
    def __init__(self,x,d=0):
        self.x=iv.mpf(x); self.d=iv.mpf(d)
    @staticmethod
    def lift(u):
        return u if isinstance(u,Jet) else Jet(u)
    def __add__(self,u):
        u=Jet.lift(u);return Jet(self.x+u.x,self.d+u.d)
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.x,-self.d)
    def __sub__(self,u):
        return self + (-Jet.lift(u))
    def __rsub__(self,u):
        return Jet.lift(u) + (-self)
    def __mul__(self,u):
        u=Jet.lift(u);return Jet(self.x*u.x,self.d*u.x+self.x*u.d)
    __rmul__=__mul__
    def __truediv__(self,u):
        u=Jet.lift(u);assert u.x.a>0 or u.x.b<0
        return Jet(self.x/u.x,(self.d*u.x-self.x*u.d)/(u.x**2))
    def __rtruediv__(self,u):
        return Jet.lift(u)/self
    def __pow__(self,p):
        assert type(p) is int and p>=0
        if p==0:return Jet(1)
        return Jet(self.x**p,p*self.x**(p-1)*self.d)
    def sqrt(self):
        assert self.x.a>0
        y=iv.sqrt(self.x);return Jet(y,self.d/(2*y))

def channel_jets(N,m,traces):
    t=N//3
    pi=rational_pi()
    halves=[taylor_sin_cos(pi*j/N) for j in range(N//2+1)]
    ws=[2*z[0] for z in halves];hs=[z[1] for z in halves]
    ss=[taylor_sin_cos(2*pi*j/N)[0] for j in range(N//2+1)]
    vals=[[Jet(0) for _ in range(6)] for _ in range(3)]
    total=0
    for jp in combinations_with_replacement(range(N//2+1),3):
        mult=6
        for label in set(jp):mult//=factorial(jp.count(label))
        mult*=2**sum(0<j<N//2 for j in jp)
        total+=mult
        if jp==(0,0,0):continue
        ww=[ws[j] for j in jp]; hh=[hs[j] for j in jp]; sx=[ss[j] for j in jp]
        dj=[z*z/2 for z in ww]; w=sum(dj)
        sb=iv.sqrt(w*(w+2)); rb=1/(1+w+sb)
        W=[iv.mpc(0,iv.sqrt(2*w))]+ww; C=[iv.sqrt(1+w/2)]+hh
        rows=[]
        for i,j in IDS:
            v=[iv.mpf(0) for _ in range(4)]
            v[j]=C[i]*C[j]*W[i]; v[i]=-C[i]*C[j]*W[j]
            rows.append(v)
        gram=[[sum(x*y for x,y in zip(v,u)) for u in rows] for v in rows]
        b=m+1+w
        cf=((m+w)**2+sum(v*v for v in sx))/(2*b)
        sf=(cf*(cf+2)).sqrt(); rf=1/(1+cf+sf)
        fa=1+rf**N; ba=3/(2*sb*(1-rb**N))
        sh=(m*m+m*(2*(1+w))+w*w+sum(v*v for v in dj))/(4*b*b*sf)
        for dti,tm in enumerate((t-1,t,t+1)):
            bn,bf=rb**tm,rb**(N-tm); fn,ff=rf**tm,rf**(N-tm)
            Y=[sh*(fn-ff)/fa,(fn+ff)/(2*b*fa)]
            Y += [(fn-ff)*c/(2*b*sf*fa) for c in sx]
            br,bi=(bn+bf)*ba,-(bn-bf)*ba
            for i,terms in enumerate(traces):
                if (dti==1)!=(i<2):continue
                vals[dti][i]+=mult*sum(Y[k]*(coef*(gram[a][bb].real*br if k<2 else gram[a][bb].imag*bi))
                                       for a,bb,k,coef in terms)
    assert total==N**3
    for dti,tm in enumerate((t-1,t,t+1)):
        p=1+m; fn,ff=p**(N-tm-1),p**(tm-1)
        Y=[(fn-ff)/(2*(p**N+1)),(fn+ff)/(2*(p**N+1))]
        for i,terms in enumerate(traces):
            if (dti==1)!=(i<2):continue
            vals[dti][i]+=sum(Y[k]*(coef*(-2 if a<3 else 1))/N
                             for a,b,k,coef in terms if k<2 and a==b)
    c1,c2=[v*N for v in vals[1][:2]]
    t1,t2,s1,s2=[(b-a)*(N*N)/2 for a,b in zip(vals[0][2:],vals[2][2:])]
    return (c1,c2,t1,t2,s1,s2), c1*t2-c2*t1, s2*t1-s1*t2

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--slices",type=int,default=1)
    args=p.parse_args(); assert args.slices>0
    iv.dps=30; tr=contractions(); n=args.slices
    for i in range(n):
        m=Jet(iv.mpf([i-n,i+1-n])/(2592*n),1)
        ch,D,H=channel_jets(42,m,tr)
        peak=max(abs(x.d).b for x in ch)
        print("mass numerators",i-n,i+1-n,"over",2592*n,flush=True)
        print("D",D.x,"H",H.x,"Cprime max",peak,flush=True)
        print("Dprime",D.d,"Hprime",H.d,"Fprime",(H/(42*D)).d,flush=True)
        assert D.x.a>iv.mpf("7957.9") and D.x.b<iv.mpf("8395.3")
        assert abs(H.x).b<iv.mpf("740.8") and abs(D.d).b<27503
        assert H.d.a>290000 and peak<2000

if __name__=="__main__": main()
