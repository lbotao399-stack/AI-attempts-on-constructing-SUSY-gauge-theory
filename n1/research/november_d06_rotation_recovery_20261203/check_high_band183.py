"""Exact finite transfer anchor, inclusive-cutoff and spectral layer checks."""
from fractions import Fraction as Q
from random import Random
from itertools import product

def checks():
    rng=Random(183281)
    directed=layers=windows=0
    for n,N in product((2,3,5,7),(10,13,18)):
        for case in range(8):
            l=[Q(rng.randrange(1,20),20) for i in range(n)]  # repeated eigenvalues allowed
            if case==0:l[-1]=l[0]
            A=[[Q(rng.randint(-7,7),5) for j in range(n)] for i in range(n)]
            B=[[Q(rng.randint(-7,7),5) for j in range(n)] for i in range(n)]
            denom=sum(x**N for x in l)
            L=N-4
            for matrix in (A,B):
                mean=sum(l[i]**(N-2)*matrix[i][i] for i in range(n))/denom
                for i in range(n):matrix[i][i]-=mean*l[i]**2
                assert sum(l[i]**(N-2)*matrix[i][i] for i in range(n))==0
            records=[[],[]]
            for i,k in product(range(n),repeat=2):
                side=int(l[k]>l[i]); q=min(l[i],l[k])/max(l[i],l[k])
                w=max(l[i],l[k])**L/denom
                X,Y=A[i][k],B[k][i]
                records[side].append((q,w*X*Y,w*X*X,w*Y*Y))
            for a in range(L+1):
                raw=sum(l[i]**(L-a)*l[k]**a*A[i][k]*B[k][i]/denom
                        for i,k in product(range(n),repeat=2))
                rec=sum(w*q**(L-a if side else a)
                        for side,rs in enumerate(records) for q,w,_,_ in rs)
                assert raw==rec
                directed+=1
            for rs in records:
                if len(rs)==0: continue
                qs=sorted(set(q for q,_,_,_ in rs))
                for q0 in qs:
                    fast=[(q,w,X,Y) for q,w,X,Y in rs if q<=q0]
                    assert all(q<=q0 for q,_,_,_ in fast)
                    for j in (1,2,4,7):
                        fst=sum(abs(w)*q**j for q,w,_,_ in fast)
                        ms=sorted(set(q for q,_,_,_ in fast),reverse=True)+[Q(0)]
                        lp=sum((x**j-y**j)*sum(abs(w) for q,w,_,_ in fast if q>=x)
                               for x,y in zip(ms,ms[1:]))
                        assert fst==lp
                        layers+=1
                        # Window includes equality and the real diagonal atom.
                        lo=[(q,w,X,Y) for q,w,X,Y in rs if q>=q0]
                        M=sum(abs(w) for _,w,_,_ in lo)
                        X=sum(x for _,_,x,_ in lo); Y=sum(y for _,_,_,y in lo)
                        FX=sum(x*q**j for q,_,x,_ in rs); FY=sum(y*q**j for q,_,_,y in rs)
                        assert M*M <= X*Y
                        assert q0**j*X <= FX and q0**j*Y <= FY
                        windows+=3
    print(f"PASS: {directed} exact directed trace reconstructions; {layers} inclusive spectral layer identities; {windows} exact window/reflected-square inequalities.")

if __name__=="__main__":
    checks()
