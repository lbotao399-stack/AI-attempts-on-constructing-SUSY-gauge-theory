from fractions import Fraction as F
from random import Random
from functools import reduce

# Exact exterior algebra, bit masks ordered by increasing generator.
def add(x,y):
    z=x.copy()
    for k,v in y.items(): z[k]=z.get(k,F(0))+v
    return {k:v for k,v in z.items() if v}
def sc(x,a): return {k:v*a for k,v in x.items() if v*a}
def mul(x,y):
    z={}
    for i,a in x.items():
        for j,b in y.items():
            if i&j: continue
            s=sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
            q=i|j; z[q]=z.get(q,F(0))+(-1)**s*a*b
    return {k:v for k,v in z.items() if v}
def c(a): return {0:F(a)} if a else {}
def sm(xs): return reduce(add,xs,{})
def ma(A,B): return [[add(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def ms(A,s): return [[sc(a,s) for a in x] for x in A]
def mt(A): return [list(x) for x in zip(*A)]
def mm(A,B):
    return [[sm(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def eye(n): return [[c(i==j) for j in range(n)] for i in range(n)]
def finite_inv(X,n):
    P=eye(len(X)); R=P
    for j in range(1,n+1):
        P=mm(P,X); R=ma(R,ms(P,(-1)**j))
    assert all(not a for row in mm(P,X) for a in row)
    return R
def trace(X): return sm(X[i][i] for i in range(len(X)))
def log1(x,n):
    y=c(1); out={}
    for k in range(1,n+1):
        y=mul(y,x); out=add(out,sc(y,F((-1)**(k+1),k)))
    return out
def trlog(X,n):
    P=eye(len(X)); out={}
    for k in range(1,n+1):
        P=mm(P,X); out=add(out,sc(trace(P),F((-1)**(k+1),2*k)))
    return out
def pf(A):
    if not A:return c(1)
    return sm(sc(mul(A[0][j],pf([[A[i][k] for k in range(1,len(A)) if k!=j] for i in range(1,len(A)) if i!=j])),(-1)**(j+1)) for j in range(1,len(A)))
def main():
    rng=Random(1473); count=0
    for n in (2,4):
      for m in (0,1,2,3):
       for _ in range(12):
        L=3; tags=L+m
        U=[ [sm({1<<r:F(rng.randrange(-2,3),3)} for r in range(tags)) for i in range(2)] for a in range(n)]
        UL=[[{k:v for k,v in z.items() if k.bit_length()<=L} for z in row] for row in U]
        UH=ma(U,ms(UL,-1))
        C=[[c(2),c(F(1,3))],[c(F(1,3)),c(1)]]
        D=mm(mm(U,C),mt(U)); DL=mm(mm(UL,C),mt(UL))
        DH=ma(ma(mm(mm(UH,C),mt(UL)),mm(mm(UL,C),mt(UH))),mm(mm(UH,C),mt(UH)))
        assert D==ma(DL,DH)
        assert D==ms(mt(D),-1)
        A=[[c((1 if i%2==0 else -1) if j==i^1 else 0) for j in range(n)] for i in range(n)]
        G=ms(A,-1)
        GL=mm(finite_inv(mm(G,DL),L),G)
        X=mm(GL,DH)
        GI=mm(finite_inv(X,m),GL)
        direct=mm(finite_inv(mm(G,D),tags),G)
        assert GI==direct
        assert mm(ma(A,D),GI)==eye(n)==mm(GI,ma(A,D))
        log=add(trlog(mm(G,DL),L),trlog(X,m))
        assert log==trlog(mm(G,D),tags)
        pfA=pf(A); assert pfA==c(1)
        assert log==log1(add(pf(ma(A,D)),c(-1)),tags)
        count+=1
    groups=0
    for _ in range(50):
        n=6; tags=4
        A=[[c((1 if i%2==0 else -1) if j==i^1 else 0) for j in range(n)] for i in range(n)]
        G=ms(A,-1)
        # light-only source-dependent skew perturbation, may connect both groups.
        DL=[[{} for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                DL[i][j]={3:F(rng.randrange(-2,3),3)}
                DL[j][i]=sc(DL[i][j],-1)
        GL=mm(finite_inv(mm(G,DL),2),G)
        Elist=[0,2,1,4]  # two disjoint groups, first and second can couple through G
        E=[[c(i==k) for k in Elist] for i in range(n)]
        DE=[[{} for j in Elist] for i in Elist]
        for g in range(2):
            a,b=2*g,2*g+1
            DE[a][b]={ (1<<g)|(1<<(g+2)):F(rng.randrange(-2,3),3)}
            DE[b][a]=sc(DE[a][b],-1)
        DH=mm(mm(E,DE),mt(E)); D=ma(DL,DH)
        GE=mm(mm(mt(E),GL),E); X=mm(GE,DE)
        Xd=[[X[i][j] if i//2==j//2 else {} for j in range(4)] for i in range(4)]
        Xo=ma(X,ms(Xd,-1))
        Binv=finite_inv(Xd,1); K=mm(Binv,Xo)
        J=mm(finite_inv(K,2),Binv)
        assert J==finite_inv(X,2)
        heavylog=add(trlog(Xd,1),trlog(K,2))
        assert heavylog==trlog(X,2)==trlog(mm(GL,DH),2)
        GI=ma(GL,ms(mm(mm(mm(mm(mm(GL,E),DE),J),mt(E)),GL),-1))
        direct=mm(finite_inv(mm(G,D),tags),G)
        assert GI==direct
        assert mm(ma(A,D),GI)==eye(n)==mm(GI,ma(A,D))
        groups+=1
    print(f"PASS: {count} exact heavy/light full exterior inverse and Pf-log cases; {groups} sparse two-group restricted Feshbach and block-log cases")
if __name__=='__main__':main()
