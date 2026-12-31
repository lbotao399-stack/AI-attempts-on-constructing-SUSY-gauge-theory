from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(853)
def va(a,b):return tuple(x+y for x,y in zip(a,b))
def vs(a,b):return tuple(x-y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def mv(A,x):return tuple(sum(a*b for a,b in zip(r,x)) for r in A)
def sumv(vs_):
    x=(F(0),F(0))
    for y in vs_:x=va(x,y)
    return x
def rv():return (F(rng.randint(-4,4),rng.randint(1,3)),F(rng.randint(-4,4),rng.randint(1,3)))
def nonzero():return F(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,3))
def site(n):return list(product(range(n),repeat=4))
def parent_fiber(n,m,L):
    fib={p:[] for p in site(m)}
    for x in site(n):
        p=tuple(((q+(L-1)//2)//L)%m for q in x);fib[p].append(x)
    assert all(len(u)==L**4 for u in fib.values())
    return fib
def run(Ls):
    mesh=[1]
    for L in Ls:mesh.append(mesh[-1]*L)
    T=len(Ls)
    roots=[site(n) for n in mesh]
    fibers=[parent_fiber(mesh[s+1],mesh[s],L) for s,L in enumerate(Ls)]
    # D_s maps scalar reading v to two-vector; P_s picks first coordinate, J_s=D_s.first
    D=[{p:(nonzero(),F(rng.randint(-5,5),rng.randint(1,3))) for p in r} for r in roots]
    M=[{p:nonzero() for p in roots[s]} for s in range(T)]
    N=[{p:rv() for p in roots[s]} for s in range(T)]
    Ts=[]
    for s in range(T):
        childmap={}
        for p,U in fibers[s].items():
            K=len(U); target=sc(M[s][p],D[s][p])
            perturb=[rv() for _ in U[:-1]]
            perturb.append(sc(-1,sumv(perturb)))
            A=[va(target,e) for e in perturb]
            assert sc(F(1,K),sumv(A))==target
            assert any(a!=target for a in A)
            for u,a in zip(U,A):
                d=D[s+1][u]; col2=rv(); col1=sc(1/d[0],vs(a,sc(d[1],col2)))
                Tu=tuple(zip(col1,col2)); assert mv(Tu,d)==a
                childmap[(p,u)]=Tu
        Ts.append(childmap)
    Q=[{} for _ in roots]; Z=[{} for _ in range(T)]
    Q[T]={u:(F(0),F(0)) for u in roots[T]}
    for s in reversed(range(T)):
        for p,U in fibers[s].items():
            a=va(sumv(mv(Ts[s][p,u],Q[s+1][u]) for u in U),N[s][p])
            z=a[0]/D[s][p][0];Z[s][p]=z
            Q[s][p]=vs(a,sc(z,D[s][p]));assert Q[s][p][0]==0
    v=[{} for _ in roots];v[0]={p:F(0) for p in roots[0]}
    for s,L in enumerate(Ls):
        for p,U in fibers[s].items():
            for u in U:
                assert u not in v[s+1]
                v[s+1][u]=(v[s][p]-Z[s][p])/(M[s][p]*L**4)
    G=[{p:va(Q[s][p],sc(v[s][p],D[s][p])) for p in roots[s]} for s in range(T+1)]
    assert all(G[0][p][0]==0 for p in roots[0])
    assert all(G[T][p]==sc(v[T][p],D[T][p]) for p in roots[T])
    for s in range(T):
        for p,U in fibers[s].items():
            assert G[s][p]==va(sumv(mv(Ts[s][p,u],G[s+1][u]) for u in U),N[s][p])
    return roots,fibers,D,M,N,Ts,Q,Z,v,G

def ms(A,B):return tuple(tuple(a-b for a,b in zip(r,t)) for r,t in zip(A,B))
checks=0
for Ls in [(3,),(5,),(3,3),(3,3)]:
    rp,fp,Dp,Mp,Np,Tp,Qp,Zp,vp,Gp=run(Ls)
    rm,fm,Dm,Mm,Nm,Tm,Qm,Zm,vm,Gm=run(Ls)
    assert rp==rm and fp==fm
    for s,L in enumerate(Ls):
        for p,U in fp[s].items():
            H=va(va(sumv(mv(Tp[s][p,u],vs(Qp[s+1][u],Qm[s+1][u])) for u in U),sumv(mv(ms(Tp[s][p,u],Tm[s][p,u]),Qm[s+1][u]) for u in U)),vs(Np[s][p],Nm[s][p]))
            Jp=Dp[s][p][0];dD=vs(Dp[s][p],Dm[s][p]);dJ=dD[0]
            R=lambda x:vs(x,sc(x[0]/Jp,Dp[s][p]))
            dz=H[0]/Jp-dJ*Zm[s][p]/Jp
            dQ=vs(R(H),R(sc(Zm[s][p],dD)))
            assert dz==Zp[s][p]-Zm[s][p]
            assert dQ==vs(Qp[s][p],Qm[s][p]) and dQ[0]==0
            dM=Mp[s][p]-Mm[s][p]
            for u in U:
                dv=(vp[s][p]-vm[s][p]-dz)/(L**4*Mp[s][p])-dM*vm[s+1][u]/Mp[s][p]
                assert dv==vp[s+1][u]-vm[s+1][u]
                dG=va(va(vs(Qp[s+1][u],Qm[s+1][u]),sc(dv,Dp[s+1][u])),sc(vm[s+1][u],vs(Dp[s+1][u],Dm[s+1][u])))
                assert dG==vs(Gp[s+1][u],Gm[s+1][u])
                checks+=1
print("PASS 4 two-start original average histories, ",checks," true child records")
