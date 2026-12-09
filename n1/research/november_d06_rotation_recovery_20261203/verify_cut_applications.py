#!/usr/bin/env python3
"""R98, independent finite rational checks for cut applications, stdlib only.
Checks scalar constants, exponents, exact finite traces, never physical decay.
"""
from fractions import Fraction as Q
from itertools import product

def mm(A,B):
    bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def minus(A,B): return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def transpose(A): return list(map(list,zip(*A)))
def diag(v): return [[a if i==j else Q(0) for j in range(len(v))] for i,a in enumerate(v)]
def chain(*mat):
    A=mat[0]
    for B in mat[1:]: A=mm(A,B)
    return A
def mpow(A,n):
    R=diag([Q(1)]*len(A))
    while n:
        if n%2: R=mm(R,A)
        n//=2
        if n: A=mm(A,A)
    return R

def DD():
    n0=0;n1=0
    for r,a,z0,N in product(map(Q,('1/1000000','1/101','1/5','1/2','5/8','19/20','255/256','1')),
                            map(Q,('1/32','1/3','1')), map(Q,('2/3','1','4')), (4,12,20)):
        s=(1-r)**2/r
        ds=[s+a*a*k*z0 for k in range(1,4)]
        h=a*a*(1-r**N)*(1+r)*(1-r)/(r*ds[0]*ds[1]*ds[2])
        assert h/r==a*a*r*(1-r**N)*(1-r*r)/((r*ds[0])*(r*ds[1])*(r*ds[2]))
        if r<=Q(1,2):
            assert r*s>=Q(1,4) and 0<=h/r<=64*a*a*r;n0+=1
        if r>=Q(1,2):
            assert 0<=h/r<=4/(a**4*z0**3);n1+=1
    return n0,n1

def radial():
    count=0
    # t=(1-y/beta). Direct second action L(L exp(beta*t)).
    for beta,z in product(map(Q,('1/3','1','5/3','7','32')),range(41)):
        t=Q(z-20,20); y=beta*(1-t);b=1/beta
        P=3*beta*t/4-beta*beta*(1-t*t)/4
        D=3*beta/4+beta**2*t/2; D2=beta**2/2
        second=(3*t*(D+beta*P)-(1-t*t)*(D2+2*beta*D+beta**2*P))/(4*beta**2)
        assert 16*second==(15-20*y+4*y*y+b*(9-46*y+30*y*y-4*y**3)
                      +b*b*(y**4-10*y**3+23*y*y-9*y))
        count+=1
    return count

def two_cuts():
    ct=0;ct2=0;ct3=0;ct4=0;epar=[0,0]
    for v,q in product(([Q(2),Q(1),Q(-2)],[Q(3),Q(-1),Q(4)]),
                       ([Q(4,5),Q(3,5),Q(1,5)],[Q(2,5),Q(2,5),Q(7,8)])):
        I=diag([Q(1)]*3)
        P=minus(I,[[x*y/sum(i*i for i in v) for y in v] for x in v])
        X=diag(q); assert mm(P,X)!=mm(X,P)
        A=[[Q(2),Q(-1,3),Q(-5,6)],[Q(1,2),Q(3,5),Q(-1,4)],[Q(-3,4),Q(1),Q(-3,7)]]
        PAP=chain(P,A,P); D=minus(A,PAP); At=transpose(A); Pt=transpose(PAP)
        for N in (4,8,12):
            T=mpow(X,N-2)
            hserr=tr(chain(D,T,transpose(D)))
            assert hserr==sum(q[i]**(N-2)*D[j][i]**2 for i,j in product(range(3),repeat=2))
            assert hserr==tr(chain(A,T,At))-tr(chain(PAP,T,At))-tr(chain(A,T,Pt))+tr(chain(PAP,T,Pt))
            Z=tr(mpow(X,N))
            for i,j in product(range(3),repeat=2):
                pi=q[i]**N/Z;r=q[j]/q[i]
                assert pi*r*D[j][i]**2/(q[i]*q[j])==q[i]**(N-2)*D[j][i]**2/Z
                ct+=1
            V=chain(P,X,P); deficit=Z-tr(mpow(V,N)); inv=tr(chain(minus(I,P),mpow(X,N)))
            assert 0<=deficit<=N*inv;ct2+=1
            for L in range(1,N//2+1):
                M=N//2-L
                for t in range(L,N-L+1):
                    s=t-L;u=s//2;w=(s+1)//2
                    assert 0<=u<=w<=M and u+w==s and 2*M-s==N-L-t
                    epar[s%2]+=1
                    U=chain(mpow(X,u),A,mpow(X,M-u)); W=chain(mpow(X,w),A,mpow(X,M-w))
                    for j,i in product(range(3),repeat=2):
                        exact=A[j][i]**2*q[j]**s*q[i]**(2*M-s)
                        assert U[j][i]*W[j][i]==exact
                        if q[j]<=q[i]:
                            assert exact==(A[j][i]*q[i]**M)**2*(q[j]/q[i])**s
                        else:
                            assert exact==(A[j][i]*q[j]**M)**2*(q[i]/q[j])**(2*M-s)
                        ct3+=1
    for x,a,n in product(
          (Q(0),Q(1,8),Q(3,5),Q(1),Q(2)),(Q(0),Q(2,9),Q(1,2),Q(1),Q(3)),range(1,17)):
        assert x**n>=a**n+n*a**(n-1)*(x-a);ct4+=1
    return ct,ct2,ct3,ct4,epar
if __name__=='__main__':
    lo,hi=DD(); nu=radial();u,v,w,g,par=two_cuts()
    print(f'PASS: {lo}/{hi} small/large exact DD bounds; {nu} independent radial T2 values; '
          f'{u} marked-numerator pair identities and {v} four-term trace/Galerkin checks; '
          f'{w} oriented slab weight pairs ({par[0]}/{par[1]} even/odd placements); {g} power tangents.')
