#!/usr/bin/env python3
"""Independently ordered actual fundamental SU(2) faces and AP/P adjoint rows."""
from itertools import product
from math import comb
from fractions import Fraction as Q
import sympy as s
from sympy import Rational as R

def qmul(q, r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qinv(q):
    a,b,c,d=q
    return (a,-b,-c,-d)
qx=(R(3,5),R(4,5),0,0)
qy=(R(5,13),0,R(12,13),0)
qz=(R(15,17),0,0,R(8,17))
quats=[(1,0,0,0),qx,qy,qz,qinv(qx),qmul(qx,qy),qmul(qy,qz),qmul(qz,qx)]
assert qmul(qx,qy)!=qmul(qy,qx)
for q in quats:
    assert qmul(q,qinv(q))==(1,0,0,0)
def adj(q):
    a,b,c,d=q
    return s.Matrix([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
        [2*(c*b+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
        [2*(d*b-a*c),2*(d*c+a*b),a*a-b*b-c*c+d*d]])
def ad(vec):
    b,c,d=vec
    return s.Matrix([[0,-d,c],[d,0,-b],[-c,b,0]])
def skewfund(q):
    # q=(a,b,c,d) represents a I+2(b,c,d)·T, hence
    # ad(Q-Q^-1)=ad(4 b,4 c,4 d) in T=-i sigma/2.
    return ad([4*t for t in q[1:]])
def zero(a):
    return all(x==0 for x in a)

counts={'actual matrix identities':0,'actual ordered face assertions':0,
        'rational shell assertions':0,'Taylor coefficient assertions':0}
def check(k,statement):
    assert statement
    counts[k]+=1

def fixture(ns,seams,tag):
    sites=list(product(*(range(n) for n in ns)))
    pos={x:i for i,x in enumerate(sites)}
    size=3*len(sites)
    ident=s.eye(size)
    fchk=lambda b:check('actual ordered face assertions',b)
    mchk=lambda b:check('actual matrix identities',b)

    def move(x,i,sgn):
        y=list(x)
        y[i]=(y[i]+sgn)%ns[i]
        return tuple(y)
    def link(x,i):
        a,b=x
        return quats[(tag+(i+2)*a+(2*i+3)*b+a*b)%len(quats)]
    def path(x,axes):
        out=(1,0,0,0)
        for ax in axes:
            j=abs(ax)-1
            if ax>0:
                out=qmul(out,link(x,j))
                x=move(x,j,1)
            else:
                x=move(x,j,-1)
                out=qmul(out,qinv(link(x,j)))
        return out
    def shift(j):
        out=s.MutableSparseMatrix(size,size,{})
        for x in sites:
            a,b=3*pos[x],3*pos[move(x,j,1)]
            e=-1 if seams[j] and x[j]==ns[j]-1 else 1
            out[a:a+3,b:b+3]=e*adj(link(x,j))
        mchk(out*out.T==ident)
        return s.SparseMatrix(out)
    def block(values):
        out=s.MutableSparseMatrix(size,size,{})
        for x,v in zip(sites,values,strict=True):
            a=3*pos[x]
            out[a:a+3,a:a+3]=v
        return s.SparseMatrix(out)
    shifts=[shift(0),shift(1)]
    for nu,mu in [(0,1),(1,0)]:
        K,T=shifts[nu],shifts[mu]
        i,j=nu+1,mu+1
        P=[path(x,(i,j,-i,-j)) for x in sites]
        Qm=[path(x,(-i,j,i,-j)) for x in sites]
        Om=K*T*K.T*T.T
        Ominus=K.T*T*K*T.T
        mchk(Om==block(map(adj,P)))
        mchk(Ominus==block(map(adj,Qm)))
        mchk(Ominus==K.T*Om.T*K)
        B=block((skewfund(q)-skewfund(r))/4 for q,r in zip(P,Qm))
        fblocks=[]
        for x,q,r in zip(sites,P,Qm,strict=True):
            cw=path(x,(j,-i,-j,i))
            sw=path(x,(-i,-j,i,j))
            se=path(x,(-j,i,j,-i))
            fchk(cw==qinv(r))
            qprev=P[pos[move(x,mu,-1)]]
            rprev=Qm[pos[move(x,mu,-1)]]
            t=link(move(x,mu,-1),mu)
            fchk(se==qmul(qmul(qinv(t),qprev),t))
            fchk(sw==qmul(qmul(qinv(t),qinv(rprev)),t))
            for v in (q,cw,sw,se):
                fchk(adj(v)-adj(v).T==v[0]*skewfund(v))
            fblocks.append(sum((skewfund(v) for v in (q,cw,sw,se)),s.zeros(3))/8)
        F=block(fblocks)
        mchk(F==(B+T.T*B*T)/2)
        M=ident-Om.T
        Mm=ident-Ominus.T
        L=K-ident
        S=(K-K.T)/2
        A=(S*T-T*S)*T.T
        Bzero=(M-Mm-M.T+Mm.T)/4
        mchk(A==(M*K-Mm*K.T)/2)
        mchk(Mm==K.T*M.T*K)
        mchk(M+M.T==(ident-Om)*(ident-Om.T))
        mchk(A-Bzero==((M+M.T)*L-L.T*(M+M.T)+L.T*(M.T-M)*L)/4)
        mchk(T*B*T.T+T.T*B*T-2*B==-(T.T*(T*B-B*T)-(T*B-B*T)*T.T))
        for offset in range(2):
            E=block(s.eye(3)*R((7*x[0]+(4+tag)*x[1]+offset*x[0]*x[1])%11-5,13)
                    for x in sites)
            Et=T*E*T.T
            Bf=(E*S+S*E)/2
            Y=(E*F+T*E*F*T.T)/2
            mchk(Y.T==-Y)
            mchk(Y*T==((E*F)*T+T*E*F)/2)
            mchk(Y-(E+Et)*B/2 ==
                 (E*(T.T*B*T-B)+Et*(T*B*T.T-B))/4)
            mchk(Y-(E+Et)*B/2 ==
                 (E*(T*B*T.T+T.T*B*T-2*B)+(Et-E)*(T*B*T.T-B))/4)
            mchk((Bf*T-T*Bf)*T.T ==
                 (E*A+A*Et+((E*T-T*E)*S+S*(E*T-T*E))*T.T)/2)
            mchk(Y*T-(Bf*T-T*Bf) ==
                 (Y-(E+Et)*B/2)*T+
                 (E*(B-A)+(B-A)*Et)*T/2-
                 ((E*T-T*E)*S+S*(E*T-T*E))/2)
            mchk((Y*T-(Bf*T-T*Bf)).T == -T.T*Y-(Bf*T.T-T.T*Bf))

for ns, se, seed in [((3,4),(False,True),0),((4,3),(True,False),1),
                     ((3,3),(False,False),3),((2,2),(False,True),6)]:
    fixture(ns,se,seed)

for a,b in product(range(0,24),range(1,31)):
    x=Q(a,b)
    r=x/(1+x)**2
    root=abs(1-x)/(1+x)
    schk=lambda b:check('rational shell assertions',b)
    schk(0<=4*r<=1 and 1-4*r==root**2)
    schk((1+root)/2==max(1,x)/(1+x))
    schk(r<=x and (x==0 or r<=1/x))
    for k in range(5):
        c=sum(Q(comb(2*j,j),2)*r**j for j in range(1,k+1))
        f=1/(1+x)+(1-x)*c/(1+x)
        schk(0<=f<=1)
        if x!=0:
            y=1/x
            dual=1/(1+y)+(1-y)*c/(1+y)
            schk(f+dual==1)
        if x>=1:
            schk(f<=(4*r)**k/(1+x))
        trunc=sum(Q(comb(2*j,j),2*j)*r**j for j in range(1,k+1))
        total=sum(Q(comb(2*j,j),2*j)*r**j for j in range(1,24))
        edge=sum(Q(comb(2*j,j),2*j*4**j) for j in range(k+1,24))
        schk(0<=total-trunc<=(4*r)**(k+1)*edge)
u=s.Symbol('r')
deriv=s.series(((1-4*u)**R(-1,2)-1)/(2*u),u,0,22).removeO()
for j in range(1,23):
    check('Taylor coefficient assertions',deriv.coeff(u,j-1)==R(comb(2*j,j),2))
for label,n in counts.items():
    print(f'{label}: {n}')
