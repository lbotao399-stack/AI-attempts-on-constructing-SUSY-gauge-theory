from fractions import Fraction as Q
from itertools import product

def I(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def zeros(n,m): return [[Q(0) for j in range(m)] for i in range(n)]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(s,A): return [[s*x for x in a] for a in A]
def tr(A): return list(map(list,zip(*A)))
def mul(A,B): return [[sum((x*y for x,y in zip(a,b)),Q(0)) for b in tr(B)] for a in A]
def block(A,B,C,D): return [a+b for a,b in zip(A,B)]+[a+b for a,b in zip(C,D)]
def diag(A,B): return block(A,zeros(len(A),len(B)),zeros(len(B),len(A)),B)
J=block(zeros(2,2),I(2),sc(-1,I(2)),zeros(2,2));i4=I(4);i8=I(8)
# Work in unnormalized symmetric/antisymmetric bases U=(I,I), C=(I,-I),
# whose Gram is 2I; observer B=U^T/sqrt(2) used symbolically via 1/2.
U=I(4)+I(4); C=I(4)+sc(-1,I(4));
assert mul(tr(U),U)==sc(2,i4) and mul(tr(C),C)==sc(2,i4)
assert mul(tr(U),C)==zeros(4,4)
for n in [2,3,5,10,20,100]:
    u=Q(1,n); z=Q(1,7)*u  # q0*u physical scale only tests native D
    T1=sc(u,J);T2=sc(-2*u,J);T=diag(T1,T2)
    K1=sc(1/(2*u),add(i4,sc(-1,J)));K2=sc(1/(5*u),add(i4,sc(2,J)));K=diag(K1,K2)
    assert mul(add(sc(u,i8),T),K)==i8
    assert add(K,tr(K))==sc(2*u,mul(K,tr(K)))
    H=sc(Q(1,2),mul(mul(tr(U),K),U));assert H==sc(1/(20*u),add(sc(7,i4),sc(-1,J)))
    KC=sc(1/(5*u),add(sc(4,i4),sc(2,J)));KI=sc(Q(1,2),mul(mul(C,KC),tr(C)))
    assert mul(tr(U),KI)==zeros(4,8)
    assert mul(add(sc(u,i4),sc(-u/2,J)),KC)==i4
    r=Q(7,20)/u;s=-Q(1,20)/u; FI=r*r+s*s
    assert FI==1/(8*u*u)
    Ocomb=4*r; Fcomb=1+4*r+4*FI; q=u*u
    assert q*Ocomb==Q(7,5)*u
    assert (1-q)+q*Fcomb==1+Q(7,5)*u+Q(1,2)
    cell=KI[0][2]/2 # B row factors each 1/sqrt2
    assert abs(cell)==1/(10*u)
    assert q*FI*abs(cell)==1/(80*u)
    # physical Cayley D on each packet, exact half-GW and chirality
    ds=[]
    for t in (z,-2*z):
       ds.append(sc(1/(1+t*t),add(sc(t*t,i4),sc(t,J))))
    D=diag(*ds);G=diag(diag(I(2),sc(-1,I(2))),diag(I(2),sc(-1,I(2))))
    assert sc(Q(1,2),add(D,tr(D)))==mul(tr(D),D)
    assert mul(mul(G,D),G)==tr(D)
    print('PASS',n,'expected odd',q*Ocomb,'weighted opposite cell',q*FI*abs(cell))
