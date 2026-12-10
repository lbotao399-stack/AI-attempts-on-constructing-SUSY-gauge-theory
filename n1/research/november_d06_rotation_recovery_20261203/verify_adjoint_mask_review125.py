"""Independent finite receipts: native SO(3) duplicated Wilson hop minors and soft normalization."""
from fractions import Fraction as F
from itertools import combinations, product
from hashlib import sha1
from pathlib import Path
here=Path(__file__).resolve().parent
for p,h in [(here/'adjoint125.md','7cd74e90af6ffe2787dbb6eddd4537012fc35ff5'),
            (here.parent/'r104_research/force104_candidate.md','6d98007b3cfd44ea112a442cf7e6499e0d8dd741'),
            (here.parent/'r123_research/twist123.md','d666b77730af47d779bbf22155862f2169786fce'),
            (here.parent/'r124_research/sector124.md','465d1b69056d613d1d93ffa7b96c06067deb7ac9')]:
    b=p.read_bytes(); assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
def det(A):
    n=len(A);d=F(1)
    if not n:return d
    A=[list(row) for row in A]
    for i in range(n):
        piv=next((j for j in range(i,n) if A[j][i]),None)
        if piv is None:return 0
        if piv!=i:A[i],A[piv]=A[piv],A[i];d=-d
        u=A[i][i];d*=u
        for j in range(i+1,n):
            r=A[j][i]/u
            for l in range(i+1,n):A[j][l]-=r*A[i][l]
    return d
def certify(a,b,c):
    D=1+a*a+b*b+c*c;w,x,y,z=map(lambda u:F(u,D),[2-D,2*a,2*b,2*c]);assert w*w+x*x+y*y+z*z==1
    R=[[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
       [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
       [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]]
    M=[[R[i%3][j%3] if i//3==j//3 else F(0) for j in range(6)] for i in range(6)]
    assert det(R)==1
    def red(ii,jj):
        if len(ii)!=len(jj):return F(0)
        if len(ii) in (0,3):return F(1)
        if len(ii)==1:return R[ii[0]][jj[0]]
        x=next(k for k in range(3) if k not in ii);y=next(k for k in range(3) if k not in jj)
        return (-1)**(x+y)*R[x][y]
    cnt=0
    for k in range(7):
        for ii in combinations(range(6),k):
            for jj in combinations(range(6),k):
                actual=det([[M[i][j] for j in jj] for i in ii])
                v=F(1)
                for off in (0,3):
                    v*=red([i-off for i in ii if off<=i<off+3],[j-off for j in jj if off<=j<off+3])
                assert actual==v;cnt+=1
    return cnt
count=sum(certify(*u) for u in ((1,2,-3),(2,-3,4),(-2,-1,3),(1,4,-2)))
# Radial pin on a sharply vanishing comparator: (1-cos s)^4 Haar becomes
# 128 z^10/(1+z²)^7 dz, z=tan(s/2); no generic cancellation lost in h^11.
for m in range(1,101):
    z=F(m,211)
    co=(1-z*z)/(1+z*z);si=2*z/(1+z*z);jac=2/(1+z*z)
    assert (1-co)**4*si**2*jac==128*z**10/(1+z*z)**7
# Common spatial sheet's squared sup to B-bin cap B*b*N^3=N^4.
for N,b in ((72,3),(72,9),(288,24),(504,84)):
    assert N%b==0 and (N//b)*b*N**3==N**4
assert 24*(1-F(7,8))==3 and 3*F(1,4)-24*(1-F(63,64))==F(3,8)
print('PASS: 4 original source pins;',count,'actual duplicated SO(3) Wilson hop minors equal rank-2-in-rotation polynomials over rationals; 100 stereographic nodal powers; normalized three-bin compact sup power.')
