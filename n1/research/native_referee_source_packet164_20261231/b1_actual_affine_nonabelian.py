from fractions import Fraction as Q
from itertools import permutations, product
from random import Random
zero=(Q(0),)*3
z4=(Q(0),)*4
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def sc(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def br(a,b):
    x,y,z=a;u,v,w=b
    return (2*(y*w-z*v),2*(z*u-x*w),2*(x*v-y*u))
def agr(xs):return summ(xs,len(xs[0]))
def summ(xs,n=3):
    v=tuple(Q(0) for _ in range(n))
    for x in xs:v=add(v,x)
    return v
def e(i):return tuple(Q(k==i) for k in range(4))
def csum(xs):return sc(Q(1,len(xs)),summ(xs))
F=[[zero for _ in range(4)] for _ in range(4)]
F[0][1]=(Q(1),0,0);F[1][2]=(0,Q(1),0);F[2][0]=(0,0,Q(-1))
for i,j in [(0,1),(1,2),(2,0)]:F[j][i]=sc(-1,F[i][j])
def A(i,x):return sc(Q(1,2),summ([sc(x[k],F[k][i]) for k in range(4)]))
def u(r,z):return sc(Q(1,2),summ([sc(r[k]*z[l],F[k][l]) for k in range(4) for l in range(4)]))
def bch2(xs):return sc(Q(1,2),summ([br(xs[i],xs[j]) for i in range(len(xs)) for j in range(i+1,len(xs))]))
def path_lin(x,y,order):
    v=zero; cur=x
    for i in order:
        d=y[i]-cur[i]
        # affine A_i independent coordinate i, including inverse edges
        v=add(v,sc(d,A(i,cur)))
        cur=add(cur,sc(d,e(i)))
    return v
rng=Random(8121)
for t in range(40):
    x=tuple(Q(rng.randint(-3,3)) for _ in range(4));y=tuple(Q(rng.randint(-3,3)) for _ in range(4))
    assert csum([path_lin(x,y,p) for p in permutations(range(4))])==sc(Q(1,2),summ([sc(x[k]*y[l],F[k][l]) for k in range(4) for l in range(4)]))
# centered width3 samples exact sigma2
zs=[tuple(map(Q,z)) for z in product(range(-1,2),repeat=4)]
sig2=sum(z[0]**2 for z in zs)/len(zs);L=Q(3); i=0;j=1
def conn_comm(r,i):
    vals=[]
    for z in zs:
        U=u(r,z);V=u(add(r,sc(L,e(i))),z)
        p=sc(L,A(i,add(r,z)))
        vals.append(bch2([U,p,sc(-1,V)]))
    return csum(vals)
def predicted_comm(r,i):
    return sc(3*L*sig2/8,summ([sc(r[k],br(F[k][l],F[l][i])) for k in range(4) for l in range(4)]))
for t in range(8):
    r=tuple(Q(rng.randint(-3,3)) for _ in range(4))
    for i_ in range(4):assert conn_comm(r,i_)==predicted_comm(r,i_)
c2=sub(add(conn_comm(sc(L,e(i)),j),conn_comm(z4,i)),add(conn_comm(sc(L,e(j)),i),conn_comm(z4,j)))
tri=summ([br(F[i][k],F[k][j]) for k in range(4)])
assert c2==sc(3*L**2*sig2/4,tri)
# physical fine plaquette second coefficient; scalar projection actual r^2 cubic
f2=[]
for z in zs:
    for s,t in product(range(int(L)),repeat=2):
        x=add(add(z,sc(s,e(i))),sc(t,e(j)))
        aa=A(i,x);bb=A(j,add(x,e(i)));cc=sc(-1,A(i,add(x,e(j))));dd=sc(-1,A(j,x))
        f2.append(dot(F[i][j],bch2([aa,bb,cc,dd])))
fine=sum(f2)/len(f2)
assert fine==-sig2/4*dot(F[i][j],tri)
coarse=dot(F[i][j],sc(1/L**2,c2))
assert coarse==3*sig2/4*dot(F[i][j],tri)
assert coarse-fine==sig2*dot(F[i][j],tri)>0
print("PASS exact affine nonabelian connector cubic energy obstruction",sig2,tri,fine,coarse,2*(coarse-fine))
# Actual J=4 convolution of centered L=3 box has product 1D weights,
# finite exact degree-2 cubature using signed axes and center:
from collections import Counter
w=Counter({0:1})
for _ in range(4):
    new=Counter()
    for x,c in w.items():
        for y in [-1,0,1]:new[x+y]+=c
    w=new
var=Q(sum(x*x*c for x,c in w.items()),sum(w.values()))
assert var==Q(8,3)
nodes=[(z4,1-var/Q(4))]
for axis in range(4):
    for sign in [-1,1]:nodes.append((sc(4*sign,e(axis)),var/32))
assert sum(c for z,c in nodes)==1
assert all(sum(c*z[k] for z,c in nodes)==0 for k in range(4))
assert all(sum(c*z[k]*z[l] for z,c in nodes)==var*(k==l) for k in range(4) for l in range(4))
def actual_conn_comm(r,i):
    vals=[]
    for z,c in nodes:
        U=u(r,z);V=u(add(r,sc(L,e(i))),z);p=sc(L,A(i,add(r,z)))
        vals.append(sc(c,bch2([U,p,sc(-1,V)])))
    return summ(vals)
cv=sub(add(actual_conn_comm(sc(L,e(i)),j),actual_conn_comm(z4,i)),add(actual_conn_comm(sc(L,e(j)),i),actual_conn_comm(z4,j)))
assert cv==sc(3*L**2*var/4,tri)
fine2=0
for z,c in nodes:
    for s,t in product(range(int(L)),repeat=2):
        x=add(add(z,sc(s,e(i))),sc(t,e(j)))
        aa=A(i,x);bb=A(j,add(x,e(i)));cc=sc(-1,A(i,add(x,e(j))));dd=sc(-1,A(j,x))
        fine2+=c*dot(F[i][j],bch2([aa,bb,cc,dd]))/L**2
assert fine2==-var/4*dot(F[i][j],tri)
coarse2=dot(F[i][j],sc(1/L**2,cv))
assert coarse2-fine2==var*dot(F[i][j],tri)>0
print("PASS actual B_3^4 degree2 exact moments",var,fine2,coarse2,2*(coarse2-fine2))
