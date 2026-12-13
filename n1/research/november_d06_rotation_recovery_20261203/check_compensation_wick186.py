"""Exact leading correction and a compact-curl actual-reader witness."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from collections import defaultdict
from random import Random
from functools import lru_cache

zero=(0,0,0)
o=(0,0,0,0)
def step(x,i,s=1):return tuple(q+s*(k==i) for k,q in enumerate(x))
def p_sign(p):return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))
def av(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(c,a):return tuple(c*x for x in a)
def cross(a,b):return tuple(a[(k+1)%3]*b[(k+2)%3]-a[(k+2)%3]*b[(k+1)%3] for k in range(3))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def vs(xs):
    a=zero
    for x in xs:a=av(a,x)
    return a

def trips(x,i,j,k):
    return ((x,i,j),(step(x,j),i,k),(x,j,k)),((step(x,i),j,k),(x,i,k),(step(x,k),i,j))
def face_edges(f):
    x,i,j=f
    return [(x,i,1),(step(x,i),j,1),(step(x,j),i,-1),(x,j,-1)]
def incidence(e,f):
    return sum(s for x,k,s in face_edges(f) if (x,k)==e)
def val(X,f):
    x,i,j=f
    if i<j:return X.get(f,zero)
    return mul(-1,X.get((x,j,i),zero))
def curl(v):
    where=set()
    for x,i in v:
        for j in range(4):
            if j==i:continue
            p,q=sorted((i,j))
            where.update(((x,p,q),(step(x,j,-1),p,q)))
    out={}
    for f in where:
        x=vs(mul(s,v.get((y,i),zero)) for y,i,s in face_edges(f))
        if x!=zero:out[f]=x
    return out
def quad_cube(X,e,x,i,j,k):
    faces,other=trips(x,i,j,k)
    a,b,c=map(lambda f:val(X,f),faces); d,h,f=map(lambda f:val(X,f),other)
    Z=vs((a,mul(-1,c),d,mul(-1,f)))
    def pair_ins(fs):
        return vs(vs((mul(incidence(e,fs[r]),val(X,fs[s])),
                      mul(-incidence(e,fs[s]),val(X,fs[r]))))
                  for r,s in combinations(range(3),2))
    L=av(pair_ins(faces),mul(-1,pair_ins(other)))
    # raw minus sym, with B^G=X/4 and physical -2Tr=4 dot.
    return -dot(Z,L)/Q(6)
def divergence(X,e,nu):
    x,mu=e
    assert nu!=mu
    def d2(y):
        return sum(p_sign((i,nu,mu))*(quad_cube(X,e,step(y,i,-1),*sorted((i,nu,mu)))-
                                      quad_cube(X,e,y,*sorted((i,nu,mu))))
                   for i in range(4) if i not in (nu,mu))
    def C(y):return d2(y)+d2(step(y,nu,-1))
    return -Q(1,2)*(2*C(x)-C(step(x,mu))-C(step(x,mu,-1)))
def weight(X):
    return sum(dot(u,u) for u in X.values())

qi=(1,0,0,0)
qz=(0,0,0,0)
Ja={(0,0):qi}
def hm(a,b):
    p,x,y,z=a; q,u,v,w=b
    return (p*q-x*u-y*v-z*w,p*u+q*x+y*w-z*v,
        p*v+q*y+z*u-x*w,p*w+q*z+x*v-y*u)
def Jj(*aa):
    r={}
    for a in aa:
        for k,x in a.items():r[k]=av(r.get(k,qz),x)
    return {k:x for k,x in r.items() if x!=qz}
def Js(c,a):return {k:mul(c,x) for k,x in a.items() if c}
def Jb(a):return {k:(x[0],-x[1],-x[2],-x[3]) for k,x in a.items()}
def Jm(a,b):
    r={}
    for (t,s),x in a.items():
        for (u,v),y in b.items():
            if t+u<=2 and s+v<=1:
                k=(t+u,s+v)
                r[k]=av(r.get(k,qz),hm(x,y))
    return {k:x for k,x in r.items() if x!=qz}
def Jbr(a,b):return Jj(Jm(a,b),Js(-1,Jm(b,a)))

def actual_dual_row(v,marked,nu,axis):
    """Taylor t and true left-Haar s in the original six exact cube circuits."""
    Ta=tuple(Q(k==axis,2) for k in range(3))
    def U(x,i):
        h=v.get((x,i),zero)
        j=Jj(Ja,{(1,0):(0,*h),(2,0):mul(-Q(dot(h,h),2),qi)})
        if (x,i)==marked:return Jm(Jj(Ja,{(0,1):(0,*Ta)}),j)
        return j
    def path(x,directions):
        q=Ja
        for i,sg in directions:
            if sg==1:
                q=Jm(q,U(x,i));x=step(x,i)
            else:
                x=step(x,i,-1);q=Jm(q,Jb(U(x,i)))
        return q
    def T(x,i,sg,F):
        y=step(x,i,sg);p=U(x,i) if sg==1 else Jb(U(y,i))
        return Jm(Jm(p,F(y)),Jb(p))
    @lru_cache(None)
    def B(x,i,j):
        q=path(x,((i,+1),(j,+1),(i,-1),(j,-1)))
        return Js(Q(1,8),Jj(q,Js(-1,Jb(q))))
    def triples(x,i,j,k):
        return (B(x,i,j),T(x,j,+1,lambda y:B(y,i,k)),B(x,j,k)),(
            T(x,i,+1,lambda y:B(y,j,k)),B(x,i,k),T(x,k,+1,lambda y:B(y,i,j)))
    @lru_cache(None)
    def Eraw(x,i,j,k):
        a,b=triples(x,i,j,k)
        return Js(2,Jj(*(Jj(Jbr(a[r],a[s]),Js(-1,Jbr(b[r],b[s])))
                          for r,s in combinations(range(3),2))))
    def EDelta(x,i,j,k):
        p=tuple(sorted((i,j,k))); eps=p_sign((i,j,k))
        sym=Js(Q(1,6),Jj(*(Js(p_sign(q),Eraw(x,*q)) for q in permutations(p))))
        delta=Jj(Eraw(x,*p),Js(-1,sym))
        a,b=triples(x,*p)
        Z=Jj(a[0],Js(-1,a[2]),b[0],Js(-1,b[2]))
        E=Jj(*b,*(Js(-1,g) for g in a))
        assert delta==Js(-Q(2,3),Jbr(Z,E))
        return Js(eps,delta)
    x,mu=marked
    def d2(y):
        return Jj(*(Jj(T(y,i,-1,lambda z:EDelta(z,i,nu,mu)),Js(-1,EDelta(y,i,nu,mu)))
                    for i in range(4) if i not in (nu,mu)))
    def C(y):return Jj(d2(y),T(y,nu,-1,d2))
    V=Js(-Q(1,2),Jj(Js(2,C(x)),Js(-1,T(x,mu,-1,C)),Js(-1,T(x,mu,+1,C))))
    assert V.get((0,1),qz)==qz and V.get((1,1),qz)==qz
    return 2*V.get((2,1),qz)[axis+1]

def verify():
    a=(1,0,0); e=(o,0);nu=1;y=(0,-1,-1,0)
    X=curl({(y,1):a})
    assert weight(X)==6 and len(X)==6
    for f in X:
        assert any(z==y and j==1 for z,j,_ in face_edges(f))
        assert not any((z,j)==e for z,j,_ in face_edges(f))
    assert divergence(X,e,nu)==-Q(2,3)
    assert 3072*weight(X)*divergence(X,e,nu)==-12288
    tests=[({(y,1):a},e,nu),
           ({((0,-1,0,0),1):a},e,nu),
           ({((1,0,0,0),1):a},e,nu),
           ({(o,2):a},e,nu),
           ({(o,0):(1,0,0),(o,1):(0,1,0),(o,2):(0,0,1)},e,nu),
           ({(y,1):(2,-1,1),(o,2):(1,0,1),((0,0,0,-1),3):(-1,1,0)},(o,2),3)]
    for v,e,nu in tests:
        assert sum(actual_dual_row(v,e,nu,a) for a in range(3))==divergence(curl(v),e,nu)
    print(f"PASS: six exact curl faces avoid the active link; {3*len(tests)} actual quaternion dual-row circuits agree with rooted divergence. D(u)=-2/3, ||u||²=6, signed Wick coefficient=-12288.")

if __name__=="__main__":verify()
