"""Exact noncommuting rational SU(2) local E14 gauge decomposition."""
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
N=3;D=range(4);sites=list(product(range(N),repeat=4));rng=Random(98128)
Q=lambda *v:tuple(F(x) for x in v);one=Q(1,0,0,0);zero=Q(0,0,0,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(t,a):return tuple(t*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def mul(a,b):
    w,x,y,z=a;v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def iv(a):return(a[0],-a[1],-a[2],-a[3])
def adj(a,b):return mul(mul(a,b),iv(a))
def ff(a):return sc(F(1,2),sub(a,iv(a)))
def n2(a):return sum(x*x for x in a)
def dot(a,b):return 4*sum(x*y for x,y in zip(a[1:],b[1:]))
def at(x,i,n=1):
    y=list(x);y[i]=(y[i]+n)%N;return tuple(y)
pool=[one,Q('1/2','1/2','1/2','1/2'), Q('3/5','4/5',0,0),Q('3/5',0,'4/5',0),
      Q('-3/5',0,0,'4/5'), Q(0,1,0,0), Q('1/2','-1/2','1/2','-1/2')]
U={(x,r):pool[rng.randrange(len(pool))] for x in sites for r in D}
assert all(n2(u)==1 for u in U.values()) and mul(pool[1],pool[2])!=mul(pool[2],pool[1])
def path(x,steps,roster=False):
    z=one;ls=[]
    for i,s in steps:
        if s==1:e=(x,i);w=U[e];x=at(x,i)
        else:x=at(x,i,-1);e=(x,i);w=iv(U[e])
        z=mul(z,w);ls.append((e,s,w))
    return (z,ls) if roster else z
def pword(i,j):return ((i,1),(j,1),(i,-1),(j,-1))
P={(i,j):{x:path(x,pword(i,j)) if i!=j else one for x in sites} for i,j in product(D,repeat=2)}
f={(i,j):{x:ff(P[i,j][x]) for x in sites} for i,j in product(D,repeat=2)}
def T(Fld,i,s=1):
    return {x:adj(U[x,i] if s==1 else iv(U[at(x,i,-1),i]),Fld[at(x,i,s)]) for x in sites}
def mplus(a,b):return {x:add(a[x],b[x]) for x in sites}
def mm(a,b):return {x:sub(a[x],b[x]) for x in sites}
def scale(a,k):return{x:sc(k,a[x]) for x in sites}
def diff(a,i):return mm(T(a,i),a)
def avgm(a,i):return scale(mplus(a,T(a,i,-1)),F(1,2))
def nab(a,i):return scale(mm(T(a,i),T(a,i,-1)),F(1,2))
def br(a,i,s,j,t):return mm(T(T(a,j,t),i,s),T(T(a,i,s),j,t))
A={(i,j):avgm(f[i,j],i) for i,j in product(D,repeat=2)}
B={(i,j):scale(mm(f[i,j],T(f[i,j],i,-1)),F(1,2)) for i,j in product(D,repeat=2)}
FC={(i,j):avgm(A[i,j],j) for i,j in product(D,repeat=2)}
# independently actual four clover and force derivatives all oriented canonical plaquettes
force={(x,i):[F(0),F(0),F(0)] for x in sites for i in D}
gens=[Q(0,'1/2',0,0),Q(0,0,'1/2',0),Q(0,0,0,'1/2')]
cl=nc=0
for i,j in product(D,repeat=2):
    if i==j:continue
    for x in sites:
        wds=(pword(i,j),((j,1),(i,-1),(j,-1),(i,1)),((i,-1),(j,-1),(i,1),(j,1)),((j,-1),(i,1),(j,1),(i,-1)))
        F4=zero
        for w in wds:F4=add(F4,ff(path(x,w)))
        assert sc(F(1,4),F4)==FC[i,j][x];cl+=1
for i,j in combinations(D,2):
    for x in sites:
        _,ls=path(x,pword(i,j),True)
        for t,(e,s,w) in enumerate(ls):
            for a,g in enumerate(gens):
                dv=mul(g,w) if s==1 else sc(-1,mul(w,g))
                z=one
                for l,(_,_,u) in enumerate(ls):z=mul(z,dv if l==t else u)
                force[e][a]+=-4*z[0];nc+=1
for r in D:
    for x in sites:
        p=zero
        for i in D:p=add(p,B[i,r][x])
        assert force[x,r]==[-4*z for z in p[1:]]
# Genuine six holonomies, their actual path comparisons, signed Bianchi and chord bound.
Bc={};cubes=0
for k,i,j in product(D,repeat=3):
    z=mplus(diff(f[i,j],k),mplus(diff(f[j,k],i),diff(f[k,i],j)))
    Bc[k,i,j]=z
    if len({k,i,j})<3:
        assert all(v==zero for v in z.values());continue
    for x in sites:
        orders=((i,j,k),(j,i,k),(j,k,i),(k,j,i),(k,i,j),(i,k,j))
        L=[path(x,tuple((r,1) for r in o)) for o in orders]
        qs=[mul(L[s],iv(L[(s+1)%6])) for s in range(6)]
        expected=[P[i,j][x],adj(U[x,j],P[i,k][at(x,j)]),P[j,k][x],
                  adj(U[x,k],iv(P[i,j][at(x,k)])),iv(P[i,k][x]),
                  adj(U[x,i],iv(P[j,k][at(x,i)]))]
        assert qs==expected
        total=one;sf=zero
        for q in qs:total=mul(total,q);sf=add(sf,ff(q))
        assert total==one and z[x]==sc(-1,sf)
        assert n2(z[x])<=F(25,4)*sum(n2(sub(q,one)) for q in qs)**2
        cubes+=1
# Full local J and C decomposition, actual site force from original derivative.
local=0
for nu in D:
    C={x:F(0) for x in sites}; S={x:F(0) for x in sites}
    G={x:F(0) for x in sites}; grad={x:F(0) for x in sites}
    J={(mu,x):F(0) for mu in D for x in sites}
    for k,r in product(D,repeat=2):
        da=diff(A[nu,r],k)
        c=mplus(avgm(Bc[k,nu,r],nu),scale(mplus(br(f[nu,r],k,1,nu,-1),br(f[nu,k],nu,-1,r,1)),F(1,2)))
        Nr=nab(f[k,r],nu);da2=diff(A[nu,k],r)
        assert da==mplus(Nr,mplus(da2,c))
        Fk=f[k,r];BA=B[k,r];Bstar=T(BA,r,-1)
        TF=T(FC[nu,r],r);TA=T(A[nu,r],k);TB=T(BA,r)
        da3=diff(A[nu,r],r);db3=diff(BA,r);TFk=T(Fk,nu)
        for x in sites:
            C[x]+=dot(Fk[x],c[x]);S[x]+=dot(Fk[x],da[x])
            G[x]-=dot(FC[nu,r][x],add(BA[x],Bstar[x]))
            grad[x]+=dot(da3[x],db3[x])
            J[r,x]+=dot(TF[x],BA[x])-F(1,2)*dot(TB[x],da3[x])
            J[k,x]-=dot(TA[x],Fk[x])
            J[nu,x]+=F(1,4)*dot(Fk[x],TFk[x])
    for x in sites:
        # Independent source force via directed action derivative endpoint average
        Ga=F(0)
        for r in D:
            y=at(x,r,-1);Fv=FC[nu,r][x]
            raw=(Q(0,*[F(z,2) for z in force[x,r]]))
            back=(Q(0,*[F(z,2) for z in force[y,r]]))
            Ef=sc(F(-1,2),add(raw,adj(iv(U[y,r]),back)))
            Ga-=dot(Fv,Ef)
        assert G[x]==Ga
        div=sum(J[i,x]-J[i,at(x,i,-1)] for i in D)
        assert G[x]==div+(C[x]+grad[x])/2
        local+=1
print(f'PASS {cl} actual four-clover leaves, {nc} original directed Wilson link-force derivatives, {cubes} exact six genuine cube path-product and Bianchi chord guards; {local} local full E14 gauge decomposition and source-force checks.')
# Root independent cross-check of reviewer ward_vertex_review128 formula (R):
# actual finite gauge-shift endpoint, chord polynomial and local plaquette derivative.
def polyprod(factors):
    p=[one]
    for a,b in factors:
        y=[zero]*(len(p)+1)
        for j,x in enumerate(p):
            y[j]=add(y[j],mul(x,a));y[j+1]=add(y[j+1],mul(x,b))
        p=y
    return p
def productq(xs):
    z=one
    for x in xs:z=mul(z,x)
    return z
def factors(U0,ls):return [U0[e] if s==1 else iv(U0[e]) for e,s,_ in ls]
def derivative(U0,tangent,ls):
    fs=factors(U0,ls);out=F(0)
    for l,(e,s,_) in enumerate(ls):
        q=mul(tangent[e],fs[l]) if s==1 else sc(-1,mul(fs[l],tangent[e]))
        out-=4*productq(fs[:l]+[q]+fs[l+1:])[0]
    return out
chordtests=0
for nu in D:
    Up={(x,r):mul(mul(U[x,nu],U[at(x,nu),r]),iv(U[at(x,r),nu])) for x in sites for r in D}
    assert all(Up[e]==mul(P[nu,e[1]][e[0]],U[e]) for e in U)
    tangent={(x,r):A[nu,r][x] for x in sites for r in D}
    fplus={(x,r):f[nu,r][x] for x in sites for r in D}
    # each J_p(x) lives at the corresponding shifted action plaquette
    J={}
    rosters={}
    for i,j in combinations(D,2):
        for x in sites:
            _,ls=path(x,pword(i,j),True);rosters[i,j,x]=ls
            J[i,j,x]=derivative(Up,fplus,ls)
    for (i,j,x),ls in rosters.items():
        fs=factors(U,ls);fp=factors(Up,ls)
        old=productq(fs);new=productq(fp)
        assert new[0]==P[i,j][at(x,nu)][0]
        coeff=polyprod([(a,sub(b,a)) for a,b in zip(fs,fp)])
        c3=-4*coeff[3][0];c4=-4*coeff[4][0]
        ell=sum(P[nu,e[1]][e[0]][0]-1 for e,s,_ in ls)
        dS=derivative(U,tangent,ls)
        rhs=4*(old[0]-new[0])-F(1,2)*(J[i,j,x]-J[i,j,at(x,nu,-1)])+c3/2+c4+2*ell*(old[0]-new[0])
        assert dS==rhs
        chordtests+=1
print(f'PASS {chordtests} independent real-rational original per-plaquette chord endpoint certificates (R).')
