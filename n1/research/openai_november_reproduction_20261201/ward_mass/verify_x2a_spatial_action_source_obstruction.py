"""Exact actual N=36 two-background X2a test; not continuous Haar."""
from pathlib import Path
from itertools import combinations,product
import json
import numpy as np
import sympy as S
import pinned_wilson_source_fixture as M
p=100007857
N=36
m=-pow(2592,-1,p)%p
a=(4+m)%p
root=int(S.primitive_root(p))
half=pow(2,-1,p)
base=Path(__file__).parent
R=[json.loads((base/k).read_text()) for k in
  ("thermal_even_lower_cap_receipt.json","thermal_even_lower_cap_other_receipt.json")]
assert all((r["N"],r["t"],r["prime"],r["integer_mass_numerator"])==(N,12,p,-1) for r in R)
def mod(x):
    x=S.simplify(x)
    n,d=map(int,x.as_numer_denom())
    return n*pow(d,-1,p)%p
def plus(u,v):return tuple((a+b)%p for a,b in zip(u,v))
def det(u,v):return (u[0]*v[1]-u[1]*v[0])%p
def mul(c,u):return tuple(c*a%p for a in u)
def dat(r,k):
    row=tuple(z[0] for z in r[k])
    return tuple(reversed(row)) if k=="Dchi_hat" else row
keys=("chi_hat","Dchi_hat","tau_hat")
c,d,t=[plus(dat(R[0],k),dat(R[1],k)) for k in keys]
W=det(c,d);w=pow(W,-1,p)
F=2*det(t,d)*w%p
T=2*det(c,t)*w%p
Res=[plus(mul(2,dat(r,"tau_hat")),plus(mul(-F,dat(r,"chi_hat")),mul(-T,dat(r,"Dchi_hat")))) for r in R]
assert plus(*Res)==(0,0)
def proj(marks):
    return det(plus(*[mul(x,y) for x,y in zip(marks,Res)]),d)*w%p

def field(qs):
    us=[M.quaternion_matrix(q) for q in qs]
    plane={(i,j):S.simplify(1-S.re(S.trace(us[i]*us[j]*us[i].H*us[j].H))/2)
           for i,j in combinations(range(4),2)}
    sc=sum(x for (i,j),x in plane.items() if i>0)
    tc=sum(x for (i,j),x in plane.items() if i==0)
    l4=sum(8*x-4*x*x for (i,j),x in plane.items() if i>0)
    adj=[np.array([[mod(-2*S.trace(M.GENERATORS[i]*u*M.GENERATORS[j]*u.H))
                for j in range(3)] for i in range(3)],dtype=np.int64) for u in us]
    return sc,tc,l4,adj

def canonical_trace(N,adj):
    z=np.array([pow(root,i*(p-1)//N,p) for i in range(N)],dtype=np.int64)
    zi=np.array([pow(int(x),-1,p) for x in z],dtype=np.int64)
    ks=np.array(list(product(range(N),repeat=3)),dtype=np.int64)
    B=np.broadcast_to(a*np.eye(3,dtype=np.int64),(N**3,3,3)).copy()
    for i,k in enumerate(ks.T):
        V=adj[i+1]
        B=(B-((z[k,None,None]*V+zi[k,None,None]*V.T)%p)*half)%p
    xx,y,z0=B[:,0,:].T;d,e,f=B[:,1,:].T;g,h,i=B[:,2,:].T
    mn=(e*i-f*h)%p
    nq=(d*i-f*g)%p
    mz=(d*h-e*g)%p
    D=(xx*mn-y*nq+z0*mz)%p
    numer=(mn+(xx*i-z0*g)+(xx*e-y*d))%p
    assert np.all(D!=0)
    theta=2*sum(int(k)*pow(int(det_),-1,p)%p for k,det_ in zip(numer,D))%p
    return theta

fields=[field(M.QUATERNIONS),field(M.QUATERNIONS[::-1])]
s,t,l4,adj=list(zip(*fields))
assert s==(S.Rational(1312,625),S.Rational(1536,625))
assert t==(S.Rational(1424,625),S.Rational(48,25))
assert s[0]+t[0]==s[1]+t[1]
Ks=proj([mod(e*N**4) for e in s]);Kt=proj([mod(e*N**4) for e in t])
assert Ks!=0 and (Ks+Kt)%p==0
th=[canonical_trace(N,A) for A in adj]
Kth=proj([(N-4)*v for v in th])
l4sens=proj([-mod(e*N**3*(N-4))*pow(a,-5,p) for e in l4])
assert Kth!=0 and Kth!=l4sens
# Independent small periodic spatial site-space trace with explicit color hops.
for A in adj:
    n=2;sites=list(product(range(n),repeat=3));index={x:j for j,x in enumerate(sites)}
    site=S.eye(3*n**3)*a
    for j,x in enumerate(sites):
        for i in range(3):
            xp=list(x);xp[i]=(xp[i]+1)%n
            b=index[tuple(xp)]
            for r in range(3):
                for k in range(3):
                    site[3*j+r,3*b+k]-=half*(int(A[i+1][r,k])+int(A[i+1][k,r]))
    # exact modular inverse by elimination, independent of momentum formula.
    Y=np.concatenate((np.array(site.tolist(),dtype=np.int64)%p,np.eye(len(site.tolist()),dtype=np.int64)),axis=1)
    for j in range(Y.shape[0]):
        i=j+int(np.flatnonzero(Y[j:,j])[0]);Y[[i,j]]=Y[[j,i]]
        Y[j]=Y[j]*pow(int(Y[j,j]),-1,p)%p
        v=Y[:,j].copy();v[j]=0;Y=(Y-v[:,None]*Y[j])%p
    assert 2*int(np.trace(Y[:,Y.shape[0]:]))%p==canonical_trace(n,A)
print(json.dumps({"same_Wronskian_modp":W,"iso_action_projection_modp":(Ks+Kt)%p,
 "spatial_action_projection_modp":Ks,"temporal_action_projection_modp":Kt,
 "canonical_trace_spatial_modes_each":N**3,"canonical_trace_projection_modp":Kth,
 "length_four_only_projection_modp":l4sens,"spatial_site_space_checks":2,
 "physical_Haar_integral":False},sort_keys=True))
