"""Exact common Rep.beta second jet at zero, on the fixed-U,V original tag law."""
import numpy as np
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from common_zero_score import T,D,weights,IDENTITY,sg,AX,zero,head,local_origin,C,L,V,I,apow,mul,inv,pin_sources

def incident(x):
    q={(x,d) for d in range(4)}
    q.update((tuple((a-(i==d))%C for i,a in enumerate(x)),d) for d in range(4))
    return q

def endpoints(e):
    return e[0],head(*e)

def priors(x):
    q=sg(x)
    return {s:F(n,sum(q.values())) for s,n in q.items()}

@lru_cache(None)
def factor(a,b,d,mark):
    def local_sg(center):
        from site_frame_dp import signatures
        return signatures(center)
    A,B=local_sg(a),local_sg(b)
    v=V if mark else I
    r=[mul(v,inv(apow(i)))[0] for i in range(-3,4)]
    def scaled(xs):
        from math import lcm
        M=lcm(*(u.denominator for u in xs))
        return np.array([int(M*u) for u in xs],dtype=np.int64),M*D
    a1,a1den=scaled([2*t for t in r])
    a2,a2den=scaled([4*t*t-1 for t in r])
    straight=np.array([int(d==1 and all(t[i]==a[i] for i in AX) and t[1]<=a[1]<t[1]+L) for t in T],dtype=np.int8)
    arr=lambda q:np.frombuffer(q,dtype=np.uint8).astype(np.int8)
    Aarr,Barr={s:arr(s) for s in A},{s:arr(s) for s in B}
    out={}
    for s,l in Aarr.items():
        for t,q in Barr.items():
            k=l-q+straight
            assert k.min()>=-3 and k.max()<=3
            m=np.bincount(k+3,weights,minlength=7).astype(np.int64)
            out[s,t]=F(int(m@a1),a1den),F(int(m@a2),a2den)
    return out

@lru_cache(None)
def summary(e):
    x,y=endpoints(e)
    t=factor(local_origin(x),local_origin(y),e[1],x==zero and e[1] in (1,2))
    p,q=priors(x),priors(y)
    u=defaultdict(F);v=defaultdict(F)
    mu=c=second=F(0)
    for (s,g),(a,b) in t.items():
        w=p[s]*q[g]
        mu+=w*a
        u[s]+=q[g]*a
        v[g]+=p[s]*a
        if x==zero and s==IDENTITY or y==zero and g==IDENTITY:
            c+=w*a
            second+=w*b
    w0=priors(zero)[IDENTITY]
    return mu,c-w0*mu if zero in (x,y) else F(0),second-sum(p[s]*q[g]*b*w0 for (s,g),(a,b) in t.items()) if zero in (x,y) else F(0), {x:u,y:v},t

def pair(e,f):
    (me,ce,_,ue,te),(mf,cf,_,uf,tf)=summary(e),summary(f)
    shared=set(ue)&set(uf)
    assert len(shared)==1
    s=shared.pop()
    ps=priors(s)
    base=sum(p*ue[s][i]*uf[s][i] for i,p in ps.items())
    if s==zero:
        joint=ps[IDENTITY]*ue[s][IDENTITY]*uf[s][IDENTITY]
    else:
        active,other,table=(e,f,te) if zero in ue else (f,e,tf)
        external=uf if active==e else ue
        x,y=endpoints(active)
        pp,pq=priors(x),priors(y)
        joint=sum(pp[i]*pq[j]*a*external[s][i if x==s else j]
            for (i,j),(a,b) in table.items() if (i if x==zero else j)==IDENTITY)
    p0=priors(zero)[IDENTITY]
    return joint-p0*base-me*cf-mf*ce

def solve():
    pin_sources()
    inc=incident(zero)
    bridge=set()
    for e in inc:
        other=next(x for x in endpoints(e) if x!=zero)
        bridge.update((e,f) for f in incident(other)-inc)
    p0=priors(zero)[IDENTITY]
    same=sum(summary(e)[2]-2*summary(e)[0]*summary(e)[1] for e in inc)
    distinct1=2*sum(pair(e,f) for e,f in combinations(sorted(inc),2))
    distinct2=2*sum(pair(e,f) for e,f in bridge)
    return {'sites_radius_1':len({x for e in inc for x in endpoints(e)}),
            'edges_radius_2':len({f for e,f in bridge}|inc),
            'factor_cache':factor.cache_info().currsize,'incident':len(inc),
            'distinct_incident_pairs':28,'external_pairs':len(bridge),
            'base':str(p0),'first':str(sum(summary(e)[1] for e in inc)),
            'same_edge':str(same),'pairs_both_incident':str(distinct1),
            'pairs_external_bridge':str(distinct2),'second':str(same+distinct1+distinct2)}
if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
