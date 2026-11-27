"""Third distinct-edge coefficient on an actual fixed-V native three-edge path."""
from fractions import Fraction as F
from itertools import product
from common_zero_second import summary,priors,zero,IDENTITY,head,pin_sources

def kernel_coefficients_zero(trace,p):
    """Ordinary Taylor coefficients, not derivatives, for repeated marks."""
    r,p=F(trace),F(p)
    return F(1),p*r,p*p*(r*r-F(1,4))/2,p**3*(r**3-3*r/4)/6

def multidegree_quotient(n,z,degree):
    """Each edge has its own nonnegative exponent; exact lower-degree DAG."""
    keys=sorted(product(*(range(d+1) for d in degree)),key=sum)
    origin=(0,)*len(degree)
    if not z.get(origin): raise ValueError('zero normalizer')
    out={}
    for k in keys:
        terms=sum(z.get(b,0)*out[tuple(i-j for i,j in zip(k,b))]
            for b in product(*(range(d+1) for d in k)) if b!=origin)
        out[k]=(n.get(k,0)-terms)/z[origin]
    return out

def subset_quotient(n,z):
    if not z[0]: raise ValueError('zero normalizer')
    out=[F(0)]*len(z)
    for mask in range(len(z)):
        subtotal=F(0)
        s=mask
        while s:
            subtotal+=z[s]*out[mask^s]
            s=(s-1)&mask
        out[mask]=(n[mask]-subtotal)/z[0]
    return out

def path_dp(sites,factors,flag):
    q={s:[p if not flag or s==IDENTITY else F(0)]+[F(0)]*7 for s,p in priors(sites[0]).items()}
    for i,t in enumerate(factors):
        b=1<<i
        r={}
        for v,p in priors(sites[i+1]).items():
            out=[F(0)]*8
            for u,a in q.items():
                s=t[u,v][0]
                for mask in range(b):
                    out[mask]+=p*a[mask]
                    out[mask|b]+=p*a[mask]*s
            r[v]=out
        q=r
    return [sum(v[i] for v in q.values()) for i in range(8)]

def solve():
    pin_sources()
    # Real line of three outside bonds; other edges held at beta=0.
    sites=[zero]
    for _ in range(3):sites.append(head(sites[-1],3))
    t=[summary((x,3))[-1] for x in sites[:-1]]
    Z=path_dp(sites,t,False); N=path_dp(sites,t,True)
    Q=subset_quotient(N,Z)
    bad=N.copy();bad[-1]=0
    omit=subset_quotient(bad,Z)[-1]
    return {'sites':sites,'Z':list(map(str,Z)),'N':list(map(str,N)),
            'third_distinct':str(Q[-1]),'without_raw_triple':str(omit),
            'status':'CONNECTED_THREE_EDGE_LOCAL_MARK_ZERO_EXTERIOR'}
if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
