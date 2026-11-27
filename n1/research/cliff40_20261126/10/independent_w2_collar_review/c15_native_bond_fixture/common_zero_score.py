"""Exact common incoming Rep.beta derivative at zero, on native fixed V."""
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import numpy as np
from site_frame_dp import signatures,pin_sources,J,zero
from outside_adjacency import head,local_origin
from two_tag_incident import C,L,apow,pw,V,I,mul,inv
from site_frame_dp import AX

T=tuple(product(range(-J,J+1),repeat=4))
D=3**(4*J)
weights=np.array([int(D*pw(t)) for t in T],dtype=np.int64)
IDENTITY=bytes([1])*len(T)
@lru_cache(None)
def sg(x):return signatures(local_origin(x))

def edge_scores(x,d):
    y=head(x,d)
    a=local_origin(x)
    straight=np.array([int(d==1 and all(t[i]==a[i] for i in AX) and t[1]<=a[1]<t[1]+L) for t in T],dtype=np.int8)
    terminal=V if x==zero and d in (1,2) else I
    score=[2*mul(terminal,inv(apow(i)))[0] for i in range(-3,4)]
    z=n=F(0)
    p=F(sg(zero)[IDENTITY],sum(sg(zero).values()))
    den=D*sum(sg(x).values())*sum(sg(y).values())
    for s,ns in sg(x).items():
        l=np.frombuffer(s,dtype=np.uint8).astype(np.int8)
        for r,nr in sg(y).items():
            k=l-np.frombuffer(r,dtype=np.uint8).astype(np.int8)+straight
            assert k.min()>=-3 and k.max()<=3
            mass=np.zeros(7,dtype=np.int64)
            np.add.at(mass,k+3,weights)
            v=sum(int(cnt)*sc for cnt,sc in zip(mass,score))*ns*nr/den
            z+=v
            if (s if x==zero else r)==IDENTITY:n+=v
    return z,n,n-p*z

def solve(axis='incoming_Rep.beta'):
    pin_sources()
    if axis!='incoming_Rep.beta':raise ValueError('no Wilson bare beta substitution')
    inc={(zero,d) for d in range(4)}
    inc.update((tuple((0-(i==d))%C for i in range(4)),d) for d in range(4))
    assert len(inc)==8
    out=[]
    total=F(0)
    for x,d in sorted(inc):
        z,n,v=edge_scores(x,d)
        total+=v
        out.append((list(x),d,str(z),str(n),str(v)))
    return {'status':'EXACT_GLOBAL_COMMON_FIRST_JET_AT_ZERO_FIXED_FINE_U','edges':out,
            'base':str(F(sg(zero)[IDENTITY],sum(sg(zero).values()))),'derivative':str(total)}
if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
