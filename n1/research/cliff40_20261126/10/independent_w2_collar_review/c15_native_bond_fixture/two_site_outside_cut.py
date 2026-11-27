"""A true fixed-terminal, zero-exterior cut: one unmarked axis-3 edge."""
from fractions import Fraction as F
from itertools import product
import numpy as np
from site_frame_dp import signatures,pin_sources,J,zero
from outside_adjacency import head,local_origin
from two_tag_incident import C,apow,pw

def solve():
    pin_sources()
    x=zero; y=head(x,3)
    dx,dy=(signatures(local_origin(z)) for z in (x,y))
    roll_den=3**(4*J)
    ww=np.array([int(pw(t)*roll_den) for t in product(range(-J,J+1),repeat=4)],dtype=np.int64)
    assert ww.sum()==roll_den
    # Only origin axis-3 stays live; every other link's Rep.beta is fixed at zero.
    # This is a local marking axis, not a uniform incoming Rep.beta derivative.
    table={}
    zero_signature=bytes([1])*len(ww)
    for n,wn in dx.items():
        for t,wt in dy.items():
            delta=np.frombuffer(n,dtype=np.uint8).astype(np.int8)-np.frombuffer(t,dtype=np.uint8).astype(np.int8)
            counts=np.zeros(5,dtype=np.int64)
            np.add.at(counts,delta+2,ww)
            h0,h1,h2=F(1),F(0),F(0)
            for i,c in enumerate(counts):
                trace=apow(i-2)[0]
                w=F(int(c),roll_den)
                h1+=w*2*trace
                h2+=w*4*(trace*trace-F(1,4))
            table[n,t]=[wn*wt*v for v in (h0,h1,h2)]
    dt=sum(dx.values())*sum(dy.values())
    z=[sum(vals[i] for vals in table.values())/dt for i in range(3)]
    n=[sum(vals[i] for (l,r),vals in table.items() if l==zero_signature)/dt for i in range(3)]
    p,p1,p2=n[0],n[1]-n[0]*z[1],n[2]-2*n[1]*z[1]-n[0]*z[2]+2*n[0]*z[1]**2
    # Enumerate actual edge cut at the chosen two sites on the four-torus.
    inc=set()
    for u in (x,y):
        for d in range(4):
            inc.add((u,d))
            inc.add((tuple((q-(i==d))%C for i,q in enumerate(u)),d))
    cut=inc-{(x,3)}
    assert len(cut)==14 and z[0]==1
    return {'status':'EXACT_SINGLE_FACTOR_LOCAL_MARK_ZERO_EXTERIOR', 'pairs':len(table),
            'cut':sorted(cut), 'z012':list(map(str,z)), 'n012':list(map(str,n)),
            'posterior_012':list(map(str,(p,p1,p2)))}

if __name__=='__main__':
    import json
    print(json.dumps(solve(),indent=2))
