"""Exact two-direction solve with changing ratios and radius exponents."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import mul,add,scale


def forward_reverse():
    R=[3,9,27,3,9,3]
    N=len(R)
    def lift(s):
        return [[1,0],[0,1],[Q(1,2+s),-s]]
    def projection(x):
        return x[:2]
    # The third coordinate is in the zero-reading space. Its propagation
    # can generate readings. The unconstrained lift itself is invariant.
    def inverse(s):
        return scale([[1,-s-1],[0,1]],Q(1,R[s]))
    def step(s,x):
        low=projection(x)
        a=add(x,scale(mul(lift(s+1),low),-1))[2][0]
        return add(scale(mul(lift(s),[[1,s+1],[0,1]],low),R[s]),
                   [[a],[a*(s+1)],[a/R[s]]])
    for seed in range(6):
        force=[[[Q(s+seed,3)],[Q(1,2+s)],[Q(s-seed,7)]] for s in range(N)]
        q=[None]*N+[[[Q(0)],[Q(0)],[Q(0)]]]
        z=[None]*N
        for s in reversed(range(N)):
            a=add(step(s,q[s+1]),force[s])
            z[s]=projection(a)
            q[s]=add(a,scale(mul(lift(s),z[s]),-1))
            assert projection(q[s])==[[0],[0]]
        v=[[[0],[0]]]
        for s in range(N):
            v.append(mul(inverse(s),add(v[-1],scale(z[s],-1))))
            total=[[0],[0]]
            for i in range(s+1):
                total=add(total,scale(mul(*[inverse(u) for u in range(s,i-1,-1)],z[i]),-1))
            assert total==v[-1]
        out=mul(lift(N),v[N])
        for s in reversed(range(N)):
            out=add(step(s,out),force[s])
            assert out==add(q[s],mul(lift(s),v[s]))
        assert projection(out)==[[0],[0]]
        assert out[2]!=[0]
    return N*6


def powers():
    count=0
    for k in range(1,81):
        for currents in range(k+1):
            pairs=k-currents
            delta=Q(currents,2)+pairs
            minimum=Q(7,2) if currents%2 else 3
            w=4-delta
            if k>1:
                assert (w>=minimum)==(k==2 and currents==2)
            if k>=3:
                assert 4-minimum-Q(4,5)*delta<=Q(-1,5)
            if k>=2 and currents%2==0:
                if delta<=5:
                    assert k<=10
                    exponent=4-delta+Q(1,20)-max(0,w+1)
                    assert exponent<=Q(-19,20)
                else:
                    assert 4-Q(4,5)*delta-Q(1,25)<=Q(-21,25)
            count+=1
    assert -1+Q(1,100)+Q(4,5)+Q(8,100)==Q(-11,100)
    return count


if __name__=='__main__':
    print("two directions",forward_reverse(),"radius cases",powers())
