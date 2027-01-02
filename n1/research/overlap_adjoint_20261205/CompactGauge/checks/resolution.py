"""Rational checks of the shrinking contact and the common component frame."""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, ident, mul, scale, sub, tr


def loop(p):
    z=(0,0,0,0)
    for sign in (1,-1):
        for axis in range(4):
            for _ in range(p):
                u=tuple(t+sign*(i==axis) for i,t in enumerate(z))
                yield min(z,u),axis,sign
                z=u
    assert z==(0,0,0,0)


def coincidence():
    for k in range(1,8):
        q=3**k
        for h in [3**l for l in range(k)]:
            path=[e for l in reversed(range(k)) if 3**l>=h for e in loop(3**l)]
            assert len(path)==4*(q-h)
            inner=[e for e in path if e[1]==0 and e[0][1:]==(q//3,)*3]
            assert len(inner)==q//3 and all(e[2]==-1 for e in inner)
            assert len(set(x for x,i,s in inner))==q//3
    # SU(3) diagonal near one: z=(1+it)/(1-it)
    t=Q(1,10**5)
    re=(1-t*t)/(1+t*t)
    assert 4*(1-re) < Q(1,3840)**2
    trace=(1+2*re)**2-1
    assert 0<trace<8
    assert (Q(1,3)**4)*(trace/8) != Q(1,81)


def frames():
    # One scalar sign representation and a three-dimensional permutation frame.
    for group in ([[[1]],[[-1]]],
                  [sub(ident(3),p,range(3)) for p in permutations(range(3))]):
        d=len(group[0])
        avg=scale(add(*group),Q(1,len(group)))
        assert tr(avg)==avg==mul(avg,avg)
        same=scale(add(*(mul(tr(x),x) for x in group)),Q(1,len(group)))
        independent=scale(add(*(mul(tr(x),y) for x,y in product(group,repeat=2))),
                          Q(1,len(group)**2))
        assert same==ident(d) and independent==avg
        for ratio in (1,3,9):
            # One larger cell. Enumerate its smaller corners, each with mass ratio^-4.
            A=scale(add(*(same if x==(0,)*4 else independent
                          for x in product(range(ratio),repeat=4))),Q(1,ratio**4))
            assert A==add(avg,scale(add(ident(d),scale(avg,-1)),Q(1,ratio**4)))
    # Unequal endpoint products, test the exchange contribution to variance.
    for n in (2,3,4,5):
        D=[[3*i-2*j+1 for j in range(n)] for i in range(n)]
        values=[mul([z],D,tr([z]))[0][0] for z in product((-1,1),repeat=n)]
        mean=sum(D[i][i] for i in range(n))
        assert sum(values)==2**n*mean
        assert Q(sum((v-mean)**2 for v in values),2**n)==sum(
            (D[i][j]+D[j][i])**2 for i in range(n) for j in range(i))


def conditioning():
    # T is the first row of a rational orthogonal matrix.
    # Reconstruct the conditional two-slot Gaussian by a rational orthogonal split.
    U=[[Q(3,5),Q(-4,5)],[Q(4,5),Q(3,5)]]
    T=[U[0]]
    row=[[8,3]]
    H=mul(tr(T),T)
    rest=add(ident(2),scale(H,-1))
    assert mul(T,tr(T))==[[1]]
    assert mul(rest,H)==[[0,0],[0,0]]
    assert add(mul(H,H),mul(rest,rest))==ident(2)
    assert mul(row,tr(T),T,tr(row))[0][0]+mul(row,rest,tr(row))[0][0]==73


if __name__=="__main__":
    coincidence()
    frames()
    conditioning()
    print("PASS equal-corner loops, common S3 and sign frames, covariance and conditioning")
