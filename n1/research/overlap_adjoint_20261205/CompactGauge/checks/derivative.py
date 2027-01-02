"""Two signed momenta. Exact Pfaffian-minor derivatives in Z[i,sqrt(13)]."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrix import add, block, ident, kron, mul, scale, tr
from channels import gamma, c


class Scalar:
    __slots__ = ('z',)

    def __init__(self, x=0, y=0, u=0, v=0):
        self.z = x, y, u, v

    def __bool__(self):
        return any(self.z)

    def __eq__(self, other):
        return self.z == convert(other).z

    def __neg__(self):
        return Scalar(*(-a for a in self.z))

    def __add__(self, other):
        return Scalar(*(a+b for a,b in zip(self.z,convert(other).z)))

    __radd__ = __add__

    def __mul__(self, other):
        a,b,c1,d = self.z
        e,f,g,h = convert(other).z
        return Scalar(a*e-b*f+13*(c1*g-d*h),a*f+b*e+13*(c1*h+d*g),
                      a*g-b*h+c1*e-d*f,a*h+b*g+c1*f+d*e)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self+(-convert(other))


def convert(z):
    if isinstance(z, Scalar):
        return z
    a,b=int(z.real),int(z.imag)
    assert z == a+1j*b
    return Scalar(a,b)


def ordered_pair(m,dm,i,j,change_row=False):
    # Recursively expand each minor and its first variation, even at zero.
    @lru_cache(None)
    def pair(indices):
        if not indices:
            return Scalar(1),Scalar()
        l = indices[0]
        a,b = Scalar(),Scalar()
        for k in range(1,len(indices)):
            r = indices[k]
            if m[l][r] or dm[l][r]:
                x,y = pair(indices[1:k]+indices[k+1:])
                sign = 1 if k%2 else -1
                a += sign*m[l][r]*x
                b += sign*(dm[l][r]*x+m[l][r]*y)
        return a,b

    all_indices = tuple(range(len(m)))
    vac,dvac = pair(all_indices)
    a,b = Scalar(),Scalar()
    for u,v in combinations(all_indices,2):
        f=m[i][u]*m[j][v]-m[i][v]*m[j][u]
        if f:
            s,t=pair(tuple(l for l in all_indices if l not in (u,v)))
            sign=(-1)**(u+v-1)
            a+=sign*f*s
            b+=sign*f*t
    assert vac and a == m[i][j]*vac
    if change_row:
        return Scalar(),a,vac
    return a,b,vac


def check():
    # Work in the oriented p,-p pair. Multiply M and each fixed row by
    # 4 sqrt(13). Multiply the simultaneous tangent by an additional 13.
    s=Scalar(0,0,1)
    x=add(scale(ident(4),3),scale(add(*gamma),1j))
    ct=mul(c,add(x,scale(ident(4),3*s)))
    tangent=scale(mul(c,add(scale(x,3),scale(ident(4),-13))),1j)
    for count in (1,2):
        z=scale(ident(4*count),0)
        m=kron(ident(count),ct)
        dm=kron([[0,1],[-1,0]],tangent) if count==2 else z
        def paired(matrix):
            return [[convert(v) for v in row]
                    for row in block(z,matrix,scale(tr(matrix),-1),z)]
        # u has first spin slot and v has third. Color 2 for the simple test.
        moment,derivative,vac=ordered_pair(paired(m),paired(dm),0,8*count-2,count==1)
        assert not moment
        if count==1:
            assert derivative==Scalar(-1,-1)*vac
        else:
            assert derivative==Scalar(-3,3)*vac
    print("Ordered derivatives: (-1-i)/(4 sqrt(13)), 3(i-1)/(832 sqrt(13)) per link")


if __name__=="__main__":
    check()
