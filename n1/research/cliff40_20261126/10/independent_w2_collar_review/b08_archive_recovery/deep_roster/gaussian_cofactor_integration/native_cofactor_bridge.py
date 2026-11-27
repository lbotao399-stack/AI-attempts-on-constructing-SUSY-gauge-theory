"""Exact native #53 Ward coefficient/source bridge; no lattice factorization."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations,product

def rat(x):
    if type(x) not in (int,Q,str):raise TypeError("rational scalar required")
    return Q(x)

@dataclass(frozen=True)
class G:
    re:Q=Q(0)
    im:Q=Q(0)
    def __bool__(self):return bool(self.re or self.im)
    def __add__(self,x):
        x=g(x);return G(self.re+x.re,self.im+x.im)
    __radd__=__add__
    def __neg__(self):return G(-self.re,-self.im)
    def __sub__(self,x):return self+-g(x)
    def __mul__(self,x):
        x=g(x);return G(self.re*x.re-self.im*x.im,self.re*x.im+self.im*x.re)
    __rmul__=__mul__
    def __rsub__(self,x):return g(x)+-self
    def __truediv__(self,x):
        x=g(x)
        n=x.re*x.re+x.im*x.im
        return G((self.re*x.re+self.im*x.im)/n,(self.im*x.re-self.re*x.im)/n)

def g(x):
    if isinstance(x,G):return x
    if type(x) in (list,tuple) and len(x)==2:return G(*map(rat,x))
    return G(rat(x))

def mat(rows):
    return tuple(tuple(map(g,r)) for r in rows)
def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(4)) for j in range(4)) for i in range(4))
def trans(a):return tuple(zip(*a))
G0=mat([[1,0,0,0],[0,1,0,0],[0,0,-1,0],[0,0,0,-1]])
PAULI=tuple(map(mat,([ [0,1],[1,0] ],[[0,(0,-1)],[(0,1),0]],[[1,0],[0,-1]])))
I=g((0,1));ZERO=g(0)
GAMMA=(G0,)+tuple(tuple(tuple((I*p[i][j-2] if i<2<=j else -I*p[i-2][j] if j<2<=i else ZERO)
                       for j in range(4)) for i in range(4)) for p in PAULI)
PLANES=tuple(combinations(range(4),2))
BIVECTOR=tuple(mul(GAMMA[i],GAMMA[j]) for i,j in PLANES)
CHARGE=mat([[0,0,0,1],[0,0,-1,0],[0,1,0,0],[-1,0,0,0]])
LABELS=tuple(product(("electric","magnetic","full"),("chi","T","S"),(0,1)))

def source_orientation(volume):
    # native ordering is site, spin, color; Pf(C_spin)=-1, interleaving swaps=18.
    return (-1)**volume
def charge_source(origin,j):
    d,c=divmod(j,3)
    return tuple((12*origin+3*i+c,CHARGE[i][d]) for i in range(4) if CHARGE[i][d])

def projection_coefficients(field,dates,origin=0):
    """Return channel-label -> source column j -> sparse sink coefficients.

    Coefficients do NOT include the native outer minus; combine with
    bordered_insertion=-Pf(border) to cancel signs, as documented.
    field[site][plane][color] is exact rational or Gaussian pair (re,im).
    """
    if not field or len(field)!=len(dates) or any(type(t) is not int or t<0 for t in dates):
        raise ValueError("expected fixed site dates matching field")
    if type(origin) is not int or origin<0 or origin>=len(field) or dates[origin]!=0:
        raise ValueError("expected a time-zero native source origin")
    if any(len(r)!=6 or any(len(p)!=3 for p in r) for r in field):
        raise ValueError("expected six native clover planes and three colors")
    f=[[[g(v) for v in p] for p in r] for r in field]
    center=(max(dates)+1)//3
    src={}
    for probe,inds in (("electric",range(3)),("magnetic",range(3,6)),("full",range(6))):
        src[probe]={(j,d,a):sum(f[origin][p][j]*BIVECTOR[p][d][a] for p in inds)
                    for j,d,a in product(range(3),range(4),range(4))}
    out={label:[defaultdict(G) for _ in range(12)] for label in LABELS}
    for x,date in enumerate(dates):
        for sink,slots in (("chi",{center:Q(1)}),("T",{center+1:Q(1,2),center-1:Q(-1,2)}),
                           ("S",{center+1:Q(1,2),center-1:Q(-1,2)})):
            if date not in slots:continue
            matrices=GAMMA[1:] if sink=="T" else BIVECTOR
            R={(a,b,i):sum(f[x][p][i]*M[a][b] for p,M in enumerate(matrices))
               for a,b,i in product(range(4),range(4),range(3))}
            if sink=="S":
                R={k:v*GAMMA[0][k[1]][k[1]] for k,v in R.items()}
            for b,i,d,j in product(range(4),range(3),range(4),range(3)):
                target=12*x+3*b+i; idx=3*d+j
                for probe in src:
                    for spin in (0,1):
                        xs=sum(R[a,b,i]*src[probe][j,d,a]*(GAMMA[0][a][a] if spin else 1) for a in range(4))
                        if xs:out[probe,sink,spin][idx][target]+=xs*slots[date]
    return {k:tuple(tuple((i,v) for i,v in sorted(y.items()) if v) for y in z) for k,z in out.items()}

def call_backend(proj,volume,origin,pf_value,bordered_insertion):
    """Project an external pinned native skew provider (no call when u_j is empty).

    Backend callback accepts sparse (row,Gaussian coefficient) columns u,v and
    returns -Pf([[A,u,v],[-u^T,0,0],[-v^T,0,0]]) in the same order as pf_value.
    Returns exact (oriented vacuum, {channel: raw oriented mark}); no division by Pf.
    """
    if type(volume) is not int or volume<1 or not 0<=origin<volume or set(proj)!=set(LABELS):
        raise ValueError("invalid native geometry or projection labels")
    o=source_orientation(volume)
    out={}
    for label,cols in proj.items():
        if len(cols)!=12:raise ValueError("expected twelve source columns")
        out[label]=o*sum((g(bordered_insertion(u,charge_source(origin,j))) for j,u in enumerate(cols) if u),ZERO)
    return o*g(pf_value),out

def naive_complexity(side,origins=1):
    if type(side) is not int or side<2 or side%2 or type(origins) is not int or origins<1:
        raise ValueError("expected positive native even side and origin count")
    n=12*side**4+2;k=18*12*origins
    # Upper-triangular cell updates for one dense exact even skew elimination.
    updates=sum(s*(s-1)//2 for s in range(n-2,0,-2))
    return dict(charged_dimension=n-2,bordered_dimension=n,max_borders_per_mass=k,
                dense_upper_triangular_updates_one_border=updates,
                dense_upper_triangular_updates_per_mass=k*updates)

N2_COORDS=tuple(product(range(2),repeat=4))
N2_DATES=tuple(c[0] for c in N2_COORDS)

def n2_project(field,origin,pf_value,bordered_insertion):
    """Strict native N2 geometry only; supplied provider may be synthetic."""
    if len(field)!=16 or type(origin) is not int or not 0<=origin<16 or N2_COORDS[origin][0]!=0 or sum(N2_COORDS[origin])%2:
        raise ValueError("native N2 requires 16 sites and an even time-zero source")
    proj=projection_coefficients(field,N2_DATES,origin)
    return call_backend(proj,16,origin,pf_value,bordered_insertion)

