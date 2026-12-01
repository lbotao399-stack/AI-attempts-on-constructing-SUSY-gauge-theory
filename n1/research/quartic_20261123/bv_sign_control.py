"""Exact graded sign control for stationary BV transfer, not a SYM calculation.

SO(3) rotations of a quadratic scalar action, three non-Abelian odd ghosts,
three odd coarse antifields and anisotropic Gaussian noise.  The entire
transferred action terminates at antifield degree two and is checked exactly.
"""
import json
from fractions import Fraction
import sympy as sp


class Exterior:
    def __init__(self, terms=None):
        expanded={m:sp.expand(c) for m,c in (terms or {}).items()}
        self.terms = {m:c for m,c in expanded.items() if c != 0}

    @classmethod
    def scalar(cls, a):
        return cls({0: sp.sympify(a)})

    def __add__(self, other):
        if not isinstance(other, Exterior): other = self.scalar(other)
        terms = self.terms.copy()
        for m,c in other.terms.items(): terms[m] = terms.get(m,0)+c
        return Exterior(terms)

    __radd__ = __add__

    def __neg__(self): return Exterior({m:-c for m,c in self.terms.items()})

    def __sub__(self, other): return self + (-other)

    def __rsub__(self, other): return -self + other

    def __mul__(self, other):
        if not isinstance(other, Exterior): other = self.scalar(other)
        terms = {}
        for a,u in self.terms.items():
            for b,v in other.terms.items():
                if a & b: continue
                inversions = sum((b & ((1<<i)-1)).bit_count() for i in range(6) if a & (1<<i))
                m=a|b
                terms[m]=terms.get(m,0)+(-1)**inversions*u*v
        return Exterior(terms)

    __rmul__=__mul__

    def diff_odd(self, i):
        return Exterior({m ^ (1<<i):(-1)**((m & ((1<<i)-1)).bit_count())*c
                         for m,c in self.terms.items() if m & (1<<i)})

    def diff_even(self, s): return Exterior({m:sp.diff(c,s) for m,c in self.terms.items()})

    def antifield_degree(self,n):
        return Exterior({m:c for m,c in self.terms.items() if (m>>3).bit_count()==n})


x=sp.symbols('x1:4')
cstar=sp.symbols('cstar1:4')
c=[Exterior({1<<i:1}) for i in range(3)]
xs=[Exterior({1<<(i+3):1}) for i in range(3)]

def eps(i,j,k): return sp.LeviCivita(i,j,k)

def master_residual(S):
    out=Exterior()
    for i in range(3):
        out += 2*S.diff_even(x[i])*S.diff_odd(i+3)
        out -= 2*S.diff_odd(i)*S.diff_even(cstar[i])
    return out

A=[sum((eps(i,k,j)*xs[i]*c[k] for i in range(3) for k in range(3)),Exterior()) for j in range(3)]
ghost=sum((-sp.Rational(1,2)*eps(i,j,k)*cstar[i]*c[j]*c[k]
           for i in range(3) for j in range(3) for k in range(3)),Exterior())
base=Exterior.scalar(sum(t*t for t in x)/2)+sum((x[j]*A[j] for j in range(3)),Exterior())+ghost
assert master_residual(base).terms=={}

alpha=(1,2,3)
quadratic=Exterior.scalar(sum(sp.Rational(a,2*(1+a))*t*t for a,t in zip(alpha,x)))
linear=sum((sp.Rational(a,1+a)*t*Aj for a,t,Aj in zip(alpha,x,A)),Exterior())
antifield2=sum((-sp.Rational(1,2*(1+a))*Aj*Aj for a,Aj in zip(alpha,A)),Exterior())
effective=quadratic+linear+antifield2+ghost
assert master_residual(effective).terms=={}
missing=master_residual(quadratic+linear+ghost)
assert missing.terms

print(json.dumps({
    'meaning':'graded finite-dimensional BV sign control, not SYM',
    'noise_eigenvalues':alpha,
    'fine_hessian_eigenvalues':[1+a for a in alpha],
    'unblocked_master_residual_terms':0,
    'blocked_master_residual_terms':0,
    'antifield_quadratic_terms':{str(m):str(v) for m,v in antifield2.terms.items()},
    'master_residual_without_antifield_quadratic':{str(m):str(v) for m,v in missing.terms.items()},
},indent=2,sort_keys=True))
