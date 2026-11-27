"""Exact small-skew reference for undivided Majorana source marks, not a lattice solver."""
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as Q

class ZeroEnvelope(ArithmeticError):
    """Every exact weight and insertion at every requested mass is zero."""

def q(x):
    if type(x) not in (int,str,Q):
        raise TypeError("expected exact rational int/string/Fraction, not float or bool")
    return Q(x)

def skew(A):
    a=tuple(tuple(map(q,row)) for row in A)
    n=len(a)
    if n%2 or n>32 or any(len(row)!=n for row in a):
        raise ValueError("expected an even square skew matrix of side at most 32")
    if any(a[i][j]!=-a[j][i] for i in range(n) for j in range(n)):
        raise ValueError("matrix is not exactly skew")
    return a

def _pf(a):
    a=[list(r) for r in a]; acc=Q(1)
    while a:
        j=next((j for j in range(1,len(a)) if a[0][j]),None)
        if j is None:return Q(0)
        if j!=1:
            a[1],a[j]=a[j],a[1]
            for r in a:r[1],r[j]=r[j],r[1]
            acc=-acc
        p=a[0][1];acc*=p
        a=[[a[i][j]+(a[1][i]*a[0][j]-a[0][i]*a[1][j])/p
            for j in range(2,len(a))] for i in range(2,len(a))]
    return acc

def pf(A):
    return _pf(skew(A))

def _bordered(a,u,v):
    u,v=tuple(map(q,u)),tuple(map(q,v))
    n=len(a)
    if len(u)!=n or len(v)!=n:raise ValueError("source dimension does not match skew matrix")
    zero=Q(0)
    b=tuple(tuple(row)+(u[i],v[i]) for i,row in enumerate(a))+(tuple(-x for x in u)+(zero,zero),
         tuple(-x for x in v)+(zero,zero))
    # Exterior source convention: u wedge v, then original matrix indices.
    # With columns appended to A, the negative of the bordered Pf is the insertion.
    return -_pf(b)

def bordered_insertion(A,u,v):
    return _bordered(skew(A),u,v)

@dataclass(frozen=True)
class SignedLog:
    sign:int
    log_abs:Decimal|None

def signed_log(x,precision=64):
    x=q(x)
    if not x:return SignedLog(0,None)
    with localcontext() as ctx:
        ctx.prec=precision
        ctx.Emax=999999999
        ctx.Emin=-999999999
        # Numerical display only. Exact sign and values do not use logarithms.
        v=(Decimal(abs(x.numerator))/Decimal(x.denominator)).ln()
    return SignedLog(1 if x>0 else -1,v)

def undivided_row(A, insertions, *, source_orientation=1):
    """A row (oriented Pf, projected undivided marks), no inverse or division by Pf.

    Each projected mark is a sequence of (exact coefficient,u,v) source terms.
    Source orientation is the externally supplied charge-normalization convention
    for this ordered skew basis; the same global sign multiplies all entries.
    """
    a=skew(A)
    if type(source_orientation) is not int or source_orientation not in (-1,1):
        raise ValueError("source_orientation must be ±1")
    values=[_pf(a)]
    for mark in insertions:
        values.append(sum((q(c)*_bordered(a,u,v) for c,u,v in mark),Q(0)))
    return tuple(source_orientation*x for x in values)

def undivided_signed_log(A, insertions, *, source_orientation=1, precision=64):
    """Signs/log-magnitudes of the raw provider row, BEFORE envelope division."""
    return tuple(signed_log(x, precision) for x in undivided_row(
        A, insertions, source_orientation=source_orientation))


def common_envelope(rows):
    """One finite roster envelope W=sum_m max_j |x_mj|, exact and signed.

    Signed log view is always retained separately from exact normalized marks so a
    finite mark cannot become unlabeled Pf=0 via floating underflow.
    """
    r=tuple(tuple(map(q,row)) for row in rows)
    if not r or not r[0] or any(len(row)!=len(r[0]) for row in r):
        raise ValueError("common envelope requires equal nonempty moment rows")
    W=sum((max(map(abs,row)) for row in r),Q(0))
    if not W:raise ZeroEnvelope("all undivided entries are exactly zero; no MH density at this field")
    return (W,tuple(tuple(x/W for x in row) for row in r))

def signed_log_view(rows):
    W,scaled=common_envelope(rows)
    return signed_log(W).log_abs,tuple(tuple(signed_log(x) for x in row) for row in scaled)

