"""Evaluate full-field Wilson log-Pfaffian probes from the saved Jacobi recurrences."""
from pathlib import Path
import argparse
import json

import numpy as np
from scipy.linalg import eigh_tridiagonal


def log_rule(diagonal, off):
    values, vectors=eigh_tridiagonal(diagonal, off)
    if np.any(values<=0):
        raise ArithmeticError("Nonpositive log-quadrature node")
    return np.dot(vectors[0]**2,np.log(values))


def probe_bounds(diagonal, off, lower, side, mass):
    """Gauss upper rule and left Gauss–Radau lower rule in exact arithmetic."""
    diagonal=np.asarray(diagonal,dtype=float)
    off=np.asarray(off,dtype=float)
    if len(diagonal)<1 or off.shape!=(len(diagonal)-1,) or not lower>0:
        raise ValueError("Invalid Jacobi data")
    radau=diagonal.copy()
    if len(diagonal)==1:
        mean=(4+mass)**2+4
        control=(diagonal[0]-mean)/mean
        if not diagonal[0]>=lower:raise ArithmeticError("Invalid one-node spectrum")
        return tuple(float(3*side**4*(np.log(x)-control)) for x in (lower,diagonal[0]))
    pivot=diagonal[0]-lower
    for i in range(1,len(diagonal)-1):
        if pivot<=0:raise ArithmeticError("Spectral endpoint exceeds a leading Ritz value")
        pivot=diagonal[i]-lower-off[i-1]**2/pivot
    if pivot<=0:raise ArithmeticError("Singular Radau recurrence")
    radau[-1]=lower+off[-1]**2/pivot
    # tr(D^dagger D)/(12 V) is gauge-independent, including for odd periods >=3.
    mean=(4+mass)**2+4
    control=(diagonal[0]-mean)/mean
    factor=3*side**4
    low=factor*(log_rule(radau,off)-control)
    high=factor*(log_rule(diagonal,off)-control)
    return float(low),float(high)


def read(lines):
    for line in lines:
        row=line.split()
        if not row:continue
        if row[0]=='field':
            n,seed,hot,sweep=map(int,row[1:5])
            mass=float(row[5])
            gap=None
        elif row[0]=='spatial_gap':
            gap=float.fromhex(row[1])
        elif row[0]=='sea':
            if gap is None or gap+mass<=0:raise ValueError("No orientation certificate")
            rand=int(row[1]);degree=int(row[3])
            moments=list(map(float,row[4:]))
            if len(moments)!=2*degree-1:raise ValueError("Incomplete recurrence")
            # Leave a factor of four in the lower endpoint for the Radau construction.
            lower=((gap+mass)/2)**2
            diag,off=moments[:degree],moments[degree:]
            lo,hi=probe_bounds(diag,off,lower,n,mass)
            yield dict(n=n,seed=seed,hot=hot,sweep=sweep,m=mass,noise=rand,gap=gap,degree=degree,
                       lower=lo,upper=hi,max_imag=float(row[2]))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    args=parser.parse_args()
    with args.input.open() as stream:
        for row in read(stream):
            print(json.dumps(row,allow_nan=False))
