"""Exact small open two-link neighborhood bound; no quadrature."""
from fractions import Fraction as F
from pathlib import Path
import argparse, subprocess, sys, os
from contextlib import redirect_stdout
from runpy import run_path
import io
import numpy as np
from scipy.linalg import expm

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--with-interval",action="store_true",help="rerun the exact original point lower enclosure")
    p.add_argument("--arithmetic-only",action="store_true",help="skip optional larger-amplitude parity witness")
    a=p.parse_args()
    root=Path(__file__).resolve().parent
    if a.with_interval:
        env=dict(os.environ); env.setdefault("OPENBLAS_NUM_THREADS","1")
        subprocess.run([sys.executable,str(root/"e07_stage30_cubic_interval.py")],env=env,check=True)
    M=F(100,47)
    h=F(3,1000)
    J=8*M**3+2*M**2
    cubic_hessian=h*(156*J*M+1248*M**4+F(18887,100)*J)
    assert cubic_hessian < 212
    R=F(5,10**10); ell=F(1,10**21)
    D=4*(106*R**2+2264*ell)
    old_bound=-F(317,10**18)
    assert old_bound+D < -F(201,10**18)
    outer=F(1,10**23)
    assert old_bound+D+4*41860*outer < -F(2,10**16)
    assert F(7,1000)+R/2+ell/2+outer<F(1,100)
    x=R/2
    haar=(x-x**3/6)**2 * ell*F(7,44)
    assert haar>F(99,10**43)
    print("rigorous two-link transverse Hessian slope",float(cubic_hessian))
    print("four-cell difference variation bound",float(D),"strict Im upper",float(old_bound+D))
    print("all-other-link extension",float(outer),"strict Im upper",float(old_bound+D+4*41860*outer))
    print("positive reference Haar lower per link",float(haar),"two-link",float(haar**2))
    if a.arithmetic_only:return
    with redirect_stdout(io.StringIO()):
        mod=run_path(str(root/"e07_stage30_pointwise.py"))
    run=mod["run"]; run.__globals__["m"]=-1/2592
    sites,step,gen=map(mod.__getitem__,("sites","step","gen"))
    x,y=(0,)*4,(1,)*4
    e=((0,0,1,1),2); f=((0,0,1,2),2)
    U0={(q,j):np.eye(2) for q in sites for j in range(4)}
    for x0 in (x,y):U0[step(x0,2,1),1]=expm(.012*gen[2])
    U0[e]=expm(-.012*gen[2]);U0[f]=expm(-.014*gen[2])
    spect=[]
    for s in (-1,1):
        U=U0.copy()
        U[e]=expm(s*.0005*(.6*gen[0]+.8*gen[1]))@U0[e]
        U[f]=expm(s*.0004*gen[1])@U0[f]
        F0,B0,Pf,_=run(U)
        spect.append((F0[2],B0[2],Pf))
    err=max(np.linalg.norm(x-y) for x,y in zip(*spect))
    assert err<2e-12
    print("larger test simultaneous transverse reflection parity error",err)

if __name__=="__main__": main()
