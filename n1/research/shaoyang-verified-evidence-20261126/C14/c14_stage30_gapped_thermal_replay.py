"""Frozen E07 fields on original Stage30 thermal Wilson stencil; no measure."""
import argparse
import hashlib
import importlib.util
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import numpy as np

EXPECTED = "705655aeea8cd7b5c62ff76c16dd80a7d586e5d805fbdfec870f4ceba9787fd4"
CASES = ((39338, .04), (39338, .21), (762913, .12), (762913, .35))
def interval(v): return (v,v)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
    p=[a[i]*b[j] for i in (0,1) for j in (0,1)]
    return min(p),max(p)
def total(seq):
    v=interval(F(0))
    for a in seq: v=add(v,a)
    return v
def trig(z,offset):
    # Taylor even-part/tensor series; last index even, next term negative.
    assert 0 <= z <= 1
    terms=[(-1)**j*z**j/factorial(2*j+offset) for j in range(13)]
    upper=sum(terms)
    return upper-z**13/factorial(26+offset),upper
def quat(a):
    a=tuple(F(float(x)) for x in a)
    z=sum(x*x for x in a)/4
    return (trig(z,0), *(mul(interval(-x/2),trig(z,1)) for x in a))
def qmul(a,b):
    scalar=add(mul(a[0],b[0]),neg(total(mul(a[j],b[j]) for j in (1,2,3))))
    js=((2,3),(3,1),(1,2))
    return (scalar, *(total((mul(a[0],b[i]),mul(a[i],b[0]),
             neg(mul(a[j],b[k])),mul(a[k],b[j])))
             for i,(j,k) in enumerate(js,1)))
def interval_floor(pinned, raw, periods):
    sites,_,step=pinned.geometry(periods)
    intervals=[]
    for x in sites:
        if x[0]!=0: continue
        y=step(x,0); z=step(y,0)
        a=qmul(qmul(quat(raw[x,0]),quat(raw[y,0])),quat(raw[z,0]))[0]
        assert a[0] > F(1,2) or a[1] < -F(1,2)
        intervals.append(max(a[0],-a[1]))
    # |w|>1/2 implies |arg eig(-Ad U)|>=2|w|>1 on charged lines.
    # Neutral eigenphase is pi. Nt=3; gap > 1-cos(1/3)> 1/20.
    assert F(1,18)-F(1,1944)>F(1,20)
    return min(intervals)
def phase_log(M):
    # Identical skew Schur update to pinned Stage30 helper; record log to
    # avoid overflow at 972 dimensions. Direct Pfaffian, not sqrt(det).
    A=np.array(M,copy=True)
    phase=1+0j
    log=0.
    for k in range(0,len(A),2):
        j=k+1+int(np.argmax(np.abs(A[k,k+1:])))
        if j!=k+1:
            A[[j,k+1],:]=A[[k+1,j],:]
            A[:,[j,k+1]]=A[:,[k+1,j]]
            phase=-phase
        v=A[k,k+1]
        assert abs(v)>1e-12
        phase*=v/abs(v); log+=np.log(abs(v))
        a,b=A[k,k+2:].copy(),A[k+1,k+2:].copy()
        A[k+2:,k+2:]+=(np.outer(b,a)-np.outer(a,b))/v
    return phase,log
def replay(pinned, links, periods, cases=(-1,0,1)):
    sites,_,_=pinned.geometry(periods)
    C=np.kron(np.eye(3*len(sites)),pinned.CHARGE)
    norm=pinned.pfaffian(pinned.CHARGE)**(3*len(sites))
    out=[]
    for j in cases:
        D,_,_=pinned.wilson(periods,links,j/2592)
        CD=C@D
        assert np.max(np.abs(CD+CD.T))<5e-13
        phase,log=phase_log(CD)
        assert abs(phase/norm-1)<2e-11
        detlog=np.linalg.slogdet(D)[1]
        assert abs(2*log-detlog)<5e-10
        out.append((log,np.linalg.svd(D,compute_uv=False)[-1] if j==0 else None))
    return out
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("stage30_axial_path", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent / "vendor/stage30_verify_axial_mass.py")
    args=parser.parse_args()
    assert hashlib.sha256(args.stage30_axial_path.read_bytes()).hexdigest()==EXPECTED
    spec=importlib.util.spec_from_file_location("pinned_stage30",args.stage30_axial_path)
    m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    periods=(3,3,3,3)
    sites,_,step=m.geometry(periods)
    def as_su2(a):
        r=np.linalg.norm(a)/2
        return m.su2([np.cos(r),*(-a*np.sinc(r/np.pi)/2)])
    rows=[]
    for seed,scale in CASES:
        rng=np.random.default_rng(seed)
        raw={(x,k):rng.normal(0,scale,3) for x in sites for k in range(4)}
        w=interval_floor(m,raw,periods)
        U={e:as_su2(a) for e,a in raw.items()}
        values=replay(m,U,periods)
        g=values[1][1]
        floor4=int(w*10**4)
        print(seed,scale,"certified |w| >=",f"{floor4/10**4:.4f}",
              "g0 observed",f"{g:.12f}","oriented logPf",
              " ".join(f"{v[0]:.10f}" for v in values),flush=True)
        rows.append(g)
        if len(rows)==1:
            center={e:(-u if (sum(e[0])+e[1])%2 else u) for e,u in U.items()}
            rng2=np.random.default_rng(1307)
            gauge={x:as_su2(rng2.normal(0,.5,3)) for x in sites}
            rotated={(x,k):gauge[x]@u@gauge[step(x,k)].conj().T for (x,k),u in U.items()}
            for name,links in [('center',center),('gauge',rotated)]:
                got=replay(m,links,periods,(0,))[0]
                assert abs(got[1]-g)<2e-12 and abs(got[0]-values[1][0])<2e-10
                print(name,"transformed baseline: same g0 and oriented logPf",flush=True)
    assert len(set(round(g,7) for g in rows))==len(rows)
    radius=(F(1,20)-F(1,2592))/8
    print("certified uniform oriented link perturbation radius <=",F(3,500),
          "is strictly below",radius)
    assert F(3,500) < radius

if __name__=="__main__":
    main()
