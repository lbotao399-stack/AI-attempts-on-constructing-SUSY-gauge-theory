"""Parallel exact sampling and Fourier recovery for N4 separated chi circle."""
import hashlib,json,sys,time
from pathlib import Path
from fractions import Fraction as F
import sympy as S
import numpy as np
import ward_n4_chi_exact as b
from ward_circle_rational import recover,evaluate
D=18
NODES=[F(i,19) for i in range(-18,19)]
HOLD=[F(2,3),F(-5,2),F(47,31)]
def sample(w,workers):
    tic=time.monotonic()
    RR=b.R; dest=int(b.pos[0,0])
    fixed={(0,1):(RR(12,13),RR(5,13),0,0),(0,2):(RR(15,17),0,RR(8,17),0),
           (dest,1):(RR(3,5),0,0,RR(4,5)),(int(b.pos[dest,0]),2):(RR(4,5),RR(3,5),0,0)}
    free=b.kernel()
    out=[]
    assigned=(NODES+HOLD)[w::workers]
    for t0 in assigned:
        t=RR(str(t0)); den=1+t*t;q=((1-t*t)/den,2*t/den,0,0)
        u=dict(fixed);u[0,0]=q
        P,chi,k,n=b.measure_exact(free,u)
        r=dict(stereo=str(t0),Pf_over_free=str(P),chi=str(chi),weighted_over_free=str(P*chi),rank=k,active_sink=n)
        out.append(r)
        # Atomic checkpoint: usable independently even if a shard stops.
        tmp=Path(f"nodes-{w}.tmp");tmp.write_text(json.dumps(out,indent=2)+"\n");tmp.replace(f"nodes-{w}.json")
        print(w,t0,"exact",round(time.monotonic()-tic,2),flush=True)
def combine(workers):
    rows={}
    for i in range(workers):
        for r in json.loads(Path(f"nodes-{i}.json").read_text()):
            assert r["stereo"] not in rows
            rows[r["stereo"]]=r
    assert set(rows)=={str(t) for t in NODES+HOLD}
    pref=F(rows["0"]["Pf_over_free"])
    M=lambda t:F(rows[str(t)]["weighted_over_free"])/pref
    coeff=recover([(str(t),str(M(t))) for t in NODES],D)
    assert all(evaluate(coeff,t,D)==M(t) for t in HOLD)
    x=S.symbols("x")
    u=lambda z:S.Rational(str(z))
    # (1+x²)^D exp(i k theta) = (1+i x)^(D+k)(1-i x)^(D-k)
    cols=[S.Poly((1+S.I*x)**(D+k)*(1-S.I*x)**(D-k),x) for k in range(-D,D+1)]
    A=S.Matrix(2*D+1,2*D+1,lambda i,j:cols[j].nth(i))
    B=S.Matrix([u(c) for c in coeff]); c=(A.inv(method="DM")*B).applyfunc(S.expand)
    assert (A*c-B).applyfunc(S.expand)==S.zeros(2*D+1,1)
    assert all(c[D-j].conjugate()==c[D+j] for j in range(D+1))
    dk=max(abs(k) for k,v in zip(range(-D,D+1),c) if v!=0)
    for t0 in HOLD:
        t=u(t0); z=(1+S.I*t)/(1-S.I*t)
        assert S.simplify(sum(v*z**k for k,v in zip(range(-D,D+1),c))-u(M(t0)))==0
    pins={p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in ("ward_n4_chi_exact.py","ward_circle_rational.py","ward_sample.py","wilson_gauge.py","hermitian.py","ward_n4_full_circle.py")}
    out=dict(scope="Normalized Haar on a single quaternion circle at fixed exterior, not SU(2) Haar or full Wilson/Ward integral",
        N=4,t_phys=1,m=1,ambient_degree_bound=D,exact_circle_degree=dk,
        interpolation_nodes=[str(t) for t in NODES],heldout_nodes=[str(t) for t in HOLD],
        exact_coefficients_stereo_numerator=list(map(str,coeff)),
        exact_fourier={str(k):dict(real=str(S.re(v)),imag=str(S.im(v))) for k,v in zip(range(-D,D+1),c)},
        normalized_circle_Haar_constant=str(c[D]),pins=pins,rows=[rows[str(t)] for t in NODES+HOLD])
    Path("ward-n4-full-circle-receipt.json").write_text(json.dumps(out,indent=2)+"\n")
    print("exact degree",dk,"holdouts",len(HOLD),"circle Haar constant",c[D])
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="combine":combine(int(sys.argv[2]))
    else:sample(int(sys.argv[2]),int(sys.argv[3]))
