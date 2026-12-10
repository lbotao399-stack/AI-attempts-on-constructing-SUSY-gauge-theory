"""Independent finite exact check of the actual conditional gate-stability math.

These fixtures have hard-zero good/ bad conditional fibers, externally
randomized observations, reflected mean-zero complex marks, and distinct
observed bare-mass probabilities. This is probability algebra only; the
R87 growing-order moment and Wilson gate exponent are analytic inputs.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
from collections import defaultdict
from random import Random
HERE=Path(__file__).resolve().parent
PINS={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'soft_center126.md':('r126_research','9c1f42ff94315a723d67aa61c525a71352a70ed0'),
'soft_center_review126.md':('r126_research','ef770ac75cd30436987ce7f7ab1c2b38d7b49751'),
'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
'soft_gate130.md':('r130_research','aae4e7d0b04257f692db6771832032c8b73293f4'),
}
for n,(folder,h) in PINS.items():
    assert any(p.is_file() and (lambda b:sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h)(p.read_bytes()) for p in (HERE/n,HERE.parent/folder/n)),n

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def sc(a,x): return (a*x[0],a*x[1])
def abs2(x): return x[0]**2+x[1]**2
zero=(Q(0),Q(0))
def normalize(rows):
    z=sum(r[1] for r in rows)
    return [(s,Q(w,z),g,F) for s,w,g,F in rows]
def stats(rows,key,keep=lambda _s,_g:True):
    W=defaultdict(Q); S=defaultdict(lambda:zero)
    for s,w,g,F in rows:
        if keep(s,g):
            t=key(s); W[t]+=w; S[t]=add(S[t],sc(w,F))
    return W,{t:sc(1/w,S[t]) for t,w in W.items() if w}
def compute(rows,key):
    p=sum(w for s,w,g,F in rows if not g)
    assert p<=Q(1,2)
    W,f=stats(rows,key)
    WG,fp=stats(rows,key,lambda s,g:g)
    WB,fm=stats(rows,key,lambda s,g:not g)
    M8=sum(w*abs2(F)**4 for s,w,g,F in rows)
    e=sum(w*abs2(f[t]) for t,w in W.items())
    ep=sum(w*abs2(fp[t]) for t,w in WG.items())/(1-p)
    nug=sum(w*abs2(fm[t]) for t,w in WB.items())
    cube=half=err=Q(0)
    goodnorm=badscore=absdiff=Q(0)
    swdiff=Q(0)
    gatezero=0
    for t,w in W.items():
        g=WG[t]/w
        a=fp.get(t,zero); b=fm.get(t,zero)
        assert f[t]==add(sc(g,a),sc(1-g,b))
        if g in (0,1): gatezero+=1
        cube+=w*g*abs2(a)**4
        half+=w*g*(1-g)*abs2(a)
        err+=w*g*(1-g)**2*abs2(sub(a,b))
        goodnorm+=w*g*abs2(f[t])
        badscore+=w*(1-g)*abs2(f[t])
        absdiff+=w*g*abs(abs2(f[t])-abs2(a))
        swdiff+=w*g*(1-g)*abs2(sub(a,b))
    bound4=M8*p**3  # (||F||_8² p^(3/4))^4
    assert cube<=M8
    assert nug**4<=bound4 and half**4<=bound4
    assert badscore**4<=bound4
    assert swdiff**4<=4**4*bound4 and err**4<=4**4*bound4
    assert e==(1-p)*ep+nug-swdiff
    assert abs(e-(1-p)*ep)**4<=5**4*bound4
    assert abs(e-ep)**4<=7**4*bound4
    assert absdiff**2<=2*err*(goodnorm+(1-p)*ep)
    return dict(p=p,e=e,ep=ep,W=W,WG=WG,f=f,fp=fp,err=err,badscore=badscore,absdiff=absdiff,M8=M8,gatezero=gatezero)

rng=Random(410130); checks=zero_fibers=joints=0
for trial in range(72):
    masses=[]
    for m in range(3):
        rows=[]
        # Raw signs simultaneously reflected, so both literal quadratures
        # have mean zero at every m in both gated and ungated law.
        for x in range(12):
            # Some observed fibers are completely bad, others completely good,
            # others mix. Rare gate probabilities differ across masses.
            good=(trial%8==0 or (x+m+trial)%5!=0)
            w=rng.randrange(10,70)*(10**(1+m%2) if good else 1)
            F=(Q(rng.randrange(-50,51)*(1+int(not good))),Q(rng.randrange(-80,81),1+m))
            for sign in (-1,1):
                # fixed randomized observation kernel z given x, same both laws;
                # integer weights implement the expanded common observation.
                for z in range(3):
                    rows.append(((x,sign,z),w*(1+(x+z)%3),good,sc(sign,F)))
        masses.append(normalize(rows))
    for idx,key in enumerate((
        lambda s:0,lambda s:s[1],lambda s:(s[1],s[0]%2),
        lambda s:(s[1],s[0]%4),lambda s:(s[1],s[0]),
        lambda s:(s[1],s[0],s[2]),lambda s:(s[0]%4,s[2]))):
        out=[compute(rows,key) for rows in masses]
        zero_fibers+=sum(o['gatezero'] for o in out)
        checks+=len(out)
        pri=(Q(1,6),Q(1,3),Q(1,2))
        eu=sum(a*o['e'] for a,o in zip(pri,out)); ep=sum(a*o['ep'] for a,o in zip(pri,out))
        if eu and ep:
            # Gate normalization is per-mass, NOT conditioning the prior mixture.
            # Exact full score-square density difference, including hidden fibers.
            diff=Q(0); bad=Q(0)
            d0=Q(0); normalizer=Q(0)
            for a,o,rows in zip(pri,out,masses):
                for s,w,g,F in rows:
                    f=o['f'][key(s)]; fp=o['fp'].get(key(s),zero)
                    nu=a*w*abs2(f)/eu
                    ng=a*w*abs2(fp)/(1-o['p'])/ep if g else Q(0)
                    diff+=abs(nu-ng)
                    if not g: bad+=nu
                    d0+=abs(a*w*abs2(f)-(a*w*abs2(fp)/(1-o['p']) if g else 0))
                    normalizer+=ng
            assert normalizer==1 and diff<=2*d0/eu and diff>=bad
            err=sum(a*o['err'] for a,o in zip(pri,out))
            ab=sum(a*o['absdiff'] for a,o in zip(pri,out))
            b=sum(a*o['badscore'] for a,o in zip(pri,out))
            assert ab**2<=2*err*(eu+ep)
            assert d0<=ab+b+max(o['p'] for o in out)*ep
            joints+=1
    # A chain of nested observations in the same positive law telescopes exactly;
    # testing higher chain length doesn't multiply endpoint error.
    keys=(lambda s:(s[0],s[1],s[2]),lambda s:(s[0],s[1]),lambda s:(s[0]%4,s[1]),lambda s:s[1])
    for rows in masses:
        ess=[compute(rows,k) for k in keys]
        for en in ('e','ep'):
            E=[x[en] for x in ess]
            assert all(x>=y for x,y in zip(E,E[1:]))
            if E[-1]>0:
                r=Q(1)
                for a,b in zip(E,E[1:]):r*=b/a
                assert r==E[-1]/E[0]
# Exact fixed physical exponent comparison and relative per-step threshold.
k=Q(109845,64000); exponent=4*k-4
assert exponent==Q(45845,16000) and exponent>2
assert 3-exponent==Q(2155,16000)
assert 3*exponent/4>2 # even fixed q=8 pays o(W²)
print(f"PASS {len(PINS)} source pins, {checks} exact gated/ungated conditional q=8 comparisons, {zero_fibers} zero-support fibers, {joints} per-mass-normalized joint score-square TV diagnostics, 432 projection chain telescopings, exact physical exponent guards.")
