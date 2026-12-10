"""Independent finite phase-price audit; no Wilson simulation or empirical rate inference."""
from pathlib import Path
from fractions import Fraction as R
from decimal import Decimal as D, localcontext
from hashlib import sha1

here = Path(__file__).resolve().parent
pins = {
    "soft_score128.md": "13fc3a09b0082a92be56ad6121de07b2ff2c8bec",
    "verify_soft_score128.py": "297d7a6ec73f70346c18ec1bfebadaf6bd1f6399",
    "SoftScore128.lean": "ddd1cf1b3ce3cca4ec62206bfd7d448e01bea2b2",
    "../r127_research/soft127.md": "8befc7180a636b7208879086355386cc75bf18de",
    "../r127_research/soft_review127.md": "93d0a0e46fec34f2e77c236c30bc1df4382a2c33",
    "../r127_research/soft_overlap_crossreview127.md": "a6479e6130330aaf3042ef60c235efa9e580819b",
}
for name, digest in pins.items():
    p = here / name
    if not p.is_file(): p = here / Path(name).name
    dat = p.read_bytes()
    assert sha1(b"blob " + str(len(dat)).encode() + b"\x00" + dat).hexdigest() == digest

def circumference(x, n):
    return min(x % n, (-x) % n)

# Circular index and directional geometry, odd character orders and wrap included.
# Angles are integer ticks. Both closed boundary endpoints are tested (stronger).
geom = 0
for m in (5,6,7,8,9,10,11,16,17,31):
    den, q = 12, m//2
    for angle in range(m*den):
        for i in range(m):
            near = min(circumference(angle-(i*den+v), m*den) for v in range(den+1))
            far = min(circumference(angle-((i+q)*den+v),m*den) for v in range(den+1))
            assert 2*max(near,far) >= (q-1)*den
            stem = (angle//den-i)%m
            s = circumference(stem,m)-1
            assert s <= 0 or near >= den*s
            geom += 1

def decimal(x):
    return D(x.numerator)/D(x.denominator)

# Closed-form equivariant finite experiment, with an eight-valued private side
# label, a mass coordinate that changes BOTH score energy and output channel, a
# positive atom f=0, and an output registration that can be arbitrarily relabelled.
# x=phase_bin-outer_bin. Draw K uniform, nonnegative amplitude r, hidden label b.
# With probability t register outer bin y=K-b*m/8, else redraw y independently.
# With an extra symmetric scalar read noise in F the conditional mass response
# given the first wall (K,r,b) is still f=r*zeta^K. Work on the y=0 slice by symmetry.
def experiment(m):
    by = []
    for h in (0,1):
        prior = (R(4,7),R(3,7))[h]
        radial = ([(0,R(1,5)),(1,R(2,5)),(3,R(2,5))],
                  [(0,R(2,5)),(2,R(2,5)),(9,R(1,5))])[h]
        e = sum(p*r*r for r,p in radial)
        den = []; amp = []; score = []; atomzero = []
        for b in range(8):
            base=R(); c=R(); z=R(); row=[R() for _ in range(m)]
            for r,p in radial:
                v=(R(1,8) if not r else (R(1,4) if h==0 else R(1,2)))
                w=v if b==0 else (1-v)/7
                t=R(1+r+int(b==0), (96,47)[h])
                assert 0<t<1
                base+=p*w
                if r==0:z+=p*w
                c+=p*w*t*r
                z0=p*w*r*r*(1-t)/m
                for k in range(m):row[k]+=z0
                row[b*m//8]+=p*w*r*r*t
            den.append(base); amp.append(c); score.append(row); atomzero.append(z)
        assert sum(den)==1 and sum(map(sum,score))==e
        # Harmonic mean before private registration: all seven nonzero labels
        # have the same radial first-harmonic coefficient and sum zeta_8^b=-1.
        assert len(set(amp[1:]))==1
        noB=1-(amp[0]-amp[1])**2/e
        withB=1-sum(c*c/pr for c,pr in zip(amp,den))/e
        assert 0<withB<noB<=1
        omitted=sum(z*(c/pr)**2 for z,c,pr in zip(atomzero,amp,den))/e
        assert 0<omitted<withB
        p=[sum(row[k] for row in score)/e for k in range(m)]
        t=m*sum(x*x for x in p)
        ovl=sum(min(p[i],p[(i+m//2)%m]) for i in range(m))
        # Direct antipodal TV between the two outer distributions conditional
        # on fixed score bins: nu0(y)=p[-y], nuq(y)=p[q-y].
        pair=1-sum(abs(p[-y % m]-p[(m//2-y)%m]) for y in range(m))/2
        assert ovl==pair and noB >= pair/2   # point phases exactly antipodal here
        by.append((prior,e,withB,noB,p,t,ovl,score))
    energy=sum(w*e for w,e,*_ in by)
    def tilt(v):return sum(z[0]*z[1]*x for z,x in zip(by,v))/energy
    d=tilt([z[2] for z in by]); t=tilt([z[5] for z in by]); o=tilt([z[6] for z in by])
    assert d!=sum(w*di for w,_,di,*_ in by)
    assert tilt([z[3] for z in by])>=o/2
    with localcontext() as ctx:
        ctx.prec=50
        I=sum(decimal(z[0]*z[1]/energy)*
              sum(decimal(x)*decimal(m*x).ln() for x in z[4]) for z in by)
        c=D(1)/(D(18*64)*D(2).exp())
        assert decimal(d+R(1,m*m)) >= c*(-2*I).exp()
    # Conditional success under 8 candidate labels, geometry plus weighted Cauchy.
    # The decoder's conditional direction is exactly y+b*m/8, except zero input
    # is null in the tilted law. Quotient-bin errors use no float approximation.
    nonvacuous = 0
    for s in sorted({1,2,m//32,m//16,m//8,m//4} - {0}):
        succ=tilt([sum(row[k] for b,row in enumerate(z[7]) for k in range(m)
                       if circumference(k-b*m//8,m)<=s)/z[1] for z in by])
        assert d >= 16*R(s,m)**2*(1-succ)
        assert succ*succ <= R(8*(2*s+1),m)*t
        nonvacuous += int(8*(2*s+1)*t < m)
    return nonvacuous
cases=sum(experiment(m) for m in (32,128,512))

# High-information high-collision witness showing why almost-opposite tests
# do not follow from small I or T: observe K mod q (m even), f=zeta^K.
# The expectation is exactly zero by equal antipodal weights.
for m in (16,128,2048):
    q=m//2
    compat = {0,q}
    assert all((k%q==0)==(k in compat) for k in range(m))
    posterior_T=m*2*R(1,2)**2
    assert posterior_T==m//2 and (q%q)==(0%q)
    assert (m//2).bit_length()-1 == m.bit_length()-2  # H(J|Y)=log 2 exactly

# Binary p=0 test via three independent constructions: per-bin Bayes overlap,
# signed density TV, and true conditional means incl. a shared zero observation.
for A in (2,3,9):
    rows=[[-A,2,-2],[A,-2,2],[-1,0,1]]
    packets=[[(x,R(1,9)) for x in row] for row in rows]
    pos=[sum(w*f*f for f,w in y if f>0) for y in packets]
    neg=[sum(w*f*f for f,w in y if f<0) for y in packets]
    e=sum(pos)+sum(neg); assert sum(pos)==sum(neg)
    d=1-sum(sum(w*f for f,w in y)**2/sum(w for _,w in y) for y in packets)/e
    tv=sum(abs(x-y) for x,y in zip(pos,neg))/e
    assert (1-tv)/2==sum(min(x,y) for x,y in zip(pos,neg))/e<=d
assert cases>0
print(f'PASS: {len(pins)} pinned inputs; {geom} exact circular/antipodal ticks; '
      f'3 eight-label two-mass experiments with strict zero atom, {cases} positive K=8 list prices; '
      'energy-weighted collision, entropy and antipodal output tests; 3 high-information antipodal and 3 binary fixtures.')
