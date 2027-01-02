"""Exact finite algebra diagnostics of the literal scalar read; not native RG."""
from fractions import Fraction as F
from random import Random
rng=Random(203)
# Gauge-invariant complete bank can have anisotropic indefinite contributions.
for _ in range(128):
    # Simulated signed diagonal Hessians and isotropic complete sum at each root.
    roots = rng.randrange(1,8)
    a = F(rng.randrange(-13,14),7)
    B = []
    for r in range(roots):
        first=[F(rng.randrange(-30,31),9) for i in range(18)]
        B += [first,[a-v for v in first]]
    dloc=sum(sum(v) for v in B)/(18*roots)
    assert dloc==a
    kappa=F(rng.randrange(1,12),rng.randrange(1,8))
    gq=F(rng.randrange(-20,21),7)
    dq=-gq/kappa
    delta=dloc-dq
    assert delta==a+gq/kappa
    assert gq+dq*kappa==0
    S=F(rng.randrange(-20,21),7)
    R=F(rng.randrange(-20,21),7)
    u=F(rng.randrange(-20,21),7)
    beta=F(rng.randrange(1,21),7)
    C=F(rng.randrange(-20,21),7)
    assert u-beta*S+R==(u+C)-(beta-delta)*S+(R-C-delta*S)
print("128 exact scalar-bank read and compensation checks PASS")
