"""Exact finite scalar source/telescope sign and cap nonidentity checks."""
from fractions import Fraction as F
from random import Random
rng=Random(13)
for _ in range(128):
    m=rng.randrange(0,12)
    I=[F(rng.randrange(-20,21),11) for _ in range(m+1)]
    R,J,log,uf,Scl=[F(rng.randrange(-20,21),11) for i in range(5)]
    Iout=R-uf*J
    base=Iout-I[0]+log+uf*Scl
    corr=sum((I[i]-I[i+1] for i in range(m)),F(0))
    assert base+corr==R-uf*J+log+uf*Scl-I[-1]
    # Comparing the wrong baseline must change the paired correction
    # by the opposite amount; otherwise an extra source scalar remains.
    X=F(rng.randrange(-20,21),13)
    oldBase=Iout-X+log+uf*Scl
    assert oldBase+(corr+X-I[0])==base+corr
    if X!=I[0]:
        assert oldBase+corr!=base+corr
# The fundamental common cap alone does not identify gauge scalar values.
# Raw clip X=identity; independent compatible field has one small
# non-tree link q=(w,0,0,z), within radius d0. Based color curvature
# k(g) has nonzero norm whereas k(identity)=0. Not a claim this
# arbitrary pair is a realized repair history.
t=F(1,10**6)
w=(1-t*t)/(1+t*t); z=2*t/(1+t*t)
assert w*w+z*z==1
assert 2*(1-w)<F(1,10**5-1)**2
assert z*z>0
print("128 exact same-source scalar regional/kinetic compensation checks; cap alone nonidentity PASS")
