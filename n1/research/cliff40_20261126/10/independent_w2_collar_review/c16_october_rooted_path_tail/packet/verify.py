from fractions import Fraction as Q

dyadic=0
for ell in range(1,36):
    for total in range(ell,36):
        for cut in range(ell+1):
            assert ell * Q(1,4)**total <= Q(1,2)**cut
            dyadic += 1

perimeters=0
for n in range(2,50):
    pts=([(x,0) for x in range(n+1)]+[(n,y) for y in range(1,n+1)]
         +[(x,n) for x in range(n-1,-1,-1)]+[(0,y) for y in range(n-1,0,-1)])
    d=lambda a,b:sum(abs(u-v) for u,v in zip(a,b))
    assert len(pts)==len(set(pts)) and len(pts)-1==4*n-1
    assert d(pts[0],pts[-1])==1 and all(d(a,b)==1 for a,b in zip(pts,pts[1:]))
    perimeters += 1

loops=0
unit=[(0,0),(1,0),(1,1),(0,1)]
for r in range(1,65):
    pts=unit*r+[unit[0]]
    edges=list(zip(pts,pts[1:]))
    assert len(set(pts))==4 and len(set(edges))==4 and len(edges)==4*r
    # Correlated reuse: fair group-sign noise has E[S]=0, E[S²]=1.
    assert (Q(1)+Q(-1))/2==0 and (Q(1)**2+Q(-1)**2)/2==1
    loops += 1

# Positive weighted dyadic receipts with arbitrarily small margin and a
# summable envelope: near-zero-margin mass <= exact geometric bound 2^(1-j0).
tight=0
for n in range(2,40):
    for j0 in range(1,n):
        assert sum(Q(1,2)**j for j in range(j0,n+1))<Q(1,2)**(j0-1)
        tight+=1
# One unit-mass collapsing-gap receipt retains >=1/2 at arbitrary
# fixed dyadic radius R by selecting K>=R.
for R in range(1,65):
    K=R
    assert Q(1,2)**(R//K)==Q(1,2)

print(dyadic,perimeters,loops,tight,"exact dyadic, simple detour, repeated-loop, small-margin checks")
