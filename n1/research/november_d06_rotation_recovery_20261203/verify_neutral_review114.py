"""Independent Fraction check of bounded-variational transfer across a rare exterior.
Not an SU(2) calculation, not a proof of R88, not a check of H3."""
from fractions import Fraction as F
from itertools import product

# Three exterior pins, two hidden outcomes. Rare pin changes its posterior
# by O(1), while joint TV and every bounded variational evaluation stay small.
tests = 0
for n in (6, 17, 73, 101):
    e=F(1,n*n)
    p=(F(1,3), F(1,3)-e, F(1,6), F(1,6), e, F(0))
    q=(F(1,3), F(1,3)-e, F(1,6), F(1,6), F(0), e)
    assert sum(p)==sum(q)==1
    tv=sum(abs(a-b) for a,b in zip(p,q))/2
    assert tv==e
    for raw in ((-3,2,0,-1,-3,3), (1,1,-2,2,-2,1), (2,-1,1,-3,1,-1)):
        def centered(law):
            mean=sum(w*z for w,z in zip(law,raw))
            return [z-mean for z in raw]
        def pin(law,f):
            return [sum(law[j]*f[j] for j in (2*i,2*i+1))/sum(law[2*i:2*i+2]) for i in range(3)]
        f,g=centered(p),centered(q)
        m=max(map(abs, f+g))
        def obj(law,mark,h):
            return sum(law[i]*(2*mark[i]*h[i//2]-h[i//2]**2) for i in range(6))
        hp,hq=pin(p,f),pin(q,g)
        vp,vq=obj(p,f,hp),obj(q,g,hq)
        assert abs(hp[2]-hq[2])>F(1)
        # Different marks after centering: sup test cost on single common
        # bounded class <= 6 M^2 TV +2 M ||f-g||_infty.
        lim=6*m*m*tv+2*m*max(abs(x-y) for x,y in zip(f,g))
        assert abs(vp-vq)<=lim
        for h in (hp,hq,*product((-m,F(0),m),repeat=3)):
            assert obj(p,f,h)<=vp and obj(q,g,h)<=vq
            assert abs(obj(p,f,h)-obj(q,g,h))<=lim
            tests+=1
print(f"PASS {tests} exact rare-pin variational cross-law checks; posterior itself not TV-stable.")
