from itertools import product
checks=0
# Exact max-periodic distance and native signed affine map, two actual route hops.
for n in range(1,15):
    dist=lambda a,b:min((a-b)%n,(b-a)%n)
    for a,b,c,sgn in product(range(n),range(n),range(n),(-1,1)):
        assert dist(a,b)+dist(b,c)>=dist(a,c)
        assert dist(a,b)==dist(sgn*a,sgn*b)
        checks+=1
print('signed retained route triangle checks:',checks)
# Actual affected ball count union, arbitrary raw/source projection (not ordinary parent).
checks=0
for N in range(1,8):
    for D in range(N+1):
        sites=list(range(N));d=lambda a,b:min((a-b)%N,(b-a)%N)
        ball=lambda x:{q for q in sites if d(x,q)<=D}
        for owner in product((0,1),repeat=N):
            witnesses={i for i in sites if owner[i]}
            A=set().union(*(ball(i) for i in witnesses))
            assert len(A)<=len(witnesses)*(2*D+1)
            checks+=1
print('actual projected affected union checks:',checks)
