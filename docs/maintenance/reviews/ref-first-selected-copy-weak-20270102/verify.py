from itertools import product,permutations
from random import Random
rand=Random(44)
checks=0
for L,J in [(3,2),(5,3),(3,6),(7,9)]:
    P=(J+3)*L-1
    for M in (2,5,13):
        for x in range(-2*L*M,2*L*M):
            for a in (-P-L-2,-P,-1,0,1,P,P+L+2):
                y=x+a
                q=lambda z:(z+(L-1)//2)//L
                d=abs(q(y)-q(x))
                assert d<=J+6
                assert min((q(y)-q(x))%M,(q(x)-q(y))%M)<=d
                checks+=1
# Strict signed MID two-step word identity. Formal links are stored positive
# coordinate starts plus an inversion bit, not commutative symbols.
for N in (3,4,7):
 for p,s in product(permutations(range(4)),product((-1,1),repeat=4)):
    def S(x,c,period):
        o=list(c)
        for i in range(4):o[p[i]]=(c[p[i]]+s[i]*(x[i]-c[i]))%period
        return tuple(o)
    def odd(x):return tuple(2*a+1 for a in x)
    def shift(x,i,step,n):return tuple((a+(step if j==i else 0))%n for j,a in enumerate(x))
    c=tuple(rand.randrange(N) for _ in range(4))
    for x in [(0,0,0,0),(N-1,N-1,N-1,N-1),c]:
     for i in range(4):
        # each physical half mapped to stored link with inverse when negative
        actual=[]
        for a in (0,1):
            b=S(shift(odd(x),i,a,2*N),odd(c),2*N)
            stored=b if s[i]>0 else shift(b,p[i],-1,2*N)
            actual.append((stored,p[i],s[i]<0))
        m=S(x,c,N)
        if s[i]>0:
            expect=[(odd(m),p[i],False),(shift(odd(m),p[i],1,2*N),p[i],False)]
        else:
            pred=shift(m,p[i],-1,N)
            expect=[(shift(odd(pred),p[i],1,2*N),p[i],True),(odd(pred),p[i],True)]
        assert actual==expect
        checks+=1
print(f'PASS: {checks} exact centered parent bounds and signed two-child ordered words')
