from itertools import product
from math import ceil
checks=0
for L,M in [(3,2),(3,3),(5,2),(5,3),(7,2)]:
    N=L*M
    for cf,cn,x in product(range(2*N),range(N),range(2*N)):
        raw=lambda x: (((((x+cf)%(2*N)+2*N-1)//2)%N-cn)%N+(L-1)//2)//L%M
        flat=lambda x: ((x+cf-1+2*((L-1)//2-cn))//(2*L))%M
        assert raw(x)==flat(x)
        for k in range(-N,N+1):
            a,b=raw(x),raw((x+k)%(2*N))
            d=min((a-b)%M,(b-a)%M)
            assert d<=ceil(abs(k)/(2*L))
            checks+=1
# exact rooted translation counting on arbitrary finite supports,
# when halos overlap or wrap.
for M,R in product(range(2,10),range(5)):
    for S in [{0},{0,1},{0,M-1},{0,1,M//2}]:
        expanded={(s+k)%M for s in S for k in range(-R,R+1)}
        for root in range(M):
            hits=sum(root in {(y+q)%M for q in expanded} for y in range(M))
            assert hits==len(expanded)<=len(S)*(2*R+1)
            checks+=1
print('PASS',checks,'exact parent projection/translation root support checks')
