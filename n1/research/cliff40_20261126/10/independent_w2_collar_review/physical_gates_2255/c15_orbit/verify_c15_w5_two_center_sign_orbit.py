from fractions import Fraction as F
from itertools import product
add=lambda x,axis:tuple((v+(k==axis))%2 for k,v in enumerate(x))
sites=list(product((0,1),repeat=4))
edges=[(x,i,add(x,i)) for x in sites for i in range(4)]
a=(0,0,0,0); b=(1,0,0,0)
R=[0,0,0]
for x,i,y in edges:
    sa=a in (x,y); sb=b in (x,y)
    if sa and sb: R[2]+=1
    if sa and not sb: R[0]+=int((x,i)!=(a,1))
    if sb and not sa: R[1]+=int((x,i)!=(b,1))
assert R==[5,5,2]
def check(A,B,J):
    ws={(s,t):F(2)**(A*s+B*t+J*s*t) for s,t in product((-1,1),repeat=2)}
    Z=sum(ws.values())
    mean=lambda f:sum(w*f(s,t) for (s,t),w in ws.items())/Z
    cov=mean(lambda s,t:s*t)-mean(lambda s,t:s)*mean(lambda s,t:t)
    tanh=lambda k:(F(2)**(2*k)-1)/(F(2)**(2*k)+1)
    a,b,j=map(tanh,(A,B,J))
    assert mean(lambda s,t:s*t)==(j+a*b)/(1+j*a*b)
    assert cov==j*(1-a*a)*(1-b*b)/(1+j*a*b)**2
    return cov
assert check(*R)==F(835584,219956435405)
assert check(5,5,0)==0
print("PASS native N6→2 two shared labels, exact sign average, nonzero angular contact, true marginalized zero")

