"""Independent local spin, lifted covariance, marking and allocation checks."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod
import numpy as np
from finite import gamma, chir, spin_j, eye, close

# Sum the leaf response, including both endpoints and the raw contraction.
C=-spin_j@chir
n=10
p=2*np.pi*(np.arange(n)+.5)/n
k=np.array(list(product(p, repeat=4)))
u=4*np.sin(k/2)**2
U=u.sum(axis=1)
K=U/2-1
omega=np.sqrt(K*K+(np.sin(k)**2).sum(axis=1))
slash=np.einsum('ql,lij->qij',np.sin(k),gamma)
Graw=eye(4)-1j*slash/(omega+K)[:,None,None]
P=(eye(4)+chir)/2
for i in range(4):
    for j in range(i+1,4):
        response=np.zeros((4,4),complex)
        for dx,dy in product([0,-1],repeat=2):
            offset=np.exp(1j*(dx*k[:,i]+dy*k[:,j]))
            for a,b,s in [(i,j,1),(j,i,-1)]:
                phase=s*offset*(np.exp(1j*k[:,a])-1)*(1+np.exp(1j*k[:,b]))
                response-=gamma[b]@np.einsum('q,qij->ij',phase,Graw)/(8*len(k))
        W=(u[:,i]+u[:,j])*(1-u[:,i]/4)*(1-u[:,j]/4)
        g=(W/(omega+K)).mean()
        kap=(W/U).mean()
        assert 0 < g < 2*kap
        close(P@response@C.T,g*gamma[i]@gamma[j]@P@C.T)
        assert np.linalg.norm(P@response)>.01
print("All six two-endpoint leaf symbols on the shifted 10^4 zone grid, G =",g, "kappa =",kap)

# Independently contract ordered graded words.  E, Y have skew pair
# -1 while the H covariance has the factor kappa. Give the Y's a
# passive birth covariance too.  No E-E pairing is present.
kap=F(7,17)
q=F(15,13)
d=F(11,5)
def sign(a): return (-1)**(a!='H')
@lru_cache(None)
def expect(w):
    if not w: return F(1)
    if len(w)%2: return F(0)
    s=1
    v=F(0)
    for j in range(1,len(w)):
        pair={'EY':-1,'YE':1,'YY':F(11,19),'HH':kap}.get(w[0]+w[j],0)
        if pair:
            v+=s*pair*expect(w[1:j]+w[j+1:])
        if w[0]!='H': s*=sign(w[j])
    return v
def hit(w,i):
    subst={'Y':'H','H':'E'}
    if w[i] not in subst: return F(0)
    return prod(map(sign,w[:i]))*expect(w[:i]+subst[w[i]]+w[i+1:])

count=0
for k in range(2,9,2):
    for chars in product("EYH",repeat=k):
        w="".join(chars)
        l=-2*d*sum(hit(w,i) for i in range(k) if w[i]=='Y')
        g=-2*d*kap/q*sum(hit(w,i) for i in range(k) if w[i]=='H')
        assert l+q*g==0
        count+=1
assert hit("HY",0)==-1 and hit("HY",1)==kap

# Inclusion of all and only the desired labels in the connected mark.
for size in range(1,8):
    for a,b in product(range(1,2**size),repeat=2):
        z=0
        c=b
        while c:
            if a&c: z+=(-1)**(c.bit_count()+1)
            c=(c-1)&b
        assert z==int(a&b==b)
        if a&b==b:
            for m in range(2**size):
                assert int(bool(a&m))-int(bool(b&m))==int(bool(a&m) and not b&m)

# Both sides of the arbitrary-degree allocation and all six changes.
es=[F(i-3,19) for i in range(5)]
es+=[q-1-sum(es)]
for nin,nout in product(range(18),repeat=2):
    if (nin-nout)%2==0: continue
    l,g=F(nin+3,11),F(nout-3,7)
    change=l/q if nout>nin else -g
    a,b=l-q*change,g+change
    assert a+q*b==l+q*g and (a if nout>nin else b)==0
    assert sum(-e*change for e in es)==(a+b)-(l+g)
print(count, "ordered words and exact active and passive signs, mark inversion and six weights passed")

# The Gram may include exact repetitions, null tests and tiny eigenvalues.
rng=np.random.default_rng(1357)
for rank in (0,1,2,4,8):
    U=rng.normal(size=(8,rank))
    if rank: U[:,-1]*=1.e-6
    U[0]=U[1]
    S=U@U.T
    for b in (2,.5):
        for delta in (1.e-1,1.e-3,1.e-5):
            Ceff=S+(b*b-1)*S@np.linalg.solve(S+delta*eye(8),S)
            assert np.linalg.norm(Ceff-b*b*S,2)<=abs(b*b-1)*delta+1.e-10
print("Singular and near-singular clover covariance transfers in both directions passed")
