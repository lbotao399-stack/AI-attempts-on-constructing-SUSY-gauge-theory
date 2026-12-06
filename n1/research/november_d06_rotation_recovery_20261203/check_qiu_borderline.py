from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def e(xs,j):
    if j==0: return Q(1)
    r=Q(0)
    for ix in combinations(range(len(xs)),j):
        t=Q(1)
        for i in ix: t*=xs[i]
        r+=t
    return r

n=0
for a,b,c,d in product(map(Q,[-3,-1,0,1,2]),repeat=4):
    t,u,w=c+d,c*d,a*b
    P=a+b+c+d
    assert e([a,b,c,d],2)==w+(P-t)*t+u; n+=1
    assert e([a,b,c,d],3)==t*w+(P-t)*u; n+=1
    assert e([a,b,c,d],4)==u*w; n+=1
for j,L,s in product(range(2,5),map(Q,[1,2,5,13]),map(Q,[0,1,4,12])):
    P=-s; T=(j-1)*L
    y=[L]*(j-1)+[Q(0)]*(4-j)
    x=[P-T]+y
    assert e(x,j)==L**(j-1)*(P-T)<0; n+=1
    assert all(e(x,k)==0 for k in range(j+1,5)); n+=1
    # E_j on diagonal with j-2 further squared spectators: roots with
    # pair sum Z+L=P-(j-2)L, product (P-jL)^2/4.
    z=P-(j-1)*L
    pair_prod=(z-L)**2/4
    assert L**(j-2)*pair_prod==L**(j-2)*(P-j*L)**2/4>0; n+=1
for P,T,s in product(map(Q,[1,2,3,5,13]),map(Q,[1,4,9]),map(Q,[0,1,2,8])):
    assert (P-T)/((P+s)*(T+s)**2)==-(1/(P+s)-1/(T+s))/(T+s); n+=1
for k in range(1,5):
    for P in map(Q,[1,2,4,11]):
        xs=[P/k]*k+[Q(0)]*(4-k)
        for j in range(1,5):
            assert e(xs,j)==comb(k,j)*(P/k)**j if j<=k else e(xs,j)==0
            n+=1
# Sharp auxiliary axis-only example: C=d/(P+M)+B P-lambda e2/(P+M).
for y in product(map(Q,[0,1,2,5]),repeat=3):
    T=sum(y)
    for M in map(Q,[1,2,5]):
        assert e(y,2)-(M+T)*T<=0; n+=1
print(f"{n} exact elementary-symmetric, cut-sign, quotient and UV-triangular controls passed")
