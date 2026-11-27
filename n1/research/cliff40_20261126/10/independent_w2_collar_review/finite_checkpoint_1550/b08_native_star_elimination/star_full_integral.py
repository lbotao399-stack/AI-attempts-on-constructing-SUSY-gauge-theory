from fractions import Fraction as F
from math import factorial,comb
import json
N=110; K=225
# Radial leaf Z(416+160t) up to n=N, exact ordinary polynomial in t.
p=[F(0)]*(N+1)
for n in range(N+1):
    fac=factorial(n)*factorial(n+1)
    for j in range(n+1):
        p[j]+=F(comb(n,j)*416**(n-j)*160**j,fac)
pp=[F(0)]*(2*N+1)
for i,v in enumerate(p):
    for j,w in enumerate(p):pp[i+j]+=v*w
u=F(576)
rad_tail=(u**(N+1)/F(factorial(N+1)*factorial(N+2)))/(1-u/F((N+2)*(N+3)))
def exp_parts(c,n):
    v=F(1);p=[v]
    for i in range(1,n+1):v*=F(c,i);p.append(v)
    return p,v*F(c,n+1)/(1-F(c,n+2))
mu=[F(0)]*(2*N+K+3)
mu[0]=F(1)
for n in range(2,len(mu),2):
    mu[n]=mu[n-2]*F(n-1,n+2)
def contract(poly,c,T):
    E,tail=exp_parts(c,K)
    mom=[sum((w*mu[j+k] for k,w in enumerate(E) if (j+k)%2==0),F(0)) for j in range(len(poly)+2)]
    d=sum((v*mom[j] for j,v in enumerate(poly)),F(0))
    a=sum((v*(4*mom[j+2]-mom[j])/3 for j,v in enumerate(poly)),F(0))
    H,tH=exp_parts(T,420)
    H=sum(H)
    ERR=2*rad_tail+tail
    den=(d/(H+tH)-ERR,d/H+ERR)
    mark=(min(a/(H+tH),a/H)-ERR,max(a/(H+tH),a/H)+ERR)
    assert den[0]>0 and mark[0]>0
    assert den[1]-den[0]<F(1,10**50) and mark[1]-mark[0]<F(1,10**50)
    return dict(partition_interval_rounded=list(map(float,den)),raw_R00_interval_rounded=list(map(float,mark)),
        normalized_R00_rounded=[float(mark[0]/den[1]),float(mark[1]/den[0])])
print(json.dumps(dict(two=contract(p,40,88),three=contract(pp,32,128),
 precision_abs_interval_width_upper='1e-50',leaf_degree=N,surviving_variable='one scalar q0',
 scope='native identity-spectator star only, no full lattice integral'),indent=2))
