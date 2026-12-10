"""Independent nonbacktracking matrix check by scalar vertex resolvents on the cofinal cubic torus.
No directed-step propagation or hard-coded visit counts from author code. All decisions rational."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import factorial
q=F(13669,100000);K=76; V=range(3); step=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def add(a,b): return tuple(x+y for x,y in zip(a,b))
org=(0,0,0)
@lru_cache(None)
def scalar(dx):
    # For a given displacement dx, counts use the excess +,- direction pairs k_i.
    # Compute only 3D walk differences ever needed, no ordered-edge or first-hit DP.
    l=sum(dx);alpha=q/(1+5*q*q); G=F(0)
    for h in range(l,K+1,2):
        s=0; v=(h-l)//2
        for i in range(v+1):
            for j in range(v-i+1):
                ns=(i,j,v-i-j)
                den=1
                for t,x in zip(ns,dx):den*=factorial(t)*factorial(t+x)
                s+=factorial(h)//den
        G+=s*alpha**h
    return G/(1+5*q*q)
def green(a,b): return scalar(tuple(sorted(abs(x-y) for x,y in zip(a,b))))
def R(s,r):
    a,b=s;c,d=r
    val=(int(s==r)-q*int(a==d and b==c))/(1-q*q)
    return val- int(s==r)+ q/(1-q*q)*(green(b,c)-q*green(a,c)-q*green(b,d)+q*q*green(a,d))
alpha=q/(1+5*q*q);err=q/(1-q*q)*(1+q)**2/(1+5*q*q)*(6*alpha)**(K+1)/(1-6*alpha)
scale=10**12
def rup(x):return (-((-x.numerator*scale)//x.denominator))
def rlo(x):return x.numerator*scale//x.denominator

assert 0<6*alpha<1 and err<F(16,10**11)
open_cases=square_cases=0
lamlo=F(69495078,10**7)
lamhi=F(69495080,10**7)
topopen=F(0)
for tail in product(range(6),repeat=3):
    dirs=(0,)+tail
    if any((i^1)==j for i,j in zip(dirs,dirs[1:])):continue
    x=org;H=[];rev=[]
    for i in dirs:
        y=add(x,step[i]);H.append((x,y));rev.append((y,x));x=y
    H+=rev
    M=[[rup(R(s,r)+err) for r in H] for s in H]
    lo=[[rlo(R(s,r)-err) for r in H] for s in H]
    assert min(min(v) for v in M)>=0
    if x==org:
        square_cases+=1
        assert (lamlo-1)*max(map(sum,M))<scale
        assert (lamhi-1)*min(map(sum,lo))>scale
    else:
        open_cases+=1;v=[1]*8
        for _ in range(16): v=[sum(t*u for t,u in zip(row,v)) for row in M]
        topopen=max(topopen,F(9**16*max(v),scale**16))
assert topopen<F(76,100) and (square_cases,open_cases)==(4,121)
print("PASS: independent vertex-Green multinomial degree 76, all 125 actual NB templates; square convergence 6.9495078, divergence 6.949508; all 121 open templates at tilt 10 (16th row power <.76). Actual endpoint tail <1.6e-10 per entry.")
