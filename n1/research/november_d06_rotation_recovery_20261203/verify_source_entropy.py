"""Finite rational checks for the source/entropy reduction; not an analytic lattice proof."""
from fractions import Fraction as Q
from itertools import product
from math import prod, factorial
from collections import Counter
from random import Random

counts=Counter()
def check(name, b):
    assert b, name
    counts[name]+=1

# Independent choices in the product expansion, with W an unmarked UPPER,
# not a signed lower bound. Test actual unequal signed factors bounded by W.
for n in range(1,6):
    for B,q in product(range(1,5),map(lambda j:Q(1,2**j),range(1,6))):
        W=[Q(B+i+1,4) for i in range(n)]
        v=min(W)*q
        f=[(w*Q((-1)**i,2),v*Q(i+1,n),-v*Q(n-i,n)) for i,w in enumerate(W)]
        signed=sum(prod(f[i][j] for i,j in enumerate(pat)) for pat in product(range(3),repeat=n))
        check('independent marked factor expansion',signed==prod(sum(fs) for fs in f))
        check('chessboard envelope product',abs(signed)<=prod(w+2*v for w in W)<=prod(W)*(1+2*q)**n)

# Uniform all-site absolute expansion in disjoint skew pairs:
# for block diagonal skew 2x2 pairs the vacuum coefficient is prod x_i,
# and each h_i independently enters as x_i+h_i. Test actual sub-minors,
# including singular fields, bounded by the k-th complementary comass.
for n in range(1,8):
    for seed in range(35):
        x=[Q((seed*7+i*3+i*i)%11-5,4) for i in range(n)]
        h=[Q(((seed+i*2)%7)-3,24) for i in range(n)]
        by=[Q(0) for i in range(n+1)]
        sortedx=sorted(map(abs,x),reverse=True)
        for mask in range(1<<n):
            keep=[i for i in range(n) if not ((mask>>i)&1)]
            k=n-len(keep)
            y=prod((x[i] for i in keep),start=Q(1))
            check('paired singular complementary comass',abs(y)<=prod(sortedx[:n-k],start=Q(1)))
            by[k]+=y*prod((h[i] for i in range(n) if mask>>i&1),start=Q(1))
        check('mass coefficient recombination',sum(by)==prod(x[i]+h[i] for i in range(n)))

# For actual nonnormal 2x2 inverse matrices, check the signed Jacobi
# Hessian bound by K^2 sum h^2, K=max absolute row/column sum; this is
# an operator upper bound and no symmetry/coordinate-wise positivity used.
for aa,bb,cc,dd in product(range(-3,4),repeat=4):
    if aa*dd==bb*cc: continue
    det=aa*dd-bb*cc
    a,b,c,d=(Q(z,det) for z in (dd,-bb,-cc,aa))
    K=max(abs(a)+abs(b),abs(c)+abs(d),abs(a)+abs(c),abs(b)+abs(d))
    for h,k in ((1,0),(0,2),(1,-1),(3,2),(-2,3)):
        twice=a*a*h*h+2*b*c*h*k+d*d*k*k
        check('nonnormal inverse Hessian',abs(twice)<=K*K*(h*h+k*k))

# For piecewise constant nonnegative curvature, exact Taylor remainder
# dominated by a pointwise centered maximal average times h^2 in 1D.
for seed in range(45):
    cur=[Q(((x+seed)**2+3*x*seed)%19,7) for x in range(24)]
    for m in range(6,18):
        A=max(sum(cur[max(0,m-j):min(24,m+j)])/(2*j) for j in range(1,25))
        for h in (-5,-3,-1,1,3,5):
            seg=cur[m:m+h] if h>0 else cur[m+h:m][::-1]
            exact=sum(c*(abs(h)-j-Q(1,2)) for j,c in enumerate(seg))
            check('selected pressure Taylor envelope',exact<=2*A*h*h)

# Exact finite KL variational inequality in multiplicative form (no
# floating log or exponential): p_i=integer weights/N, posterior
# nu_i=integer weights/d, positive likelihoods w_i. Weighted AM-GM yields
# exp[d*(E_nu log w - D(nu||p))] <= (E_p w)^d. Include zeros of nu.
rng=Random(30387)
for _ in range(1500):
    n=rng.randrange(2,8)
    pi=[rng.randrange(1,9) for i in range(n)]
    nu=[rng.randrange(0,6) for i in range(n)]
    if not sum(nu): nu[0]=1
    w=[Q(rng.randrange(1,12),rng.randrange(1,9)) for i in range(n)]
    P,D=sum(pi),sum(nu)
    rhs=(sum(Q(a,P)*b for a,b in zip(pi,w)))**D
    lhs=prod((wi*Q(p*D,P*v))**v for wi,p,v in zip(w,pi,nu) if v)
    check('entropy variational finite probability',lhs<=rhs)
    B=Q(rng.randrange(1,30),5)
    d=[Q(v,D)-Q(p,P) for p,v in zip(pi,nu)]
    h=[di/(2*B) for di in d]
    check('optimal deterministic dual probe',sum(hi*di-B*hi**2 for hi,di in zip(h,d))==sum(di**2 for di in d)/(4*B))
    # Conditional rare mean at any event A: covariance vector exactly p times
    # the conditional mean shift; D(nu_A|p)=log(1/p) as a rational likelihood.
    A={i for i in range(n) if rng.randrange(2)} or {0}
    pa=Q(sum(pi[i] for i in A),P)
    for i in range(n):
        ex=Q(pi[i],P); econd=ex/pa if i in A else 0
        cov=ex*int(i in A)-pa*ex
        check('rare source squared covariance',cov**2==pa**2*(econd-ex)**2)
        if i in A: check('rare conditional likelihood',econd/ex==1/pa)

# Coefficientwise 1D (symmetric Rademacher) subGaussian MGF and tensor
# product of independent coordinates as an exact model, not Wilson input.
for i,j in product(range(25),repeat=2):
    check('finite-test subGaussian coefficients',Q(1,factorial(2*i)*factorial(2*j))<=Q(1,2**(i+j)*factorial(i)*factorial(j)))

# Parseval for Walsh on a finite grid / ensemble: sum over modes equals
# sum of sitewise conditional-mean squares, with the unitary norm factor.
for n in (2,4,8,16):
    for r in range(51):
        d=[Q((i**2+7*i*r+r**2)%19-9,5) for i in range(n)]
        D=[sum((-1)**((i&k).bit_count())*d[i] for i in range(n)) for k in range(n)]
        check('unitary Fourier trace normalization',sum(z*z for z in D)/n==sum(y*y for y in d))

# No p-adic/rational stand-in for the calendar: use actual P=3^k,
# a=1/(36P), and a separate symbolic rational representing a^epsilon.
for k in range(1,9):
    P=Q(3)**k; a=1/(36*P)
    for beta,delta in product(range(2,11),(Q(1,10),Q(1,27),a)):
        # t4 = t^4, not t itself; no fourth-root rounding.
        s=(36*P*P)**4; t4=a*a*delta*P**4/(beta*beta*s)
        check('joint normalized source price',beta**2*s*t4/(a*a*P**4)==delta)
for e in (Q(i,10) for i in range(19)):
    check('joint sparse exponent',(Q(-2)+e+Q(15,2))/4==Q(11,8)+e/4)
    check('separated sparse exponent',(Q(-2)+e+7)/4==Q(5,4)+e/4)

# Divided differences of the derivative of the finite Taylor log, B=1.
def gd(x,d):
    return sum((1-x)**i for i in range(d))
def gp(x,d):
    return -sum(i*(1-x)**(i-1) for i in range(1,d))
for d in range(1,18):
    for u,v in product(range(13),repeat=2):
        x,y=Q(u,12),Q(v,12)
        div=gp(x,d) if x==y else (gd(x,d)-gd(y,d))/(x-y)
        check('weighted log divided difference',(x+y)*abs(div)<=3*d)

# For 2x2 real D and B=1 at t=0 cross-check trace Taylor by independent
# three-coefficient polynomial matrix multiplication, even when x=y or x=0.
def pl(a,b): return tuple(x+y for x,y in zip(a,b))
def mt(a,b): return tuple(a[2*i]*b[j]+a[2*i+1]*b[j+2] for i,j in product(range(2),repeat=2))
def trans(a): return (a[0],a[2],a[1],a[3])
def neg(a): return tuple(-x for x in a)
I=(Q(1),Q(0),Q(0),Q(1)); O=(Q(0),)*4
for d in range(1,8):
    for u,v in product(range(4),repeat=2):
        D=(Q(u,4),0,0,Q(v,4)); x,y=D[0]**2,D[3]**2
        for A in ((1,2,-3,1),(-2,1,0,2),(0,0,1,0)):
            W=pl(mt(trans(D),A),mt(trans(A),D)); H=mt(trans(A),A)
            T=[pl(I,neg(mt(trans(D),D))),neg(W),neg(H)]
            P=[I,O,O]; twice=Q(0)
            for j in range(1,d+1):
                P=[mt(P[0],T[0]),pl(mt(P[0],T[1]),mt(P[1],T[0])),
                   pl(pl(mt(P[0],T[2]),mt(P[1],T[1])),mt(P[2],T[0]))]
                twice-=2*(P[2][0]+P[2][3])/j
            div=gp(x,d) if x==y else (gd(x,d)-gd(y,d))/(x-y)
            expected=2*(gd(x,d)*H[0]+gd(y,d)*H[3])+gp(x,d)*W[0]**2+gp(y,d)*W[3]**2+2*div*W[1]**2
            check('independent compressed log matrix Hessian',twice==expected)
            check('compressed Hessian dimensionless bound',abs(expected)<=14*d*sum(a*a for a in A))

print('exact finite controls:',sum(counts.values()))
for name,n in counts.items(): print(f'  {name}: {n}')
