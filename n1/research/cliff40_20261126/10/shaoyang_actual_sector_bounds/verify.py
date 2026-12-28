#!/usr/bin/env python3
"""Exact finite algebra controls; not a physical lattice integration."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial, prod

def parts(xs):
    if not xs:
        yield []
        return
    x, *tail = xs
    for p in parts(tail):
        yield [(x,)] + p
        for i in range(len(p)):
            yield p[:i] + [(x,) + p[i]] + p[i+1:]

def expectation(p, f):
    return sum((a*b for a,b in zip(p,f)), Q(0))

def cumulant(p, fs):
    return sum(((-1)**(len(pi)-1)*factorial(len(pi)-1)*
                prod(expectation(p,[prod(fs[j][s] for j in B)
                                     for s in range(len(p))]) for B in pi)
                for pi in parts(list(range(len(fs))))), Q(0))

def multiply(a,b,n):
    # Commuting square-zero distinct tags suffice to extract multilinear jets.
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j:
                out[i|j]=out.get(i|j,Q(0))+x*y
    return out

def logarithm_cumulant(p,fs):
    n=len(fs)
    mom={mask: expectation(p,[prod(fs[j][s] for j in range(n) if mask>>j&1)
                             for s in range(len(p))]) for mask in range(1<<n)}
    mom.pop(0)
    power={0:Q(1)}
    ans=Q(0)
    for k in range(1,n+1):
        power=multiply(power,mom,n)
        ans+=Q((-1)**(k-1),k)*power.get((1<<n)-1,Q(0))
    return ans

C=[sum(factorial(len(p)-1) for p in parts(list(range(r)))) for r in range(1,5)]
D=[sum(factorial(len(p)) for p in parts(list(range(r)))) for r in range(1,5)]
assert C==[1,2,6,26] and D==[1,3,13,75]
print('partition constants C =',C,'; D =',D)
weights=[2,3,5,7]
p=[Q(w,sum(weights)) for w in weights]
source=[Q(-3),Q(2),Q(7),Q(-1)]
events=[[0,0,1,1],[1,0,1,0],[0,1,1,0],[1,1,0,1]]
functions=[source,[Q(-1),Q(1),Q(1,2),Q(-1,3)],
           [Q(1,4),Q(-1),Q(2,3),Q(1)],
           [Q(-1,2),Q(1,3),Q(1),Q(-1)]]
checks=0
for n in range(1,5):
    for event in product([0,1],repeat=4):
        fs=[[event[s]*source[s] for s in range(4)]]+functions[1:n]
        actual=cumulant(p,fs)
        assert actual==logarithm_cumulant(p,fs)
        mass=expectation(p,[event[s]*abs(source[s]) for s in range(4)])
        assert abs(actual)<=C[n-1]*mass
        checks+=1
    fs=[[functions[i][s]*events[i][s] for s in range(4)] for i in range(n)]
    rhs=prod(max(map(abs,functions[i])) for i in range(n))*sum(
        factorial(len(pi)-1)*prod(expectation(p,[prod(events[j][s] for j in B)
                       for s in range(4)]) for B in pi)
        for pi in parts(list(range(n))))
    assert abs(cumulant(p,fs))<=rhs
    for event in product([0,1],repeat=4):
        q=expectation(p,event)
        if q==1:
            continue
        ph=[p[s]*(1-event[s])/(1-q) for s in range(4)]
        diff=abs(cumulant(p,functions[:n])-cumulant(ph,functions[:n]))
        assert diff<=2*q*D[n-1]*prod(max(map(abs,f)) for f in functions[:n])
        checks+=1
print('PASS: normalized-log vs partition, sector L1, joint events, healthy comparison;',checks,'cases')
# Exact surrogate noise interval [1,R] tests the normalization inequality;
# R represents exp(2cN), not an approximate evaluation of SU(2) integrals.
for noise in product([Q(1),Q(2),Q(7)],repeat=4):
    norm=expectation(p,noise)
    post=[p[i]*noise[i]/norm for i in range(4)]
    for E in events:
        q0=expectation(p,E); q=expectation(post,E)
        assert q0/(q0+7*(1-q0))<=q<=7*q0/(1-q0+7*q0)
        assert expectation(post,[E[i]*abs(source[i]) for i in range(4)]) <= 7*expectation(p,[E[i]*abs(source[i]) for i in range(4)])
print('PASS: 324 denominator/tilt event interval controls')
# Contact coefficients independently grouped by sizes of set partitions.
profiles=[]
for m in range(1,4):
    table={}
    for pi in parts(list(range(m))):
        shape=tuple(sorted(map(len,pi)))
        table[shape]=table.get(shape,0)+C[len(pi)]
    profiles.append(table)
assert profiles==[{(1,):2},{(1,1):6,(2,):2},
                  {(1,1,1):26,(1,2):18,(3,):2}]
print('PASS: ordered-contact profiles', profiles)
# Negative: unnormalized moments fail even for a constant observable.
raw=sum(weights)
missing_denominator=raw-raw*raw
assert missing_denominator!=0 and cumulant(p,[[1]*4,[1]*4])==0
print('NEGATIVE denominator: raw constant covariance =',missing_denominator,'; normalized = 0')
# Negative: two coincident event indicators have joint mass q, not q^2.
q=Q(1,8)
assert q!=q*q
print('NEGATIVE joint-event factorization:',q,'!=',q*q)
# Negative: healthy measure normalized with Z rather than Z_H is not probability.
assert 1-q!=1
print('NEGATIVE healthy normalization: mass =',1-q,'instead of 1')
# F=R, R~Bernoulli(1/8), exp(t^2 R/2) has second derivative of E_t F equal Var(R).
# First scores vanish at zero, second log-noise contact is R.
contact=q*(1-q)
assert contact!=0
print('NEGATIVE lost nonlinear contact: second response =',contact,'; first-score-only = 0')
print('NEGATIVE volume control (abstract shared flag; NOT physical trajectory):')
k4=q*(1-q)*(1-6*q*(1-q))
assert cumulant([1-q,q],[[0,1]]*4)==k4
for N in [1,2,4,8,16]:
    cov_sum=N*contact; fourth_sum=N**3*abs(k4)
    print(' N =',N,'rooted covariance sum =',cov_sum,'four-argument sum =',fourth_sum)
assert 16*contact>contact and 16**3*abs(k4)>abs(k4)
print('PASS: all finite controls; no physical mixing or volume-uniform claim')
# Exact arithmetic certificate for a positive endpoint exponent:
# exp(a)=3458/3457, exp(t)=3457/3456, a+t=alpha.
exp_a=Q(3458,3457); exp_t=Q(3457,3456)
assert exp_a*exp_t==Q(1729,1728) and exp_a>1 and exp_t>1
r=1/exp_t
S4=((1+r)/(1-r))**4
assert S4==6913**4
for side in range(2,17):
    periodic_1d=sum(r**min(i,side-i) for i in range(side))
    assert periodic_1d**4<=S4
print('PASS: endpoint rate split exp(a)=3458/3457, exp(t)=3457/3456')
print(' S4(t) =',S4,'; L_D =',3+648*S4,'; L_B/sqrt(3) = L_T =',216*S4)
print('PASS: periodic endpoint majorant sides 2..16; full dimensions chi=12, eta=972')
assert 8*(Q(1729,1728)-1)==Q(1,216)
assert 2/Q(1,108)==216
assert 81*12==972
