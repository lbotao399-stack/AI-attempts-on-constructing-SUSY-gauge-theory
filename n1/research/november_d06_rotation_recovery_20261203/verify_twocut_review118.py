"""Independent exact checks of R118 two-cut selective pricing. No float."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

dirs = ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
targets = (((1,0,0),0),((0,0,0),1))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def step(D):
    E=defaultdict(int)
    for (x,i),m in D.items():
        for j,d in enumerate(dirs):
            if i^1!=j:E[(add(x,d),j)]+=m
    assert sum(E.values())==5*sum(D.values())
    return E
# No killing here: recover first return via the renewal identity from free count.
D={targets[0]:1}
free=[1];hits=[0]
for k in range(1,29):
    D=step(D)
    free.append(sum(D[t] for t in targets))
    hits.append(free[k]-sum(hits[j]*free[k-j] for j in range(1,k)))
    assert 0<=hits[k]<=free[k]
assert hits[1:9]==[0,0,0,4,16,44,256,748]
q=F(37,200); head=sum(q**k*hits[k] for k in range(1,29))
assert head==F(30450936466361887014075798233067778755298636336318370667450621,1677721600000000000000000000000000000000000000000000000000000000)
# Reverse the ENTIRE sequence, including its initial oriented edge. The
# two target orientations are permuted by reversal. Forward counts with
# those two starts give the free backward suffix function after relabeling.
D={t:1 for t in targets}
for k in range(16):D=step(D)
suffix_max=max(D.values())
assert suffix_max==141948996
tail=F(suffix_max,5**16)*(5*q)**29/(1-5*q)
assert 50*(head+tail)<1
# Small literal torus, deliberately allowing winding: reversal bijection still
# exact for each starting state, and both initial orientations' free count
# agree. This is a finite model check, not the >60 lift proof.
for N in [4,6]:
    def tor(x):return tuple(y%N for y in x)
    def tor_step(D):
        E=defaultdict(int)
        for (x,i),m in D.items():
            for j,d in enumerate(dirs):
                if i^1!=j:E[(tor(add(x,d)),j)]+=m
        return E
    def reverse(st):
        x,i=st
        return tor(add(x,dirs[i^1])),i^1
    D={t:1 for t in targets}
    for k in range(5):D=tor_step(D)
    for st in product(product(range(N),repeat=3),range(6)):
        E={st:1}
        for k in range(5):E=tor_step(E)
        assert sum(E[t] for t in targets)==D[reverse(st)]

# Check interval projection exact wave norm for actual noncommuting matrices,
# two joint labels and inner fibre. Synthetic electric weights intentionally
# saturate the one-edge p(j,d) upward envelope; not Wilson thermal data.
labels=list(product(range(4),range(3),range(2)))
k=lambda j:F(64)**(-2*j*j-3*j)
def p(j,d):return 4*j*d+2*d*d+3*d
def e_price(j,d):return F(64)**(2*p(j,d))
def diag_conj(v,sig):
    out={}
    # K=64^{-integer}; sigma multiple 1/6, 64^sigma exact integer power of 2.
    for lab,val in v.items():
        x,y,_=lab
        out[lab]=val*F(2)**(-int(6*sig)*(2*x*x+3*x+2*y*y+3*y))
    return out
def contraction(v,axis,offset,fib):
    w=dict(v)
    # disjoint rotations mixing both the spin label and its internal fibre
    # at each link. Degree one on axis, zero on the other. SO(2) blocks.
    for a in labels:
        if a[axis]%2!=offset or a[2]!=fib or a[axis]+1>=(4,3)[axis]:continue
        b=list(a);b[axis]+=1;b[2]^=1;b=tuple(b)
        w[a]=(3*v[a]-4*v[b])/5; w[b]=(4*v[a]+3*v[b])/5
    assert sum(x*x for x in w.values())==sum(x*x for x in v.values())
    return w
v={a:F((i*17+3)%23-11,13) for i,a in enumerate(labels)}
n_norm=0
for arity in [1,2,3]:
    axes=[i%2 for i in range(arity)]
    D=[axes.count(0),axes.count(1)]
    for signs in product([F(-1),F(-2,3),F(-1,6),F(0),F(1,2),F(1)],repeat=arity):
        w=dict(v)
        for i in reversed(range(arity)):
            w=diag_conj(w,-signs[i])
            w=contraction(w,axes[i],i%2,i%2)
            w=diag_conj(w,signs[i])
        lhs=sum(x*x for x in w.values())
        rhs=sum(x*x*e_price(a[0],D[0])*e_price(a[1],D[1]) for a,x in v.items())
        assert lhs<=rhs
        n_norm+=1

# Rational exp/cosh remainders, calendar and absorbed fixed-degree offsets.
def exp_bound(x,n):
    return sum(x**i/F(factorial(i)) for i in range(n+1))+x**(n+1)/F(factorial(n+1))/(1-x/(n+2))
a,b,r,c=F(27,100),F(39,10),F(3,5),F(67,10)
assert exp_bound(a+F(1,1000),10)<q/F(7,50)
assert exp_bound(b,30)<50
# uniform .53 via positive Taylor bound at maximum .7
u=F(7,10)
assert F(1,2)+u*u/F(24)/(1-u*u/30)<F(53,100)
assert 2+F(53,200)*(F(4)/F(95,100))**2<c
assert 4*F(16,100)/F(95,100)<u
assert c*r/(4*a*b)<F(96,100)
assert 8*r-1==F(19,5)>3
n_offsets=0
for C in [0,1,3,8]:
    for beta in [max(100,200*C),max(100,300*C)]:
        for l,M in product(range(0,50,3),range(0,40,3)):
            S=a*l+b*M
            if S<=r*beta:
                assert M+C<=F(16,100)*beta
                assert c*(M+C)*(l+C)/beta <= F(96,100)*S + c*(C*(r/a+r/b)+F(C*C,beta))
                n_offsets+=1
print('Independent renewal inversion head:',head,'; reversed free suffix max',suffix_max)
print('Torus reversal identity all starts: 1680 checks; noncommuting exact rational joint-wave bounds:',n_norm)
print('Fixed degree budget/temperature offsets:',n_offsets,'; all exact constants checked.')
