"""Exact examples on actual SU(2) plaquette harmonic functions with coherent
character-polynomial inputs; not finite simulations of a Wilson thermal law."""
from fractions import Fraction as Q
from math import comb
def trim(x):
    a=list(x)
    while a and not a[-1]: a.pop()
    return tuple(a)
def add(p,q):
    return trim((p[k] if k<len(p) else 0)+(q[k] if k<len(q) else 0) for k in range(max(len(p),len(q))))
def sm(c,p): return trim(c*x for x in p)
def mul(p,q):
    if not p or not q: return ()
    o=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): o[i+j]+=a*b
    return trim(o)
def gegen(k,l):
    out=[]
    # explicit monomial coefficients, independent of the recurrence audit
    for n in range(k+1):
        a=[0]*(n+1)
        for i in range(n//2+1):
            a[n-2*i]=(-1)**i*comb(n-i+l-1,n-i)*comb(n-i,i)*2**(n-2*i)
        out.append(tuple(a))
    return out
def expand(p,basis):
    o={}
    while p:
        k=len(p)-1
        c=Q(p[-1],basis[k][-1])
        o[k]=c; p=add(p,sm(-c,basis[k]))
    return o
U=gegen(78,1); G=gegen(78,2); H=gegen(78,3)
cases=0
for d in [6,8,11,15,23,30]:
    for q in range(1,min(5,(d-2)//2)+1):
        for seed in range(1,6):
            c=[Q((i*seed*7+seed*3+4)%19-9,i+1) for i in range(2*q+1)]
            psi=()
            for i,a in enumerate(c): psi=add(psi,sm(a,U[i]))
            nrm=sum(z*z for z in c)
            scalar=mul(psi,add((1,),add(U[2*d],sm(-1,U[2*d-2]))))
            skew=mul(psi,U[2*d-1])
            tens=sm(2,mul(psi,mul(U[d-1],U[d-1])))
            blocks={}
            def push(j,v):
                blocks[j]=blocks.get(j,0)+v
            # keys are *doubled* spins, includes half-integer low inputs.
            for m,t in expand(scalar,U).items(): push(m,t*t/3)
            for m,t in expand(skew,G).items(): push(m+1,t*t*Q((m+1)*(m+3),2))
            for m,t in expand(tens,H).items(): push(m+2,t*t*Q((m+1)*(m+2)*(m+4)*(m+5),96))
            assert max(blocks)<=2*(d+q)
            assert sum(blocks.values())==3*nrm
            J=d-1-2*q
            w=sum(v for j,v in blocks.items() if 2*(d-1-q)<=j<=2*(d+q))
            K=sum((i+1)**2 for i in range(2*q+1))
            assert K*6==(2*q+1)*(2*q+2)*(4*q+3)
            assert 0<=w-2*nrm<=Q(2*K,J*(2*J-1)*(2*J+1))*nrm
            cases+=1
print(f'{cases} exact coherent plaquette states, incl half-integer labels, all three color channels; finite-window two-sided bound, true bandwidth and total Frobenius norm checked.')
