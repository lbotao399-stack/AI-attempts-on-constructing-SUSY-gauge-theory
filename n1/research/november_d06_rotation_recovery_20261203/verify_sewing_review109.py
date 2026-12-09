"""Independent exact Turan coefficients and noncentral path product/quotient/cap checks."""
from fractions import Fraction as F
from itertools import permutations,product
from math import comb,factorial,prod
# Coefficient in variable z=beta/2 of z^(2d+2k) in I_d^2-I_(d-1)I_(d+1).
nt=0
for d,k in product(range(1,18),range(21)):
    def coeff(i,j):
        return sum(F(1,factorial(u)*factorial(i+u)*factorial(k-u)*factorial(j+k-u)) for u in range(k+1))
    a=coeff(d,d); c=coeff(d-1,d+1)
    v=F(comb(2*(k+d),k+d),factorial(k)*factorial(k+2*d))
    assert a==v and a-c==v/(k+d+1)>0
    nt+=1
# S3 representative-independent central convolution with noncommuting oriented modes.
S=tuple(permutations(range(3))); e=(0,1,2)
mul=lambda u,v:tuple(u[v[i]] for i in range(3))
inv=lambda u:tuple(u.index(i) for i in range(3))
def parity(u): return (-1)**sum(x>y for i,x in enumerate(u) for y in u[i+1:])
def std(u): return sum(i==v for i,v in enumerate(u))-1
def chi(u): return 1,parity(u),std(u)
def kern(l,m,u): return F(1)+l*parity(u)+2*m*std(u)
def word(vals,orient):
    h=e
    for x,j in zip(vals,orient): h=mul(h,x if j>0 else inv(x))
    return h
nprod=0
for L in (2,3):
    for orient in product((1,-1),repeat=L):
        # modes chosen to be noncommuting and noncentral, including non-involutions.
        modes=[S[1],S[3],S[4]][:L]; l=[F(1,7),F(2,9),F(1,8)][:L]; m=[F(1,5),F(1,13),F(2,11)][:L]
        # Execute the chain under independent noncentral translated draws; keep all six densities.
        actual={u:F(0) for u in S}
        for vals in product(S,repeat=L):
            p=prod(kern(li,mi,mul(inv(a),g)) for li,mi,a,g in zip(l,m,modes,vals))/6**L
            actual[word(vals,orient)]+=p
        center=word(modes,orient)
        for u in S:
            assert 6*actual[u]==kern(prod(l),prod(m),mul(inv(center),u)); nprod+=1
        # Average all free internal-site gauges of path, keeping its oriented product fixed.
        # In oriented representatives gauge-free vertices act as g_i->h_{i-1}g_i h_i^-1.
        for vals in [(S[2],S[3],S[1])[:L],modes]:
            oriented=tuple(x if j>0 else inv(x) for j,x in zip(orient,vals))
            out=set()
            for gs in product(S,repeat=L-1):
                sites=(e,)+gs+(e,)
                edges=tuple(mul(mul(sites[i],oriented[i]),inv(sites[i+1])) for i in range(L))
                out.add(edges)
            assert len(out)==6**(L-1)
            assert all(word(a,(1,)*L)==word(vals,orient) for a in out)
            nprod+=len(out)
# Arbitrary positive endpoint laws and measurable marks, including rare cap weights/conditionings.
nc=0
for u,v,d in product((1,3,1001),(1,4,1003),(F(1,8),F(1,5))):
    L=(F(1,u+1),F(u,u+1)); R=(F(1,v+1),F(v,v+1))
    for T in product((-d,d),repeat=4):
        a=[[L[i]*R[j] for j in range(2)] for i in range(2)]
        z=sum(a[i][j]*(1+T[2*i+j]) for i,j in product(range(2),repeat=2))
        joined=[[a[i][j]*(1+T[2*i+j])/z for j in range(2)] for i in range(2)]
        tv=sum(abs(joined[i][j]-a[i][j]) for i,j in product(range(2),repeat=2)); assert tv<=2*d/(1-d)
        ex=lambda fn:sum(joined[i][j]*fn(i,j) for i,j in product(range(2),repeat=2))
        cov=ex(lambda i,j:(2*i-1)*(2*j-1))-ex(lambda i,j:2*i-1)*ex(lambda i,j:2*j-1)
        assert abs(cov)<=3*tv
        nc+=1
print(f'PASS independent: {nt} coefficientwise Turan/Vandermonde identities; {nprod} S3 oriented translated-string convolutions/orbit sizes; {nc} exact joined cap laws.')
