from fractions import Fraction as F


def mul(a,b,n):
    c=[F(0)]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<=n:
                c[i+j]+=x*y
    return c

# Work in F_p, using a primitive 2n root and keeping the formal holonomy
# variable s scalar. Derivatives are wrt s; convert to adjoint angle.
p=1009
count=0
for L in (3,9,27):
  gamma=F(1,8*{3:1,9:2,27:3}[L]*L**4*(L-1))
  for m in (-gamma,F(0),gamma):
    a=1+m;c=F(L-1,2*L)
    A=sum(F(L-j,L**2)*a**(L-1-j) for j in range(L))
    B=sum(F(j,L**2)*a**(L-1-j) for j in range(1,L))
    C0=c*a**L+A; C1=B-c
    assert (C1 == 0)==(m==0)
    assert abs(C1/C0)<F(1,400)
    f=lambda x: x.numerator*pow(x.denominator,-1,p)%p
    for n in (2,3,4,6,7,8,9):
        root=next(k for k in range(2,p) if pow(k,n,p)==p-1 and len({pow(k,2*j+1,p) for j in range(n)})==n)
        coeff=[F(1)]
        for j in range(n):
            coeff=mul(coeff,[F(f(C0)),F(f(C1)*pow(root,2*j+1,p)%p)],n)
        coeff=[f(x) for x in coeff]
        r=f((-C1/C0)**n)
        assert coeff==[f(C0**n)]+[0]*(n-1)+[f(C0**n)*r%p]
        value=sum(coeff)%p
        if not value: continue
        dp=sum(j*b for j,b in enumerate(coeff))%p
        ddp=sum(j*(j-1)*b for j,b in enumerate(coeff))%p
        # d_theta^2 log P(exp(i theta/n)) = n^-2 times -(P'+P'')/P +(P'/P)^2.
        th2=(-(dp+ddp)*pow(value,-1,p)+(dp*pow(value,-1,p))**2)%p
        assert -4*th2*pow(n*n,-1,p)%p == 4*r*pow((1+r)**2,-1,p)%p
        count+=1
assert F(4)/(1-F(1,400))**2<5
print(count, 'exact AP roots and independent derivative replays; 9 cap/sign invoices')
