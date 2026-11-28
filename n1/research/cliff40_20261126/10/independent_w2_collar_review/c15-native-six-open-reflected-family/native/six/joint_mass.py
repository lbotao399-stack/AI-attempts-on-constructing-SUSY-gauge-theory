from pathlib import Path
p=Path(__file__).resolve().parent
src=(p/'a_base.py').read_text().split('basew=weights[0]')[0]
exec(compile(src,'<same original connected Pf nodal weight>','exec'))
from coupled_moments import z
from decimal import Decimal,localcontext,ROUND_FLOOR
a0=F(956,1000);a1=F(993,1000)
assert 4*(1-a0**2)<F(3,5)**2 and 4*(1-a1**2)>F(1,5)**2
pfcoef=[sum(tod(Ai[i,j])*Pnode[j] for j in range(19)) for i in range(19)]
pfcoeferr=[sum(abs(tod(Ai[i,j])) for j in range(19))*epf for i in range(19)]
d0=1-a0*a0
R=F(10092,10000)
pl=F(0)
for (i,j,k),a,e in zip(basis,pfcoef,pfcoeferr):
    if not k:
        pl+=min((a-e)*v for v in (a0**(i+j),a1**(i+j)))
    else:
        pl-=(abs(a)+e)*d0**k
assert pl>F(9,10)
def sqlo(x):
 n,d=x.numerator,x.denominator
 return F(isqrt(n*10**68//d),10**34)
lo=1912;hi=1986
with localcontext() as cx:
 cx.prec=46;cx.rounding=ROUND_FLOOR
 def de(a):return Decimal(a.numerator)/Decimal(a.denominator)
 arc=[de(sqlo(1-F(i+1,2000)**2)) for i in range(lo,hi)]
 tot=Decimal(0)
 for x,i in enumerate(range(lo,hi)):
    a=Decimal(i)/2000
    for y,j in enumerate(range(i,hi),i-lo):
        b=Decimal(j)/2000
        Q=40*(a+b)+8*a*b
        p0=s=Decimal(1)
        for k0 in range(1,225):
            p0=p0*Q/k0;s+=p0
        tot+=s*arc[x]*arc[y]*(1 if x==y else 2)
 val=F(tot/2000**2)*F(636,1000)**2*pl
D=iq(Pnode,weights[0],epf)[1]*z
rho=val/(D*R)
assert rho>F('.29')
print('actual restricted scalar square actual-Pf lower bound',float(pl))
print('true six-open probability that BOTH new angles in nonflat annuli',float(rho))

