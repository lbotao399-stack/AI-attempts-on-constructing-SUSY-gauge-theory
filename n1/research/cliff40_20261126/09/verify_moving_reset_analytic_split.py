from fractions import Fraction as Q
from random import Random
r=Random(208143)
for _ in range(500):
    n=r.randrange(2,12); ws=[Q(r.randrange(1,10)) for i in range(n)]; fs=[Q(r.randrange(-100,101),11) for i in range(n)]; k=r.randrange(1,n)
    z=sum(ws); p=sum(ws[k:])/z; qm=sum(w*f for w,f in zip(ws[:k],fs[:k]))/sum(ws[:k]); tail=sum(w*f for w,f in zip(ws[k:],fs[k:]))/z
    allv=sum(w*f for w,f in zip(ws,fs))/z; d=tail-p*qm
    assert allv==qm+d and abs(d)<=2*max(map(abs,fs))*p
for k in range(2,100):
    # exact rational Cauchy count factor when r/R=1/(4(1+m))
    m=k; x=Q(1,4*(1+m)); assert (1-x)**(-m)<Q(3,2)
print('PASS 500 exact same-law cut split/rare amplitude +98 multivariate Taylor factor controls')
