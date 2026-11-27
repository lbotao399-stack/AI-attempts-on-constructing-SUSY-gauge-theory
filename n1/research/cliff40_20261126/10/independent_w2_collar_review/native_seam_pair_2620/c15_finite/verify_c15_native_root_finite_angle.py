from itertools import permutations,product
from fractions import Fraction as F
from collections import Counter
RR=21; N=6; L=3; J=4
ys=list(range(-RR,RR+1)); nn=len(ys)
w={v:F(n,3**J) for v,n in Counter(map(sum,product((-1,0,1),repeat=J))).items()}
others=(1,2,3)
def f(t): return (t-2)//6
def B(c,mean):
    def X(g):return sum(p*g(v) for v,p in w.items()) if mean else g(0)
    b0=F(sum(f(c[0]+y) for y in ys),nn)-X(lambda v:f(c[0]+v))
    out=F(0)
    for p in permutations(range(4)):
        earlier=set(p[:p.index(0)])
        a=b0
        for j in others:
            a*=F(sum((c[j]+y)%6==0 for y in ys),nn) if j in earlier else X(lambda v:int((c[j]+v)%6==0))
        out+=a
    return out/24
def jet(axis,c):
    d=list(c);d[axis]+=3;d=tuple(d)
    E=F(0)
    if axis==0:
        E=sum(p*(f(c[0]+v+3)-f(c[0]+v)) for v,p in w.items())
        for j in others:E*=sum(p for v,p in w.items() if (c[j]+v)%6==0)
    return B(c,False)-B(c,True)+E-B(d,False)+B(d,True)
JETS={(i,c):jet(i,c) for i,c in product(range(4),product((0,3),repeat=4))}
def flip(c,i):return tuple((x+3)%6 if j==i else x for j,x in enumerate(c))
assert all(JETS[i,c]+JETS[i,flip(c,i)]==0 for i,c in JETS if i)
assert sum(v for (i,c),v in JETS.items() if i==0)==F(1,27)
L1=sum(abs(v) for v in JETS.values())
Q=sum(v*v for v in JETS.values())
assert L1==F(701492701,521645427)
assert Q==F(46885682408396120590495,433837531513297386408267)
cut=F(1,512*43**8)
zt=F(693147180560,10**12)
curv=zt*Q+zt**2*L1**2
assert curv<F(95,100)
for t in (cut/8,cut/9):
    assert 7*t<cut and (176*43**4*21+7)*t<F(1,10**5)
    assert (14+7*F(1,3*10**10))/(1-F(1,3*10**10))<15
    assert 2*F(22**3,3)+F(66**3,6)<60000
    assert curv/2+zt*64*60000*t<F(1,2)
    assert -F(1817,100000)<-F(1816,100000)-t/2
    assert -F(428,100000)+t/2<-F(427,100000)
    print('native t',float(t),'negative log bound endpoints',float(-F(1817,100000)*t),float(-F(427,100000)*t))
print('PASS: exact 64 jets, native normalized curvature bound, two finite-angle Kbar ratios')
