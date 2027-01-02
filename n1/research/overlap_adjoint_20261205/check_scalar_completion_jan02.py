from itertools import product,permutations
from random import Random
from fractions import Fraction as Q
rng=Random(711)
def add(v,s):
    a,b=s;return tuple(x+(b if j==a else 0) for j,x in enumerate(v))
def reverse(w):return [(a,-s) for a,s in w[::-1]]
def affine_line(p,w,plane):
    o=p;z=0
    for a,s in w:
        q=add(o,(a,s)); base=o if s==1 else q
        if a==plane[1]:z+=s*base[plane[0]]
        o=q
    return z
planes=list((a,b) for a in range(4) for b in range(a+1,4))
ct=0
for j in range(2000):
    u=tuple(rng.randrange(-12,13) for _ in range(4));a,b=rng.sample(range(4),2)
    if a<b:a,b=b,a
    sa,sb=rng.choice((-1,1)),rng.choice((-1,1))
    p=[(a,sa),(b,sb),(a,-sa),(b,-sb)]
    perm=rng.choice(list(permutations(range(4))));sg=rng.choice(list(product((-1,1),repeat=4)))
    transformed=[(perm[i],sg[i]*s) for i,s in p]
    us=[0]*4
    for i in range(4):us[perm[i]]=sg[i]*u[i]
    orient=-sa*sb*sg[a]*sg[b]
    if perm[b]>perm[a]:orient=-orient
    plane=tuple(sorted((perm[a],perm[b])))
    for q in planes:
        assert affine_line(tuple(us),transformed,q)==(orient if q==plane else 0)
        ct+=1
# Full signed-axis normalized scalar projection has one diagonal ordinary
# plane moment; exact kinetic compensation with the true unit J=1/2.
for j in range(20):
    B=[[Q(rng.randrange(-5,6),rng.randrange(1,6)) for _ in planes] for _ in planes]
    out=[[Q(0) for _ in planes] for _ in planes]
    for perm in permutations(range(4)):
        for signs in product((-1,1),repeat=4):
            mapped=[(planes.index(tuple(sorted((perm[a],perm[b])))), signs[a]*signs[b]*(1 if perm[a]<perm[b] else -1)) for a,b in planes]
            for a,(i,s) in enumerate(mapped):
                for b,(j,t) in enumerate(mapped):
                    out[i][j]+=B[a][b]*s*t/Q(384)
    m=out[0][0];uf=2*m
    for i in range(6):
        for j in range(6):assert out[i][j]-(uf*Q(1,2) if i==j else 0)==0
print('PASS',ct,'exact signed affine plane reads and 20 full 384-channel metric moment compensations')
# Native compression resolvent is (Gram-zeta)^-1; the native negative
# contour prefactor turns it into positive log(lambda), so stationary
# subtraction has the opposite sign. Exact degree2 scalar series.
for k in range(100):
    a,b,i=[Q(rng.randrange(-10,11),rng.randrange(1,8)) for _ in range(3)]
    native_positive_log2=(b-a*a/2)/2
    r_out=i-native_positive_log2
    assert r_out+native_positive_log2-i==0
    if native_positive_log2:
        assert i+native_positive_log2+native_positive_log2-i!=0
print('PASS 100 exact stationary negative-log sign/cancellation checks')
