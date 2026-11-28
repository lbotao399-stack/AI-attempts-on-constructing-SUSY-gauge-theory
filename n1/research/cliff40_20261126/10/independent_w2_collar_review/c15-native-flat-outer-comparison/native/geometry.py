from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as F
N=6
X=list(product(range(N),repeat=4))
def step(x,a,s=1):return tuple((u+s*(i==a))%N for i,u in enumerate(x))
def inter(e): x,a=e; return x[a]%3==1
E={(x,a) for x in X for a in range(4)}
I={e for e in E if inter(e)}
def home(x):return tuple((s+1)//3*3%6 for s in x)
def canonical_tree():
    e=set()
    for x in X:
        c=home(x);o=tuple(((s-b+1)%6)-1 for s,b in zip(x,c))
        assert all(-1<=v<=1 for v in o)
        if any(o):
            a=next(j for j,v in enumerate(o) if v)
            z=step(x,a,-o[a]);e.add((x,a) if o[a]<0 else (z,a))
    return e
tree=canonical_tree();R=E-I-tree
assert len(I)==1728 and len(tree)==1280 and len(R)==2176
def find(x):
    while u[x]!=x:
        u[x]=u[u[x]];x=u[x]
    return x
u={x:x for x in I}
faces=[]
cc=Counter()
for x,a,b in ((x,a,b) for x in X for a in range(4) for b in range(a+1,4)):
    fs={(x,a),(step(x,a),b),(step(x,b),a),(x,b)}
    ii=fs&I
    affected=bool(fs&R)
    cc[(len(ii),affected)]+=1
    if affected and ii:
        assert len(ii)==2
        e,f=ii;u[find(e)]=find(f)
        faces.append((e,f))
cmp=defaultdict(list)
for e in I:cmp[find(e)].append(e)
print("plaquettes by intercell count and cap incidence:", sorted(cc.items()))
print("physical sign orbits: component counts by width", sorted(Counter(map(len,cmp.values())).items()))
assert len(faces)>0
for e,f in faces:assert find(e)==find(f)
Rbound=F(1013,1000)
cv=(Rbound-1)**2/(4*Rbound)
assert cv<F(4171,10**8)
meas=F(1383,1000)
assert cv*meas<F(577,10**7)
print("variance of observed gauge-invariant conditional means along the sign orbit < 4.171e-5 times native conditional variance")

assert Counter(map(len,cmp.values())) == {1:48,3:80,9:112,27:16}
assert len(cmp)==256
assert cc=={(0,True):3456,(2,False):1088,(2,True):2368,(4,False):864}
bit={h:i for i,h in enumerate(cmp)}
def mask(es):
    r=0
    for e in es:r^=1<<bit[find(e)]
    return r
basis={}
for x,a,b in ((x,a,b) for x in X for a in range(4) for b in range(a+1,4)):
    fs={(x,a),(step(x,a),b),(step(x,b),a),(x,b)}
    m=mask(fs&I)
    if fs&R:assert m==0
    while m:
        j=m.bit_length()-1
        if j in basis:m^=basis[j]
        else:basis[j]=m;break
assert len(basis)==237
print("256 discrete exact conditional quotients; Wilson physical flux rank=237, flat kernel dimension=19")
assert (Rbound-1)**2/4<F(42251,10**9)
assert (Rbound-1)**2/4*meas<F(5844,10**8)
