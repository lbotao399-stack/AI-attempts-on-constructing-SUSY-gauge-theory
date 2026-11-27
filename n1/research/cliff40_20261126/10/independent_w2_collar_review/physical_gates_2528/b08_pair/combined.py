from fractions import Fraction as F
from pathlib import Path
import importlib.util,json,os
from collections import defaultdict
root=Path(__file__).parent
def load(f,reverse):
    if reverse:os.environ['B08_REFLECTED']='yes'
    else:os.environ.pop('B08_REFLECTED',None)
    mod=importlib.util.spec_from_file_location('s',f)
    x=importlib.util.module_from_spec(mod);mod.loader.exec_module(x)
    return x
N=36; V=N**4
base=load(root/'face.py',False); refl=load(root/'face.py',True)
prev=root/'source_prior'/'face.py'
pbase,prefl=load(prev,False),load(prev,True)
def coeff(x,proj,kind):
    init=defaultdict(F)
    ts=[(12,F(1))] if kind=='c' else [(11,F(-1,2)),(13,F(1,2))]
    for t,coef in ts:
        for dx,cl in x.arms[t].items():
            for a,u in x.deck(cl,kind):
                for b in (0,1,2,4,8):
                    for c,v in x.deck(x.source,'c'):
                        z,k=x.gp((proj,a,b,c))
                        if not z:init[t,dx,b]-=coef*4*k*u*v
    return init
for i in (0,1):
    for f in ('c','tau','r'):
        x,y=coeff(base,i,f),coeff(pbase,i,f)
        assert all(x[k]==y[k] for k in set(x)|set(y))
        x,y=coeff(refl,i,f),coeff(prefl,i,f)
        assert all(x[k]==F(4,5)*y[k] for k in set(x)|set(y))
    x,y=coeff(base,i,'tau'),coeff(refl,i,'tau')
    assert all(y[k]==-F(4,5)*x[k] for k in set(x)|set(y))
boxes=[]
for s in ('forward.out','reflected.out'):
    z=json.loads((root/s).read_text().splitlines()[-1])
    boxes.append({k:[tuple(F(t) for t in ab) for ab in v] for k,v in z.items()})
def ave(a,b):return ((a[0]+b[0])/2,(a[1]+b[1])/2)
def times(a,b):
    z=[x*y for x in a for y in b];return min(z),max(z)
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def expand(x,e):return x[0]-e,x[1]+e
a,b=boxes
r=[ave(x,y) for x,y in zip(a['r'],b['r'])]
c=[ave(x,y) for x,y in zip(a['c'],b['c'])]
t=[tuple(v/10 for v in z) for z in a['tau']]
eta=F(1,12*V);g=F(1,8000)
assert F(1,2*N*N)-eta>g
C=4*216*(2*48*12*2/g+144*32/g**2)
e=F(3,10**10); assert C*F(1,10**24)<e
for slope in (F(0),e):
    r1,r2=[expand(x,slope) for x in r]
    c1,c2=[expand(x,slope) for x in c]
    t1,t2=[expand(x,slope) for x in t]
    P=minus(times(r2,t1),times(r1,t2))
    D=minus(times(c1,t2),times(c2,t1))
    assert P[0]>F(1,10**11) and D[0]>F(1,10**8) and t2[0]>F(2,10**7)
    print('averaged domain P,D (outward raw computed)',tuple(map(float,P)),tuple(map(float,D)))
print('PASS true matched-AP R24 positive union NOT cancelled')
