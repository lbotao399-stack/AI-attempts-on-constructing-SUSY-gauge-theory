from fractions import Fraction as F
from itertools import product
import random
r=random.Random(301)
checks=0
# Store the independent constituent physical key and its numerical value.
# A primitive may have two labels with same endpoint, one zero, and they
# are not discarded from the decoder.
fine=tuple(range(2)); coarse=tuple(range(2))
slots=(('raw',0),('raw',1))+tuple((s,o,i) for s in ('old','cmp') for o in ('p','h') for i in fine)
out=tuple((o,i) for o in ('p','h') for i in coarse)
role={}
for name in ('Pplus','J','Pc','Pminus','P','M0','Mc','Ep','Eh'):
    src,dst=(coarse,fine) if name=='Ep' else ((fine,coarse) if name=='Eh' else (fine,fine))
    for i,j in product(src,dst):
        for k in range(2):
            role[name,i,j,k]=F(r.randrange(-2,3),3)
def leaf(name,i,j):return [(('leaf',(name,i,j,k)),) for k in range(2)]
def one(i,j):return [(('one',i==j),)]
def cre(i,j):
    if j[0]=='raw':
        # transpose Pplus*J: both original directed reads at raw j
        return [p+q for k in fine for p in leaf('Pplus',j[1],k) for q in leaf('J',k,i)]
    if j[1]=='h':return []
    return leaf('Pc',i,j[2]) if j[0]=='old' else one(i,j[2])
def rem(i,j):
    if i[0]=='raw':return leaf('Pminus',i[1],j)
    if i[1]=='p':return []
    return leaf('P',j,i[2]) if i[0]=='old' else one(i[2],j)
def op(i,j):
    if j[0]=='p':
        return [p+q for k in fine for p in leaf('Ep',j[1],k) for q in cre(k,i)]
    return [p+q for k in fine for p in rem(i,k) for q in leaf('Eh',k,j[1])]
def ordered(i,j):
    return [a+b+c for k,l in product(fine,repeat=2) for a in rem(j,k) for b in leaf('M0',k,l) for c in cre(l,i)]+[
        a+b+c for k,l in product(fine,repeat=2) for a in rem(i,k) for b in leaf('Mc',k,l) for c in cre(l,j)]
def pair(i,j):
    a=ordered(i,j)
    if i[0]!=j[0]:return [(1,t) for t in a]
    return [(F(1,2),t) for t in a]+[(F(-1,2),t) for t in ordered(j,i)]
def coeff(w,vals):
    x=F(1)
    for kind,key in w:x*=vals[key] if kind=='leaf' else int(key)
    return x
def check(w):
    global checks
    reads=[key for kind,key in w if kind=='leaf']
    changed={k:(v if k in reads else v+F(7,5)) for k,v in role.items()}
    assert coeff(w,role)==coeff(w,changed)
    checks+=1
for i,j in product(slots,out):
    for w in op(i,j):check(w)
for i,j in product(slots,slots):
    for z,w in pair(i,j):check(w)
    if i[0]==j[0]:
        assert sum((z*coeff(w,role) for z,w in pair(i,j)),F(0))==-sum((z*coeff(w,role) for z,w in pair(j,i)),F(0))
        checks+=1
print(f'PASS {checks} literal open/continued same-side pair read and numerical-agreement checks')
