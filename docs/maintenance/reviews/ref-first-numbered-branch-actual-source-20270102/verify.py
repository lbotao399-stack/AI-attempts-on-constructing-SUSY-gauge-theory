from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import random
r=random.Random(9281)
checks=0
def clean(p):return {k:v for k,v in p.items() if v}
def wedge(p,q):
    a=defaultdict(complex)
    for A,x in p.items():
        for B,y in q.items():
            if set(A)&set(B):continue
            sign=(-1)**sum(i>j for i in A for j in B)
            a[tuple(sorted(A+B))]+=sign*x*y
    return clean(a)
def mul(ps):
    a={():1}
    for p in ps:a=wedge(a,p)
    return a
def raw_mark(x,odd,sub):
    if odd:return {(12*x+sub,):1}
    base=12*x+6*sub
    return dict([ ((),-6) ]+[((base+i,base+i+1),2) for i in (0,2,4)])
def center(p):
    # Original phase i^degree, same site pair contact on consecutive
    # paired slots, then ordinary reverse of survivors.
    out=defaultdict(complex)
    for A,v in p.items():
        y=v*(1j**len(A))
        pairs=[i for i in A if i%2==0 and i+1 in A]
        for chosen in product([0,1],repeat=len(pairs)):
            rm={j for z,i in zip(chosen,pairs) if z for j in (i,i+1)}
            B=tuple(i for i in A if i not in rm)
            out[B]+=y*(-1)**sum(chosen)*(-1)**(len(B)*(len(B)-1)//2)
    return clean(out)
def raw_block(markers):
    sites=list(dict.fromkeys(x for x,_,_ in markers))
    groups=[[(i,m) for i,m in enumerate(markers) if m[0]==x] for x in sites]
    odd=[i for g in groups for i,m in g if m[1]]
    sign=(-1)**sum(i>j for k,i in enumerate(odd) for j in odd[k+1:])
    p=mul([center(mul([raw_mark(*m) for i,m in g])) for g in groups[::-1]])
    return clean({A:v*sign for A,v in p.items()})
for _ in range(180):
    markers=[(r.randrange(3),r.randrange(2),0) for i in range(r.randrange(8))]
    markers=[(x,o,r.randrange(12 if o else 2)) for x,o,_ in markers]
    assert raw_block(markers)==center(mul([raw_mark(*m) for m in markers]))
    checks+=1
for x in range(3):
    for u in (0,1):
        assert center(raw_mark(x,False,u)).get((),0)==0
        checks+=1
# Independent exact whole Clifford symbol recurrence then mode
# compression. Signed letters encode (mode,remove).
def car_symbol(w):
    p={():F(1)}
    for a in w[::-1]:
        new=defaultdict(F)
        for A,v in p.items():
            if a not in A:
                new[tuple(sorted((a,)+A))]+=v*(-1)**sum(a>x for x in A)
            for i,b in enumerate(A):
                if a==(b[0],not b[1]):
                    new[A[:i]+A[i+1:]]+=v*F((-1)**i,2)
        p=clean(new)
    return p
trans={'0':('0','0'),'I':('c','r'),'c':('0','cr'),'r':('rc','0'),'cr':('c','0'),'rc':('0','r')}
def local_word(x,w):
    state='I'
    for c in w:state=trans[state][int(c)]
    if state=='0':return {}
    return car_symbol([(x,c=='r') for c in state if c!='I'])
def mode_symbol(w):
    modes=list(dict.fromkeys(x for x,_ in w))
    pos=[i for x in modes for i,(y,_) in enumerate(w) if x==y]
    sign=(-1)**sum(i>j for k,i in enumerate(pos) for j in pos[k+1:])
    return clean({A:v*sign for A,v in mul([local_word(x,[c for y,c in w if y==x]) for x in modes]).items()})
rho=F(2); q=rho+1/(2*rho)
for _ in range(2400):
    w=[(r.randrange(4),bool(r.randrange(2))) for i in range(r.randrange(17))]
    a=car_symbol(w);b=mode_symbol(w)
    assert a==b
    assert sum(abs(v)*rho**len(A) for A,v in a.items())<=q**len(w)
    checks+=2
# Actual ordered old basis term sign/provenance: disjoint union
# and canonical sign; empty original occurrence still in choice.
for _ in range(350):
    bases=[tuple(sorted(r.sample(range(5),r.randrange(4)))) for i in range(4)]
    p=mul([{B:1} for B in bases]); flat=sum((list(B) for B in bases),[])
    if len(flat)!=len(set(flat)):
        assert p=={}
    else:
        assert p=={tuple(sorted(flat)):(-1)**sum(i>j for k,i in enumerate(flat) for j in flat[k+1:])}
    checks+=1
print(f'PASS {checks} actual raw reversal/contact, comparison CAR/radius, old basis provenance checks')
