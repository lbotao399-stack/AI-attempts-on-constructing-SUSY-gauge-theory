
from ast import parse, literal_eval
from fractions import Fraction
from collections import defaultdict
from itertools import product
from functools import lru_cache
from math import lcm
import hashlib, time
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
source = Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(b'blob %d\0'%len(source)+source).hexdigest() == '82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a'
tables={}
for stmt in parse(source).body:
    if hasattr(stmt,'targets') and len(stmt.targets)==1 and getattr(stmt.targets[0],'id',None) in ('SOURCE','D_CHIRAL','CHIRAL','MASS','MASSBAR'):
        tables[stmt.targets[0].id]=literal_eval(stmt.value)
KIND=dict(J=(2,1), K=(1,2), R=(1,1), f=(0,0), g=(0,0), T=(2,2),e=(1,0),E=(0,1),
          p=(0,0),q=(0,0),F=(0,0),G=(0,0),c=(1,0),C=(0,1))
ODD=set('JKeEcC')
def rows(table):
    for item in table.replace('\n',' ').split(';'):
        head,tail=item.strip().split('|')
        yield head, {int(k):Fraction(v) for k,v in (z.split(':') for z in tail.split())}
@lru_cache(None)
def matchings(k):
    if k==0: return ((),)
    return tuple(((0,i),)+tuple((x+1,y+1) for x,y in a)+tuple((x+i+1,y+i+1) for x,y in b) for i in range(1,k,2) for a in matchings(i-1) for b in matchings(k-i-1))
@lru_cache(None)
def entries(k,m):
    pairs=matchings(k)[m]
    out=[]
    for choices in product((0,1),repeat=len(pairs)):
        a=[0]*k
        for (i,j),b in zip(pairs,choices): a[i],a[j]=b,1-b
        out.append((tuple(a),(-1)**sum(choices)))
    return out
def canonical(vars):
    s=1
    odd=[v for v in vars if v[0] in ODD]
    if len(set(odd))!=len(odd):return None,0
    for i in range(len(odd)):
        for j in range(i+1,len(odd)):
            if odd[i]>odd[j]:s=-s
    return tuple(sorted(vars)),s
def accumulate(poly,vars,coef):
    m,s=canonical(vars)
    if s:
        v=poly.get(m,0)+s*coef
        if v:poly[m]=v
        elif m in poly:del poly[m]
def split(word):
    fields=[(w[-1],len(w)-1) for w in word.split()]
    a=sum(KIND[f][0]+k for f,k in fields)
    b=sum(KIND[f][1]+k for f,k in fields)
    return fields,a,b
def makevars(fields,ia,ib):
    oa=ob=0;vs=[]
    for f,k in fields:
        u,d=KIND[f]
        jet=tuple(sorted(2*ia[oa+i]+ib[ob+i] for i in range(k)))
        vs.append((f,tuple(ia[oa+k:oa+k+u]),tuple(ib[ob+k:ob+k+d]),jet))
        oa+=u+k;ob+=d+k
    return vs
def coefficients(table, rule=False):
    den=lcm(*(v.denominator for h,r in rows(table) for v in r.values()))
    out=defaultdict(dict) if rule else {}
    for h,cs in rows(table):
        name,word=h.split('<') if rule else (None,h)
        fields,a,b=split(word)
        u,d=KIND[name] if rule else (0,0)
        for n,c in cs.items():
            ia_idx,ib_idx=divmod(n,len(matchings(b+d)))
            for ia,sa in entries(a+u,ia_idx):
                for ib,sb in entries(b+d,ib_idx):
                    coef=int(c*den)*sa*sb
                    if rule:
                        # Output indices are lowered with E2, [x,y] = (-1)^x delta(y,1-x).
                        aout=tuple(1-x for x in ia[a:]);bout=tuple(1-x for x in ib[b:])
                        coef*=(-1)**(sum(ia[a:])+sum(ib[b:]))
                        key=(name,aout,bout)
                        accumulate(out[key],makevars(fields,ia,ib),coef)
                    else: accumulate(out,makevars(fields,ia,ib),coef)
    return den,out
def derivvar(v,d): return v[:3]+(tuple(sorted(v[3]+(d,))),)
def derivative(poly,d):
    out={}
    for m,c in poly.items():
        for i,v in enumerate(m):accumulate(out,m[:i]+(derivvar(v,d),)+m[i+1:],c)
    return out
ds, r1 = coefficients(tables['SOURCE'], True)
dc, r2 = coefficients(tables['D_CHIRAL'], True)
assert not set(r1).intersection(r2)
D=lcm(ds,dc)
rules={k:{m:c*(D//ds) for m,c in p.items()} for k,p in r1.items()}
rules.update({k:{m:c*(D//dc) for m,c in p.items()} for k,p in r2.items()})
@lru_cache(None)
def variation(v):
    p=rules.get(v[:3],{})
    for d in v[3]: p=derivative(p,d)
    return p
def vary(poly):
    out={}
    for m,c in poly.items():
        for i,v in enumerate(m):
            if any(z[0]=='T' for j,z in enumerate(m) if j!=i):continue
            for n,d in variation(v).items():
                accumulate(out,m[:i]+n+m[i+1:],c*d)
    return out
def ibp(poly):
    out={}
    for m,c in poly.items():
        eps=[(i,v) for i,v in enumerate(m) if v[0] in 'eE']
        assert len(eps)==1,(m,eps)
        i,v=eps[0]
        if not v[3]: accumulate(out,m,c);continue
        # Extract eps to front: each preceding odd factor flips.
        c*=(-1)**sum(w[0] in ODD for w in m[:i])
        p={m[:i]+m[i+1:]:1}
        for d in v[3]:p=derivative(p,d)
        c*=(-1)**len(v[3])
        for n,f in p.items():accumulate(out,(v[:3]+((),),)+n,c*f)
    return out
print('rule scale',D,'rule monomials',sum(len(p) for p in rules.values()),flush=True)
for name in ('MASS','MASSBAR','CHIRAL'):
    a,p=coefficients(tables[name]); print(name,'scale',a,'action monomials',len(p),flush=True)
    q=vary(p);print(name,'var terms',len(q),flush=True)
    r=ibp(q);print(name,'IBP residual',len(r),list(r.items())[:3],flush=True)
    assert not r, (name, list(r.items())[:3])

# Three mutations in the independent action table. Their failed residuals
# demonstrate that cancellation isn't a missing-field or overquotient bug.
for name, old, new in [('MASS', 'p F|0:1;', 'p F|0:-1;'), ('MASSBAR', 'q G|0:1;', 'q G|0:-1;'), ('CHIRAL','ddp q|0:1;', 'ddp q|0:-1;')]:
    assert tables[name].count(old)==1
    a,p=coefficients(tables[name].replace(old,new,1))
    residual=ibp(vary(p)); assert residual, (name,'mutant survived')
    print('MUTANT REJECTED',name,len(residual),'residual terms')

print('Exact chiral source invariance verified over Q modulo total derivatives; no analytic claim.')
