"""Exact geometry/finite budgets of the original first-block MGF; no numerical probability theorem."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

o=(0,)*4
def walk(v,step):
    d=abs(step)-1
    return tuple(a+(1 if step>0 else -1)*(i==d) for i,a in enumerate(v))
def inverse(word):
    return [(v,ax,-s) for v,ax,s in reversed(word)]
def edges(word,v=o):
    rows=[]
    for s in word:
        w=walk(v,s)
        rows.append((v if s>0 else w,abs(s)-1,1 if s>0 else -1))
        v=w
    return rows,v
def reduce(w):
    out=[]
    for x in w:
        if out and out[-1][:2]==x[:2] and out[-1][2]==-x[2]:
            out.pop()
        else:
            out.append(x)
    return out

def fill(row):
    initial,end=edges(row); assert end==o
    factors=[]; marks=[]
    while row:
        kill=next((j for j in range(len(row)-1) if row[j]==-row[j+1]),None)
        if kill is not None:
            row=row[:kill]+row[kill+2:]
            continue
        j=next(j for j in range(len(row)-1) if abs(row[j])>abs(row[j+1]))
        a,b=row[j:j+2]; h,base=edges(row[:j])
        first,corner2=edges([a,b],base); alt,corner3=edges([b,a],base)
        assert corner2==corner3
        loop=first+inverse(alt)
        coords=[v for v,ax,s in loop]+[walk(v,ax+1) for v,ax,s in loop]
        lo=tuple(min(v[i] for v in coords) for i in range(4))
        axes=tuple(sorted([abs(a)-1,abs(b)-1]))
        canon,_=edges([axes[0]+1,axes[1]+1,-axes[0]-1,-axes[1]-1],lo)
        assert set(loop)==set(canon) or set(loop)==set(inverse(canon))
        marks.append((tuple(v%3 for v in lo),axes))
        factors+=h+loop+inverse(h)
        row=row[:j]+[b,a]+row[j+2:]
    assert reduce(initial)==reduce(factors)
    return marks

weighted=Counter(); hist=Counter(); count=0
for offset in product(range(3),repeat=4):
    stem=[i+1 for i in range(4) for _ in range(offset[i])]
    for ax in range(4):
        marks=fill(stem+[ax+1]*3+[-s for s in reversed(stem)]+[-ax-1]*3)
        for face in marks:
            weighted[face]+=len(marks)
        hist[len(marks)]+=1
        count+=len(marks)
assert sum(hist.values())==324 and max(hist)==18 and max(weighted.values())==1134
fine=Counter()
for v in product(range(3),repeat=4):
    for p in combinations(range(4),2):
        thin=int(all(v[j]==0 for j in range(4) if j not in p))
        fine[(v,p)]=45*thin+120*F(weighted[(v,p)],81)
assert max(fine.values())<=1725 and 4*18*81+9==5841
nshift=0
for L in range(3,32):
    for i,j in product(range(L),repeat=2):
        valid=[r for r in range(3) if (i+1-r)%L and (j+1-r)%L]
        assert valid
        nshift+=1

# Cancel M (t=0), aligned, antipodal and nontrivial pairs with rational norms.
qs=[(F(1),0,0,0),(-F(1),0,0,0),(0,F(1),0,0),(F(3,5),F(4,5),0,0),
    (F(1,2),F(1,2),F(1,2),F(1,2)),(F(5,13),0,-F(12,13),0)]
dot=lambda u,v: sum(x*y for x,y in zip(u,v))
nedge=0
for T,V,p in product(qs,repeat=3):
    for f in (F(-1),F(-2,3),F(0),F(5,9),F(1)):
        m=tuple(f*x for x in p); t=abs(f)
        assert 1-dot(V,T)<=2*(t-dot(V,m))+4*(1-dot(T,m))
        nedge+=1
ninterp=0
for c,C in product(range(1,24),range(60)):
    t=F(c,2*(C+c)); assert (1-t)*(-c)+t*C==-F(c,2)
    lamb=t/2; eta=lamb/12; theta=min(F(1,120),eta/1725)
    assert 0<theta and 60*theta<=F(1,2) and 1725*theta<=eta
    ninterp+=1
print("PASS",sum(hist.values()),"actual rows,",count,"noncommuting insertions;",
      "max row",max(hist),"weighted column",max(weighted.values()),"actual total column max",max(fine.values()),
      ";",nshift,"three-shift cases;",nedge,"rational quaternion cases;",ninterp,"tilt budgets.")
