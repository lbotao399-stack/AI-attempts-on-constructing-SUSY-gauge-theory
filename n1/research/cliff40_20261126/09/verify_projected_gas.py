"""Finite exact tests of the source-overlap component regrouping."""
from itertools import combinations
from fractions import Fraction as F

N=4
pairs=list(combinations(range(N),2))
def subsets(s):
    s=tuple(s)
    return [frozenset(c) for k in range(len(s)+1) for c in combinations(s,k)]
def edges(mask):
    return set(frozenset(p) for i,p in enumerate(pairs) if mask>>i&1)
def connected(s, graph):
    if not s:return False
    reached={next(iter(s))}
    while True:
        ext=reached|{v for e in graph for v in e if e&reached and e<=s}
        if ext==reached:return ext==s
        reached=ext
def parts(s):
    if not s:
        yield ()
        return
    x=min(s)
    for block in subsets(s-{x}):
        b=block|{x}
        for rest in parts(s-b):yield (frozenset(b),)+rest
def test(overlap, conflict):
    for s in subsets(range(N)):
        if any(e<=s for e in conflict):continue
        valid=[]
        for p in parts(s):
            if not all(connected(c,overlap) for c in p):continue
            if any(any(e&c and e&d for e in overlap|conflict) for c,d in combinations(p,2)):continue
            valid.append(p)
        assert len(valid)==1
for i in range(64):
    for j in range(64):
        test(edges(i),edges(j))
print("All 4096 overlap/conflict graph pairs: unique compatible superlabel regrouping PASS")

# Two even Grassmann factors at one internal site: distinct spin slots
# with separate odd spectator tags (keeps signs). Common projection
# gives a surviving invariant despite individual projections vanishing.
def wedge(a,b):
    out={}
    for x,c in a.items():
        for y,d in b.items():
            if x&y:continue
            swaps=sum((y&((1<<i)-1)).bit_count() for i in range(x.bit_length()) if x>>i&1)
            out[x|y]=out.get(x|y,F(0))+(-1)**swaps*c*d
    return {k:v for k,v in out.items() if v}
def project(a):
    out={}
    for mask,c in a.items():
        x=[i for i in range(3) if mask>>i&1]
        y=[i for i in range(3,6) if mask>>i&1]
        if not x and not y:out[mask]=out.get(mask,F(0))+c
        elif len(x)==len(y)==1 and x[0]==y[0]-3:
            for i in range(3):
                m=(mask&~63)|(1<<i)|(1<<(i+3))
                out[m]=out.get(m,F(0))+c/3
        elif len(x)+len(y)==1 or (len(x)==len(y)==1):pass
        else:raise AssertionError("fixture only")
    return {k:v for k,v in out.items() if v}
w1={(1<<0)|(1<<6):F(1)}
w2={(1<<3)|(1<<7):F(1)}
assert project(w1)==project(w2)=={}
p=project(wedge(w1,w2))
assert len(p)==3 and set(p.values())=={F(-1,3)}
print("Joint even-factor Haar projection:",p,"; separate projection vanishes: negative control PASS")

# Exact mixed Taylor coefficient of the positive tree majorant Gamma/(1-c Gamma).
import sympy as sp
c,a,b,d,e,x,y=sp.symbols('c a b d e x y')
Gamma=a+b*x+d*y+e*x*y
majorant=Gamma/(1-c*Gamma)
at0={x:0,y:0}
assert sp.simplify(majorant.subs(at0)-a/(1-c*a))==0
assert sp.simplify(sp.diff(majorant,x).subs(at0)-b/(1-c*a)**2)==0
assert sp.simplify(sp.diff(majorant,x,y).subs(at0)-e/(1-c*a)**2-2*c*b*d/(1-c*a)**3)==0
print("Marked regrouping mixed Taylor coefficient: exact symbolic PASS")
