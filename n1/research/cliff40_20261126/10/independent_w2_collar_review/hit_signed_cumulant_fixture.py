"""Exact signed overlap coefficients and shared-bad-mode countercontrols."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial

def subsets(S):
    S=tuple(S)
    for k in range(len(S)+1):
        yield from combinations(S,k)
def connected(n,E):
    V={0}
    for _ in range(n):
        V|={b for a,b in E if a in V}|{a for a,b in E if b in V}
    return len(V)==n
def ursell(n,edges):
    G=[E for E in subsets(edges) if connected(n,E)]
    return sum((-1)**len(E) for E in G),sum(len(E)==n-1 for E in G)
def partitions(seq):
    if not seq:
        yield []
        return
    i,*rest=seq
    for p in partitions(rest):
        yield [[i],*[b[:] for b in p]]
        for j in range(len(p)):
            q=[b[:] for b in p]
            q[j].append(i)
            yield q
def cumulant(n,moment):
    k=F(0)
    for p in partitions(list(range(n))):
        term=F((-1)**(len(p)-1)*factorial(len(p)-1))
        for T in p: term*=moment(T)
        k+=term
    return k
def gas_moment(T,E):
    return int(not any(a in T and b in T for a,b in E))
graphs={"path3":(3,[(0,1),(1,2)]),"triangle":(3,list(combinations(range(3),2))),
        "cycle4":(4,[(0,1),(1,2),(2,3),(0,3)]),"clique4":(4,list(combinations(range(4),2)))}
for name,(n,E) in graphs.items():
    direct,trees=ursell(n,E)
    log_coefficient=cumulant(n,lambda T: gas_moment(T,E))
    assert direct==log_coefficient
    print(name,"signed coefficient",direct,"tree count",trees)
assert [ursell(*x) for x in graphs.values()]==[(1,1),(2,3),(-3,4),(-6,16)]

p=F(1,97)
# A shared Bernoulli B selects a sector; eps_i are independent Rademachers.
assert cumulant(2,lambda T: p)==p*(1-p)>0   # separate labels B, B
assert cumulant(3,lambda T: p)==p*(1-p)*(1-2*p)>0
assert cumulant(2,lambda T: F(0))==0       # distinct B eps_i
assert cumulant(2,lambda T: p)==p*(1-p)>0  # (B eps_i)^2 for each i
# Repeat each local mark twice: mean products on a block are p only
# if each marked index occurs even times, else zero.
sites=[0,0,1,1]
def repeated_moment(T):
    return p if all(sum(sites[i]==j for i in T)%2==0 for j in (0,1)) else F(0)
assert cumulant(4,repeated_moment)==p*(1-p)
# A three-node disconnected hard-core graph gives zero mixed coefficient,
# but the normalized same weighted shared-bad histories do not.
assert ursell(3,[(0,1)])==(0,0)
assert cumulant(3,lambda T: gas_moment(T,[(0,1)]))==0
print("shared-B pair",p*(1-p),"triple",p*(1-p)*(1-2*p),
      "distinct centered pair",0,"repeated local two-site fourth order",cumulant(4,repeated_moment))
