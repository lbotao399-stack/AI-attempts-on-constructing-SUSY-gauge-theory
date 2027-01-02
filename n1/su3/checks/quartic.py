"""Check the cell fillings and the two-copy identity on a hard-support example."""
from itertools import product
from fractions import Fraction as F

tree, solved, free = set(), set(), set()
for site in product(range(3), repeat=4):
    word = [a for a in range(4) for _ in range(site[a])]
    for mu in range(4):
        path = word+[mu]
        edge = site,mu
        if site[mu] < 2:
            cost = 0
            while any(a>b for a,b in zip(path,path[1:])):
                i = next(i for i,(a,b) in enumerate(zip(path,path[1:])) if a>b)
                path[i],path[i+1]=path[i+1],path[i]
                cost += 1
            assert cost <= 6-2*mu
            (tree if not cost else free).add(edge)
        else:
            cost = 0
            for n in range(3):
                i=path.index(mu,n)
                cost += i-n
                path.insert(n,path.pop(i))
            assert path == [mu]*3+[a for a in word if a!=mu] and cost<=18
            (solved if not cost else free).add(edge)
assert (len(tree),len(solved),len(free)) == (80,4,240)
assert len(free)*8 == 1920

# Integer weights with a forbidden pair; enumerate every pair, mark and flip.
states = list(product(range(2),repeat=4))
edges=[(0,1),(1,2,3),(3,0)]
def weight(s,X):
    return (1+sum(s[i] for i in X)) * (X!=(0,1) or not(s[0] and s[1]))
def swap(s,t,X):
    return tuple((t if i in X else s)[i] for i in range(4))
def factors(s,t,X):
    return weight(s,X)*weight(t,X)
def density(s):
    return weight(s,edges[0])*weight(s,edges[1])*weight(s,edges[2])
def opening(s,t,X):
    return min(factors(swap(s,t,Y),swap(t,s,Y),X)
               for Y in states_as_sets if Y<=set(X))
states_as_sets=[{i for i,x in enumerate(s) if x} for s in states]
def marked(s,t,marks):
    w=1
    for X,b in zip(edges,marks):
        h=opening(s,t,X)
        w*=factors(s,t,X)-h if b else h
    return w
def components(marks):
    c=[{i} for i in range(4)]
    for X,b in zip(edges,marks):
        if b:
            c=[Y for Y in c if not Y.intersection(X)]+[
                set().union(*(Y for Y in c if Y.intersection(X)))]
    return c
Z=sum(map(density,states))
cov=F(sum(density(s)*s[0]*s[3] for s in states),Z)-F(
    sum(density(s)*s[0] for s in states)*sum(density(s)*s[3] for s in states), Z**2)
connected=0
for s,t in product(states,repeat=2):
    total=0
    for m in product(range(2),repeat=len(edges)):
        w=marked(s,t,m)
        total+=w
        if not w: continue
        for X in components(m):
            assert marked(swap(s,t,X),swap(t,s,X),m)==w
            if {0,3}<=X: connected+=w*(s[0]-t[0])*(s[3]-t[3])
    assert total==density(s)*density(t)
assert cov and F(connected,2*Z**2)==cov
print('OK | 324 direction edges, 1920 free real coordinates, all 2048 marked pairs')
