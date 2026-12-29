#!/usr/bin/env python3
from itertools import combinations
E=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def roster(x,i):return {(z,min(i,j),max(i,j)) for j in range(4) if j!=i for z in (x,sub(x,E[j]))}
links=[(tuple(-a-b for a,b in zip(E[i],E[(i+1)%4])),i) for i in range(4)]
R=[roster(x,i) for x,i in links]
for i,(x,d) in enumerate(links):assert (x,min(d,(d+1)%4),max(d,(d+1)%4)) in R[i] and len(R[i])==6
for A,B in combinations(R,2):assert not A&B
print('PASS 4 target memberships, 6 exact disjoint incident roster pairs')
