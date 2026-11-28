from fractions import Fraction as F
from itertools import permutations,product
Q=[F(0)]*3
forest=[F(0)]*3
n=0
for x in product((-1,0,1), repeat=4):
    directions=tuple((i,s) for i,s in enumerate(x) if s)
    words=tuple(permutations(directions))
    ms=[F(0)]*3
    for word in words:
        # A monotone shortest path touches the exceptional oriented link exactly if it begins with it.
        R=(-1,-1,1) if word and word[0]==(0,1) else (1,1,1)
        for j in range(3): ms[j]+=F(R[j],len(words))
        n+=1
    for j in range(3):
        Q[j]+=ms[j]**2/81
        forest[j]+=F(1,81)
    if x==(1,1,0,0): assert ms==[0,0,1]
assert forest==[1,1,1] and Q[0]==Q[1] and 0<Q[0]<1 and Q[2]==1
print(f'81 sites, {n} shortest paths; centered Q Q^T diagonal: {list(map(str,Q))}; forest: {forest}')
