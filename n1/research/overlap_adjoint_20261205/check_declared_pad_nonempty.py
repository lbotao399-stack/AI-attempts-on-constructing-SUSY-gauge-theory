"""Exact finite periodic centered-parent/positive face adjacency diagnostic."""
from itertools import product
count=0
for L in range(3,20,2):
    h=(L-1)//2
    for m in range(1,10):
        n=L*m
        for y in product(range(m),repeat=4):
            x=tuple(L*t for t in y)
            nodes={x}
            nodes.add(tuple((t+(j==0))%n for j,t in enumerate(x)))
            for d in range(4):
                nodes.add(tuple((t-(j==d))%n for j,t in enumerate(x)))
            for z in nodes:
                assert tuple(((t+h)//L)%m for t in z)==y
                count+=1
print(f"PASS {count} exact centered incident-anchor checks")
