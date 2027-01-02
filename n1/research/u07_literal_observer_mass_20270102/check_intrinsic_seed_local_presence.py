from itertools import combinations, product
def subsets(s):
    return [frozenset(t) for n in range(len(s)+1) for t in combinations(s,n)]
# Type-disjoint original roles. A fixed original selected sector is not
# re-sampled; only a canonical outside completion is formed.
F=frozenset(('f',i) for i in range(2))
N=frozenset(('n',i) for i in range(2))
B=frozenset(('b',i) for i in range(3))
keys=F|N|B
count=0
for selected in subsets(keys):
    for query in subsets(keys):
        yes=selected&query
        completed=(yes&(F|N))|(selected&B)
        assert completed&query==yes
        count+=1
print("PASS exact chosen sector local bit completions:",count)

# Toy finite geometry, not a QFT kernel. Show owner local presence
# characterization even under arbitrary outside Bad changes.
keys=tuple(sorted(keys)); n=len(keys)
def adj(x,y):return 0<abs(keys.index(x)-keys.index(y))<=1
def owner(A,r):
    out={r} if r in A else set()
    while True:
        new=out|{y for x in out for y in A if adj(x,y)}
        if new==out:return frozenset(out)
        out=new
def local_owner(A,C,r):
    return r in C and owner(C,r)==C and C<=A and all(
        y in C for x in C for y in A if adj(x,y))
count=0
all_sub=subsets(keys)
for A,C,r in product(all_sub,all_sub,keys):
    assert local_owner(A,C,r)==(r in C and owner(A,r)==C)
    Q=C|frozenset(y for x in C for y in keys if adj(x,y))
    Btest=(A&Q)|(frozenset(keys)-Q-A)
    assert local_owner(A,C,r)==local_owner(Btest,C,r)
    count+=1
print("PASS actual induced owner local-predicate diagnostic:",count)
