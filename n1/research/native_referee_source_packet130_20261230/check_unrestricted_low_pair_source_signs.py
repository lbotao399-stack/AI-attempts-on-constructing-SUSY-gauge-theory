#!/usr/bin/env python3
from itertools import product, permutations, combinations

def matching(items):
    if not items:
        yield ()
        return
    i,*tail=items
    yield from matching(tuple(tail))
    for pos,j in enumerate(tail):
        for rest in matching(tuple(tail[:pos]+tail[pos+1:])):
            yield ((i,j),)+rest

def perm_sign(old,new,p):
    pos={x:i for i,x in enumerate(old)}
    return (-1)**sum(p[x]*p[y] for k,x in enumerate(new) for y in new[k+1:] if pos[x]>pos[y])

def merge_seq(p,pairs):
    row=[(i,) for i in range(len(p))]
    q=lambda block:sum(p[i] for i in block)%2
    sig=1
    for i,j in pairs:
        a=row.index((i,)); b=row.index((j,))
        assert a<b
        sig*=(-1)**sum(q(x) for x in row[a+1:b])
        row[a]=(i,j)
        row.pop(b)
    return sig, tuple(i for b in row for i in b)

nchecks=0
for n in range(1,10):
    for p in product([0,1],repeat=n):
        odd=tuple(i for i,x in enumerate(p) if x)
        for pairs in matching(odd):
            block={i:(i,j) for i,j in pairs}
            excluded={j for i,j in pairs}
            canonical=tuple(x for i in range(n) if i not in excluded for x in block.get(i,(i,)))
            target=perm_sign(tuple(range(n)),canonical,p)
            for order in permutations(pairs):
                sig,out=merge_seq(p,order)
                assert out==canonical and sig==target,(p,pairs,order,sig,target)
                nchecks+=1
print('PASS disjoint odd-pair canonical Koszul sign, including crossed/nested, exact all merge orders:',nchecks)

# Check left-marker theta Q convention. Every marker eta_i and field F_i
# has parity p_i. For the varied factor F_j -> QF_j parity p_j+1;
# delta(eta_j F_j) = (-1)^p_j theta eta_j QF_j.
qchecks=0
for n in range(1,11):
    for p in product([0,1],repeat=n):
        markers=[('e',i) for i in range(n)]
        fields=[('f',i) for i in range(n)]
        theta=('t',0)
        old=[t for i in range(n) for t in (markers[i],fields[i])]
        pp={t:p[i] for i in range(n) for t in (markers[i],fields[i])}
        canonical=markers+fields
        base=perm_sign(old,canonical,pp)
        for j in range(n):
            changed=old[:2*j]+[theta]+old[2*j:]
            qq=dict(pp); qq[theta]=1; qq[fields[j]]=1-p[j]
            moved=perm_sign(changed,[theta]+canonical,qq)
            raw=(-1)**p[j]*moved
            recovered=raw*base*(-1)**sum(p)
            target=(-1)**sum(p[:j])
            assert recovered==target,(n,p,j,recovered,target)
            qchecks+=1
print('PASS theta Q left-marker physical graded action:',qchecks)
