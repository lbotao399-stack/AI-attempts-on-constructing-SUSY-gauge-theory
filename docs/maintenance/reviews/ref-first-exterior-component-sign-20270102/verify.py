from itertools import product, permutations

def sign(xs):
    return (-1)**sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])
checks=0
for n in range(8):
    for owner in product(range(3),repeat=n):
        for parity in product((0,1),repeat=n):
            odd=[i for i in range(n) if parity[i]]
            parts=[[i for i in odd if owner[i]==j] for j in range(3)]
            # Compare global reversal with local reversals in component order.
            glob=sign(odd[::-1]); loc=sign(sum((part[::-1] for part in parts),[]))
            inv=sign(sum(parts,[]))
            cross=(-1)**sum(len(parts[i])*len(parts[j]) for i in range(3) for j in range(i+1,3))
            assert glob==inv*cross*loc
            checks+=1
print('raw external reverse reconstruction:', checks)
# For matched terms the sign is parity of [pair endpoints, then open slots].
# Pair block order is even; no endpoint orientations change on regrouping.
def matchings(xs):
    if not xs:
        yield []
        return
    a,*r=xs
    yield from matchings(r)
    for k,b in enumerate(r):
        for rest in matchings(r[:k]+r[k+1:]):
            yield [(a,b)]+rest
checks=0
for n in range(8):
    for pairs in matchings(list(range(n))):
        paired={i for pair in pairs for i in pair}
        for p_owner in product(range(2),repeat=len(pairs)):
            opens=[i for i in range(n) if i not in paired]
            for o_owner in product(range(2),repeat=len(opens)):
                owner=dict(zip(opens,o_owner))
                for (a,b),j in zip(pairs,p_owner): owner[a]=owner[b]=j
                ordered=sorted(range(n),key=lambda i:owner[i]); pos={x:i for i,x in enumerate(ordered)}
                pp=sum(([a,b] for a,b in pairs),[])
                old=sign(pp+opens)
                newopens=[x for x in ordered if x not in paired]
                new=sign([pos[x] for x in pp+newopens])
                assert old==sign(ordered)*new*sign(newopens)
                checks+=1
print('paired Wick component reconstruction:',checks)
