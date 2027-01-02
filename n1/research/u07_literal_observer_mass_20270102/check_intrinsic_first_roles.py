"""Exact finite diagnostic of the actual intrinsic first-role parser."""
from itertools import product, permutations

def decode(rows):
    keys = [k for k, _ in rows]
    if len(set(keys)) != len(keys):
        return None
    copies = {}
    for k in keys:
        if k[0] in ('E', 'D', 'SL'):
            copies.setdefault(k[:2], []).append(k[2])
    if any(sorted(ords) != list(range(len(ords))) for ords in copies.values()):
        return None
    out = []
    posts = []
    exps = []
    for key, first in rows:
        typ = key[0]
        if typ == 'O' and key[1] is None:
            return None
        if typ in ('E','K','O'):
            if len(first) != 1 or first[0] is None or first[0][0] != key:
                return None
            out.append((key,*first[0][1:]))
        elif first:
            return None
        posts.append(key[:2] if typ in ('D','SL') else None)
        if typ in ('E','D','SL'):
            exps.append(key[:2])
    return out,posts,exps

n=0
for a,b,c in product(range(3), repeat=3):
    # All original copies of one label stay in a single component.
    key = [('E',0,i) for i in range(a)]+[('D',1,i) for i in range(b)]+[('SL',2,i) for i in range(c)]
    if len(key)>5:
        continue
    key += [('O',3),('K',4),('B',5)]
    for order in permutations(key):
        # This exercise uses any prechosen order, never numeric order.
        rows=[(k,[(k,(),())] if k[0] in ('E','K','O') else []) for k in order]
        res=decode(rows)
        assert res is not None
        role,post,exp=res
        assert [r[0] for r in role]==[k for k in order if k[0] in ('E','K','O')]
        assert len(role)==a+2
        assert len(exp)==a+b+c
        assert sum(r is not None for r in post)==b+c
        n+=1
bad=[
 [(('E',0,1),[(('E',0,1),(),())])],
 [(('O',None),[])],
 [(('K',1),[])],
 [(('B',1),[(('B',1),(),())])],
 [(('K',1),[(('K',1),(),()),(('K',1),(),())])],
 [(('K',1),[(('K',2),(),())])],
 [(('D',1,0),[]),(('D',1,0),[])],
 [(('SL',1,2),[])],
]
assert all(decode(r) is None for r in bad)
print(f'PASS {n} complete ordered finite cases and {len(bad)} malformed cases')
