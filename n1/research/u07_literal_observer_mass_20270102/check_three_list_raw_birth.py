#!/usr/bin/env python3
"""Exact finite matching/encoding diagnostic; no fitted source generated here."""
from fractions import Fraction as F
from math import prod
import itertools


def matchings(labels):
    if not labels:
        yield (),()
        return
    x,*rest=labels
    for pairs,opens in matchings(rest):
        yield pairs,(x,)+opens
    for ix,y in enumerate(rest):
        for pairs,opens in matchings(rest[:ix]+rest[ix+1:]):
            yield ((x,y),)+pairs,opens


def directed(x,y):
    # Original word order is x<y, but a raw measured sender is mandatory
    # on a cross-list pair. Old list order is unchanged.
    assert x<y
    if (x[0]==0)!=(y[0]==0):
        return (x,y) if x[0]==0 else (y,x)
    return x,y

# X contains raw measured labels in list0; old formal list1 and comparison
# list2 may share a physical coordinate, but their labels remain distinct.
# The independent matching diagnostic treats each kernel in original order
# as a different rational value to detect mistaken reversal.
count=0
for marks in range(5):
    for nold1 in range(4):
        for nold2 in range(4):
            labels=[(l,i) for l,n in enumerate((marks,nold1,nold2)) for i in range(n)]
            if len(labels)>10: continue
            h,u=F(7),F(11,13)
            idx={x:i for i,x in enumerate(labels)}
            weights={(x,y):F((idx[x]+1)*101+(idx[y]+1),127) for x,y in itertools.combinations(labels,2)}
            op={x:F(idx[x]+1,31) for x in labels}
            enc_seen=set()
            for pairs,opens in matchings(labels):
                deco={x:('open',x) for x in opens}
                oracle=prod(weights[(x,y)]/h**2 for x,y in pairs)*prod(op[x] for x in opens)
                p=F(1)
                for x,y in pairs:
                    send,accept=directed(x,y)
                    assert not(send[0]!=0 and accept[0]==0)
                    assert send not in deco and accept not in deco
                    deco[send]=('send',accept)
                    deco[accept]=('accept',accept)
                    # Numerical contraction uses original pair order, even
                    # when the encoding direction is chosen differently.
                    p*=weights[(x,y)]/(u*h**2)*u
                for x in opens: p*=op[x]
                assert p==oracle
                actual=tuple((x,deco[x]) for x in labels)
                assert actual not in enc_seen
                enc_seen.add(actual)
                assert len(deco)==len(labels)
                count+=1
print('PASS', count, 'distinct exact three-list matchings; old sends never target new measured slots, one u cancels per pair, literal original kernel order.')
