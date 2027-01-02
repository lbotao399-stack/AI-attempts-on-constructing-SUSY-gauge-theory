"""Exact free group four-face identity for literal two-link mid plaquette."""
from itertools import *
def red(w):
    t=[]
    for a in w:
        if t and a==(t[-1][0],-t[-1][1]): t.pop()
        else:t.append(a)
    return t
def inv(w):return [(a,-s) for a,s in w[::-1]]
def path(dirs):
    p=[0,0];w=[]
    for k in dirs:
        w.append(((tuple(p),k),1));p[k]+=1
    return w
def mul(*ws):return red(sum((list(w) for w in ws),[]))
states=[(0,0,1,1),(0,1,0,1),(1,0,0,1),(1,0,1,0),(1,1,0,0)]
factors=[]
for a,b in zip(states,states[1:]):
    i=next(j for j in range(4) if a[j]!=b[j])
    assert a[i:i+2]==(0,1) and b[i:i+2]==(1,0)
    prefix=path(a[:i])
    first=path(a[:i+2])[i:]
    second=path(b[:i+2])[i:]
    fac=mul(prefix,first,inv(second),inv(prefix))
    assert fac==mul(path(a),inv(path(b)))
    factors.append(fac)
assert mul(*factors)==mul(path(states[0]),inv(path(states[-1])))
print("PASS exact four transported fine plaquettes, noncommuting free-word identity")
