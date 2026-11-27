from fractions import Fraction as F
from pathlib import Path
from itertools import product
import importlib.util
o=Path(__file__).resolve().parents[1]/'b08_pair'/'face.py'
s=importlib.util.spec_from_file_location('native',o);a=importlib.util.module_from_spec(s);s.loader.exec_module(a)
N=36;Vs=N**3
def diff(i,j,skip=None):
    defects=[]
    for t in (11,12,13,24,35):
        for x1 in range(-3,4):
            for v in (0,1):
                x=(t,x1,0,0)
                if v in (i,j) and a.link(x,v)!=a.zero:defects.append((x,v))
    idx=set()
    for x,v in defects:
        w=j if v==i else i
        idx.add(tuple(k%N for k in x));idx.add(tuple((k-(z==w))%N for z,k in enumerate(x)))
    change=[F(0)]*N
    for x in idx:
        if skip is not None and not skip(x):continue
        change[x[0]]+=a.path(x,((i,1),(j,1),(i,-1),(j,-1)))[0]-1
    return change
h=diff(1,2)
j=diff(0,2,lambda x:x[1]%2==1)
assert h==[F(-10 if t in (12,13) else 0) for t in range(N)]
assert j==[F(-2 if t==35 else F(-4,5) if t==24 else 0) for t in range(N)]
assert 16*(Vs-10)-1>320000*F(2303,1000)+11*F(2303,1000)
assert 2**36<10**11
# Exact periodic transfer and singleton numerator, avoiding sign-identification of AP fermions.
spins=(1,-1); H=(1,3,4,2,1); J=(4,1,2,3,1); u=F(1,2)
T=[[[u**(h*(1-s)+j*(1-s*t)) for t in spins] for s in spins] for h,j in zip(H,J)]
MM=lambda a,b:[[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def trace(m):
    M=[[F(1),F(0)],[F(0),F(1)]]
    for j,X in enumerate(T):
        if j in m:X=[X[0],[-z for z in X[1]]]
        M=MM(M,X)
    return M[0][0]+M[1][1]
for mask in ((),(0,),(4,),(0,2,3)):
    val=F(0)
    for s in product(spins,repeat=len(T)):
        sg=1
        for j in mask:sg*=s[j]
        i=[spins.index(x) for x in s]
        for j in range(len(T)):sg*=T[j][i[j]][i[(j+1)%len(T)]]
        val+=sg
    assert trace(mask)==val
print('PASS original H,J sparse traces; retained orbit tiny tail and exact periodic spin insertion')
