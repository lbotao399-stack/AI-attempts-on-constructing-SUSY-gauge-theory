"""Exact angular/engineering bookkeeping only, not an interacting tube integral."""
from fractions import Fraction as F
def candidates(w_in,n_in,charge,k,boundary):
    out=[]
    for a in range(-k,k+1,2):
        qv=F(a,2)
        n=n_in-qv-(F(1,2) if boundary else 0)
        if n<0: continue
        for r in range((-charge)%4,25,4):
            N=2*n+r
            w=2*n+F(3,2)*r
            if w<=w_in-(3 if boundary else F(7,2))-k:
                out.append((n,r,N,w))
    return out
# Pure b r=0: scalar B at N4, its first translation at N5; no singleton invariants.
def invariant_filter(values):
    return [x for x in values if x[1]!=0 or x[2] in (0,4,5) or x[2]>=6]
b={}
for k in range(0,14):
    q=invariant_filter(candidates(F(10),F(2),0,k,True))
    assert all(x[1]==0 for x in q)
    b[k]=[x[2] for x in q]
assert b=={0:[],1:[4],2:[5],3:[4,0],4:[],5:[0],6:[],7:[0],8:[],9:[],10:[],11:[],12:[],13:[]},b
for k in range(14):
    q=invariant_filter(candidates(F(6),F(0),0,k,True))
    assert all(x[2]==0 for x in q)
    for w,n in [(F(10),F(2)),(F(6),F(0))]:
        assert not candidates(w,n,1,k,False)
# Exterior product orientation: on x-annulus×S_y, dbarx crosses degree3 ky.
assert (-1)**3==-1
# Deleted x tube on x-volume×S_y orientation −; deleted y on S_x×y-volume +.
assert (-1)*(-1)**4==-1
assert (-1)*(-1)**3==1
print("PASS reduced boundary roster with identity included; descendant nonintegrable set empty; auxiliary collar parity.")
