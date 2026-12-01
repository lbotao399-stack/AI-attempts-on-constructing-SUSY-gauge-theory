"""Exact spatial Wilson closed-walk coefficient at original N=36 slice."""
from itertools import product
from fractions import Fraction as F
N=36
moves=list(product(range(3),(-1,1)))
def vec(x,i,d):
    y=list(x);y[i]+=d;return tuple(y)
def shifted(x,y,s=1):
    return tuple((a+s*b)%N for a,b in zip(x,y))
def path(shape):
    x=(0,0,0);edges=[]
    for i,d in shape:
        nxt=vec(x,i,d)
        edges.append((x if d>0 else nxt,i))
        x=nxt
    return x,edges
def total_closed(length,field):
    ans=0
    for shape in product(moves,repeat=length):
        end,edges=path(shape)
        if end!=(0,0,0):continue # no wind for ell=0..4 on physical N=36
        bases={shifted(y,z,-1) for y,j in field for z,i in edges if i==j}
        for base in bases:
            parity=sum((shifted(base,z),i) in field for z,i in edges)%2
            ans+=4*parity # Ad(iσ3)=diag(-1,-1,1), adjoint trace -1 iff odd
    return ans
def sum_faces(field):
    candidates=set()
    for x,i in field:
        for j in range(3):
            if i==j:continue
            for y in (x,shifted(x,vec((0,0,0),j,1),-1)):
                candidates.add((y,min(i,j),max(i,j)))
    ans=0
    for x,i,j in candidates:
        edges=[(x,i),(x,j),(shifted(x,vec((0,0,0),i,1)),j),
              (shifted(x,vec((0,0,0),j,1)),i)]
        ans+=4*(sum(e in field for e in edges)%2)
    return ans
fixtures=[
  {((0,0,0),0)},
  {((0,0,0),0),((35,0,0),0),((0,35,0),2)},
  {((35,0,35),0),((35,0,35),1),((0,0,35),1)},
]
a=4-F(1,2592)
ls4=[]
for field in fixtures:
    assert all(total_closed(l,field)==0 for l in range(4))
    exact=total_closed(4,field)
    face=sum_faces(field)
    assert exact==8*face
    assert F(2,a)*exact/(2*a)**4==face/(a**5)
    ls4.append([len(field),face,exact])
# Flat spatial toron with Ad twist diag(-1,-1,1) only across the seam:
# every plaquette action is zero; two length-N straight winding loops
# per site carry trace defect four. This tests necessity of the winding term.
winding = {((N-1,j,k),0) for j in range(N) for k in range(N)}
assert sum_faces(winding)==0
for base in [(0,0,0),(N-1,0,N-1)]:
    for sign in (-1,1):
        end,edges=path([(0,sign)]*N)
        assert shifted(base,end)==base
        assert sum((shifted(base,z),i) in winding for z,i in edges)==1
wind_coeff=F(2,a)*8*N**3/(2*a)**N
assert 0<wind_coeff<=F(8*N**3,a)*((3/a)**N)
print({"original_spatial_N":N,"mass_numerator":-1,"exact_length_4_fields":ls4,
       "flat_winding_needs_tail":True,"actual_Haar_N36_slope":False})
