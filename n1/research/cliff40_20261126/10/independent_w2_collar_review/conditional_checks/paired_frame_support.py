from fractions import Fraction as F
import numpy as np
R=21; S=2*R+1
def test(center,shift):
 # axis0 remains first; only the transverse coordinates of the origin matter.
 lo=[i-R for i in center]; hi=[i+R for i in center]
 root=(center[0],shift,0,0)
 assert all(lo[i]<=root[i]<=hi[i] for i in range(4))
 path=np.zeros((S,)*4,dtype=bool)
 if shift==0:
  # A negative edge 0 -> (1,0,0,0) occurs in the axial first segment iff
  # this segment crosses coordinate cut 0/1 and its transverse origin is 0.
  crossed=np.arange(lo[0],hi[0]+1)>=1
  crossed^=(root[0]>=1)
  path[:]=crossed[:,None,None,None]
 defect=tuple(-v for v in lo)
 changes=[]
 for i in range(4):
  a=[slice(None)]*4;b=a.copy()
  a[i]=slice(0,-1);b[i]=slice(1,None)
  v=path[tuple(a)]^path[tuple(b)]
  if i==0:v[defect]^=True
  changes.append(int(np.count_nonzero(v)))
 # A non-flat plaquette must use the unique defect edge. Both adjacent
 # plaquettes in each of three transverse directions lie in each patch.
 face=2*sum(lo[i]<=-1 and hi[i]>=1 for i in range(1,4))
 return changes,face
for cx in (0,3):
 for shift in (0,1):
  cost,face=test((cx,0,0,0),shift)
  assert cost==[S**3-1 if shift==0 else 1,0,0,0] and face==6
  print('site_center=',cx,'tag_transverse_shift=',shift,'cost/chord=',sum(cost),'faces/chord=',face)
assert F(1,6*S)<1<F(S**3-1,6*S)
print('safe strict parameter window',F(1,6*S),F(S**3-1,6*S))
