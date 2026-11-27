from pathlib import Path
import sys, hashlib
d=Path(__file__).resolve().parent
p=d/'verify_c15_native_root_faces.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='eaabadc5d2d6c6358d08c1aa44c24341d8deaec7f7e217adc7702c39672bb26d'
sys.path.insert(0,str(d))
from verify_c15_native_root_faces import *
max_k=0; mind=2**100
for v,ax in product(range(16),range(4)):
 for row in edges(v,ax):
  for cc in row:
   max_k=max(max_k,max(abs(k) for k,c in cc))
   v4=[0]*4
   for k,c in cc:v4[k%4]+=c
   re,im=v4[0]-v4[2],v4[1]-v4[3]
   mind=min(mind,abs(4*(re*re+im*im)-W0**2))
margin=F(mind,4*W0**2)
assert max_k==8 and margin==F(125,26244)
zupper=F(693147180560,10**12)
for h,target in ((F(1,4000),75),(F(1,10**5),F(908,10))):
 assert 2*max_k*h<margin
 floor=F(918,10)*(1-64*2*max_k*zupper*h)
 assert floor>target
 print('native band width and strict weighted Kbar lower',float(h),float(floor))
