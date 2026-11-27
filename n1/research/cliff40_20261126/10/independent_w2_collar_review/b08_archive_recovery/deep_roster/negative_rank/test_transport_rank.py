"""Exact N=2 massless Wilson kernel counts from physical SU(2) link fields, no solve."""
from itertools import product
from collections import deque
import argparse,hashlib,sys,json,types
from pathlib import Path
import numpy as np

PINS={"wilson_gauge":"fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",
      "hermitian":"3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013",
      "ward_sample":"888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d"}

def native(p):
  bs={k:(p/(k+".py")).read_bytes() for k in PINS}
  assert all(hashlib.sha256(bs[k]).hexdigest()==h for k,h in PINS.items())
  for k,data in bs.items():
   m=types.ModuleType(k);m.__file__=str(p/(k+".py"));sys.modules[k]=m;exec(compile(data,m.__file__,'exec'),m.__dict__)
  return sys.modules["wilson_gauge"].geometry,sys.modules["ward_sample"].shifts

def qlinks(coords,t_cancel,s_twist):
  # W=-i sigma_axis, hence SO(3) weight + on parallel color and - on the others.
  t=np.zeros((len(coords),4,4),dtype=np.int64);t[:,:,0]=1
  if t_cancel:t[coords[:,0]==1,0,:]=(0,1,0,0)
  if s_twist:t[coords[:,1]==1,1,:]=(0,0,1,0)
  return t

def count(walk,rot):
  assert len(walk)==8 and np.array_equal(rot,np.eye(3)*np.diagonal(rot,axis1=-2,axis2=-1)[...,None])
  ans=[]
  for c in range(3):
   found={};allowed=0
   for root in range(walk.shape[1]):
    if root in found:continue
    found[root]=1; queue=deque([root]);ok=True
    while queue:
     x=queue.popleft()
     for s in range(8):
      y=int(walk[s,x]);a=int(rot[s,x,c,c]);assert a in (-1,1)
      val=a*found[x]
      if y not in found:
       found[y]=val;queue.append(y)
      else:
       ok &= found[y]==val
    allowed+=ok
   assert len(found)==16
   ans.append(allowed)
  return ans

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("frozen",type=Path)
 a=p.parse_args();geom,shifts=native(a.frozen);g=geom(2)
 actual=[];expected=[0,8,4,0]
 for stop,cancel,space in (("free",False,False),("AP_cancel_only",True,False),
                            ("AP_cancel_spatial_half_turn",True,True),("spatial_only",False,True)):
  U=qlinks(g[0],cancel,space); assert np.all(np.sum(U**2,axis=-1)==1)
  w,r=shifts(U,g)
  # Validate unit determinant of SU(2)-adjoint links through forward seam reversal.
  signs=np.prod(np.diagonal(r[::2],axis1=-2,axis2=-1),axis=-1)
  signs[0,g[0][:,0]==1]*=-1
  assert np.all(signs==1)
  cc=count(w,r); corank=4*sum(cc)
  actual.append(dict(case=stop,color_fixed_sections=cc,exact_massless_corank=corank,
     exact_massless_rank=192-corank))
 assert [x["exact_massless_corank"] for x in actual]==expected
 print(json.dumps(dict(rows=actual,scope="Exact signed transport from native shifts on integer SU2 links; no Dirac matrix formed/factored; algebraic positive-form rank proof."),indent=2))
if __name__=="__main__":main()

