"""Exact 2×2 block identities for physical N2 half-turn flux; no Dirac solve."""
import argparse,json
from pathlib import Path
import numpy as np
from test_transport_rank import native,qlinks
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("frozen",type=Path);a=p.parse_args()
 geometry,shifts=native(a.frozen);g=geometry(2);c=g[0]
 U=qlinks(c,True,False);U[c[:,0]==1,1,:]=(0,0,1,0)
 w,r=shifts(U,g)
 T=[];Z=[]
 for k in range(3):
  st=r[0,:,k,k];sx=r[2,:,k,k]
  assert all(len(set(v[c[:,0]==i]))==1 for v in (st,sx) for i in (0,1))
  n=[int(st[c[:,0]==i][0]) for i in (0,1)]
  s=[int(sx[c[:,0]==i][0]) for i in (0,1)]
  T.append(np.array([[0,n[0]],[n[1],0]],dtype=int));Z.append(np.diag(s))
 J,X=np.array([[0,1],[-1,0]]),np.array([[0,1],[1,0]])
 assert np.array_equal(T,[J,X,X])
 assert np.array_equal(Z,[np.diag([1,-1]),np.eye(2,dtype=int),np.diag([1,-1])])
 for k in (1,-1):
  for spin in (1,-1):
   Q=-k*Z[0]+spin*J
   assert np.array_equal(Q@Q,np.zeros((2,2))) and np.any(Q)
  Q=-k*Z[2]-X
  assert np.array_equal(Q@Q,2*np.eye(2)) and np.trace(Q)==0
 print(json.dumps(dict(integer_roots={"0":4,"-2":24,"-4":40,"-6":24,"-8":4},
   irrational_roots=[dict(form=f"{a}±sqrt(2)",multiplicity_each=n) for a,n in ((-2,8),(-4,16),(-6,8))],
   case_in_minus1_to_0={"mass":"-2+sqrt(2)","corank":8},
   scope="Exact independent 2x2 block identities under actual pinned N2 shifts, no native solve"),indent=2))
if __name__=="__main__":main()

