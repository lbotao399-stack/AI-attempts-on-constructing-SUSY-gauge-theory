"""Physical N2 commuting adjoint shift mass spectra and a noncommuting next fixture."""
import argparse,json
from itertools import product
from pathlib import Path
import numpy as np
from test_transport_rank import native,qlinks
def signed_commute(w,r,i,j,c):
 a,b=2*i,2*j
 assert np.array_equal(w[a,w[b]],w[b,w[a]])
 return r[a,:,c,c]*r[b,w[a],c,c],r[b,:,c,c]*r[a,w[b],c,c]
def periodic_seams(w,r,c):
 signs=[]
 for mu in range(4):
  sig=r[2*mu,:,c,c]*r[2*mu,w[2*mu],c,c]
  assert np.all(sig==sig[0])
  signs.append(int(sig[0]))
 return signs
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("frozen",type=Path);a=p.parse_args()
 geometry,shifts=native(a.frozen);g=geometry(2)
 results=[]
 for name,h,s in (("free",False,False),("AP_cancel",True,False),("AP_cancel_spatial_half_turn",True,True)):
  U=qlinks(g[0],h,s);w,r=shifts(U,g);dim={-2*k:0 for k in range(5)};color=[]
  for c in range(3):
   assert all(np.array_equal(*signed_commute(w,r,i,j,c)) for i in range(4) for j in range(i+1,4))
   turns=periodic_seams(w,r,c);color.append(turns)
   if -1 in turns:continue
   for spec in product((1,-1),repeat=4):
    # An eigenvector for each ±1 character is constructed exactly via transport.
    # X->X+e_mu crosses a seam or -1 adjoint/AP factor; start at base site zero.
    f={0:1};stack=[0]
    while stack:
     x=stack.pop()
     for mu in range(4):
      y=int(w[2*mu,x]);v=spec[mu]*int(r[2*mu,x,c,c])*f[x]
      if y not in f:f[y]=v;stack.append(y)
      else:assert f[y]==v
    assert len(f)==16
    dim[-sum(1-z for z in spec)]+=4
  results.append(dict(case=name,color_seam_products=color,corank_by_real_mass=dim))
 assert list(results[0]["corank_by_real_mass"].values())==[0]*5
 assert list(results[1]["corank_by_real_mass"].values())==[8,32,48,32,8]
 assert list(results[2]["corank_by_real_mass"].values())==[4,16,24,16,4]
 # Color diagonal pointwise, but genuinely noncommuting shifts from a negative adjoint plaquette.
 U=qlinks(g[0],True,False)
 U[g[0][:,0]==1,1,:]=(0,0,1,0)
 w,r=shifts(U,g)
 p01=[]
 for c in range(3):
  f,b=signed_commute(w,r,0,1,c)
  v=f*b
  assert np.all(v==v[0])
  p01.append(int(v[0]))
 assert p01==[-1,1,-1]
 print(json.dumps(dict(results=results,next_nonflat=dict(plaquette01_adjoint_diagonal=p01,scope="no rank evaluated on this fixture"),scope="exact integer shift/Fourier audit, no Wilson solve"),indent=2))
if __name__=="__main__":main()

