"""Pinned N2 massless AP fixture and discrete stabilizer count; no native solve."""
import argparse,json
from pathlib import Path
from test_transport_rank import native,qlinks,count
def gf2_rank(rows):
 basis={}
 for r in rows:
  while r:
   j=r.bit_length()-1
   if j in basis:r^=basis[j]
   else:
    basis[j]=r
    break
 return len(basis)
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("frozen",type=Path);a=p.parse_args()
 geometry,shifts=native(a.frozen);g=geometry(2)
 assert len(g[0])==16
 V=16;E=4*V;edge=[(x,int(g[1][x,j]),j==0 and g[0][x,0]==1)
       for x in range(V) for j in range(4)]
 cut=sum((1<<j) for j,(_,_,seam) in enumerate(edge) if seam)
 gauge=[sum(1<<j for j,(x,y,_) in enumerate(edge) if (x==v)!=(y==v)) for v in range(V)]
 assert gf2_rank(gauge)==V-1 and gf2_rank(gauge+[cut])==V
 # Also check nonseam graph connectivity (residual un-oriented Weyl common to all sites).
 visible={0}
 for _ in range(V):
  for x,y,seam in edge:
   if not seam and (x in visible or y in visible):visible.update((x,y))
 assert len(visible)==V
 # Time loop crossing seam once: twisted U1 Lie-algebra gauge stabilizer is zero.
 temporal=[edge[0],edge[4*int(g[1][0,0])]]
 assert temporal[0][:2]==tuple(reversed(temporal[1][:2])) and sum(e[2] for e in temporal)==1
 out=[]
 for nm,t,s in (("free",False,False),("AP_cancel",True,False),("one_section",True,True)):
  U=qlinks(g[0],t,s);w,R=shifts(U,g);cc=count(w,R);c=sum(cc)
  out.append(dict(case=nm,real_section_count=c,section_by_color=cc,corank=4*c,
                  massless_rank=12*V-4*c,oriented_pf_mass_zero_order=2*c))
 assert [r["real_section_count"] for r in out]==[0,2,1]
 print(json.dumps(dict(volume=V,links=E,center_coboundary_dimension=V-1,
  seam_independent_mod_centers=True,c2_discrete_quotient_cardinality=2**(E-V),fixtures=out,
  scope="Exact native signed transport and GF(2) residual combinatorics; no native factorization."),indent=2))
if __name__=="__main__":main()

