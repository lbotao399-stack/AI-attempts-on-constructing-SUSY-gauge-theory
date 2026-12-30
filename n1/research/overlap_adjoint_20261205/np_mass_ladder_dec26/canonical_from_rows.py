"""Canonical AA/M_sym from already archived literal raw row profiles."""
import json,numpy as np,protected_fierz as F
def un(x):return np.array(x['real'])+1j*np.array(x['imag'])
for label,q in [('actual .15',[json.loads(x) for x in open('larger_944871.jsonl')][-1]),('own flat',json.loads(open('flat_charge_neutral_944871.jsonl').readline()))]:
 out=[]
 for p in q['profiles']:
  M=un(p['neutral_full']);cross=un(p['neutral_fixed_connected']);mx=un(p['neutral_mean_x']);my=un(p['neutral_mean_y']);ax=F.BAX@mx;ay=F.BAX@my;local=ax@ay
  aa=np.einsum('mi,ij,mj->',F.BAX,M,F.BAX);aa0=np.einsum('mi,ij,mj->',F.BAX,cross,F.BAX);ms=-(un(p['B21'])+un(p['B12']))/2;assert abs(aa-aa0-local)<1e-17
  out.append({**{k:p[k] for k in ('x','y','offset')},**{k:F.A.fmt(x) for k,x in dict(AA=aa,AA_cross=aa0,axial_singleton_x=ax,axial_singleton_y=ay,local=local,M_sym=ms,Ffull=aa+4*ms,Fcross=aa0+4*ms,ratio=-aa/(4*ms)).items()}})
 aa=sum(un(x['AA'])for x in out);ms=sum(un(x['M_sym'])for x in out);d=sum(un(x['Ffull'])for x in out);dc=sum(un(x['Fcross'])for x in out);local=sum(un(x['local'])for x in out)
 print(json.dumps(dict(label=label,profiles=out,aggregate={k:F.A.fmt(x) for k,x in dict(AA=aa,M_sym=ms,Ffull=d,Fcross=dc,local=local,ratio=-aa/(4*ms)).items()})),flush=True)
