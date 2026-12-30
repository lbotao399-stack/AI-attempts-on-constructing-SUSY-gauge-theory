"""Exact rational aggregate of all fine12 coarse-grid orbit interval graph certificates."""
from fractions import Fraction as F
from pathlib import Path
import numpy as np
def enclosure(lo,hi):return np.array([np.nextafter(float(lo),-np.inf),np.nextafter(float(hi),np.inf)])
weights={p:int(w)for p,w in (x.split()for x in Path('fine12_coarse_orbits_dec27.txt').read_text().splitlines())};assert sum(weights.values())==256
total_lo=total_hi=F(0);nz=0;zeros=0;negative=positive=straddle=unique=0;rows=[];allrows=[]
for p,w in weights.items():
 path=Path('cert_graph_fft_fast_fine12_p'+p+'_bounds_dec27.npz')
 if not path.exists():raise FileNotFoundError(p)
 d=np.load(path);r=d['rows'];assert np.all(np.isfinite(r))and np.all(r[:,-2]<=r[:,-1]);n=int(sum(r[:,4]));nz+=w*n;zeros+=w*(81-n);unique+=len(r)
 neg=int(sum(r[r[:,-1]<0,4]));pos=int(sum(r[r[:,-2]>0,4]));strad=n-neg-pos
 negative+=w*neg;positive+=w*pos;straddle+=w*strad
 lo=sum(F(float(a[-2]))*int(a[4])for a in r);hi=sum(F(float(a[-1]))*int(a[4])for a in r);total_lo+=w*lo;total_hi+=w*hi
 tr=enclosure(lo,hi);per=enclosure(lo/(4*12**4),hi/(4*12**4));rows.append([int(p),w,n,len(r),neg,pos,strad,*tr,*per])
 for rr in r:allrows.append([int(p),w,*rr])
 print(p,'weight',w,'nonzero',n,'reps',len(r),'neg/pos/straddle',neg,pos,strad,'trace',*[format(x,'.18g')for x in tr])
assert nz==15960 and zeros==4776 and nz+zeros==12**4 and negative+positive+straddle==nz
total=enclosure(total_lo,total_hi);per=enclosure(total_lo/(4*12**4),total_hi/(4*12**4));allcolor=enclosure(3*total_lo/(4*12**4),3*total_hi/(4*12**4))
print('FULL_GRID coarse',sum(weights.values()),'uniq alias',unique,'nonzero',nz,'zeros',zeros,'negative',negative,'positive',positive,'straddle',straddle,'total trace',*[format(x,'.18g')for x in total])
print('percolor',*[format(x,'.18g')for x in per],'allcolor',*[format(x,'.18g')for x in allcolor], 'hex',[float(x).hex()for x in allcolor]);assert allcolor[1]<0
np.savez('cert_fine12_full_grid_bounds_dec27.npz',rows=rows,allrows=allrows,total=total,percolor=per,allcolor=allcolor)
