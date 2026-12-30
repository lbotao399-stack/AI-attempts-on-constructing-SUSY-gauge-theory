"""Exact rational interval sum of all coarse-grid representatives (finite ideal only)."""
import numpy as np, fractions as fr
from pathlib import Path
F=fr.Fraction
def enclosure(lo,hi):return np.array([np.nextafter(float(lo),-np.inf),np.nextafter(float(hi),np.inf)])
W={'0000':1,'1000':6,'1010':12,'1011':8,'0100':2,'1100':12,'1110':24,'1111':16};assert sum(W.values())==81
total_lo=total_hi=F(0);count=0;unique=0;rows=[]
for p,m in W.items():
 path=Path('cert_graph_nonlong_p'+p+'_bounds_dec27.npz')if p in ['0000','0100'] else Path('cert_graph_generic_p'+p+'_bounds_dec27.npz')
 if not path.exists():raise FileNotFoundError(p)
 d=np.load(path);r=d['rows'];assert np.all(r[:,-1]<0) and np.all(r[:,-2]<=r[:,-1]);n=int(sum(r[:,4]));assert n==(78 if p in ['0000','0100'] else 81)
 lo=sum(F(float(a[-2]))*int(a[4])for a in r);hi=sum(F(float(a[-1]))*int(a[4])for a in r)
 total_lo+=m*lo;total_hi+=m*hi;count+=m*n;unique+=len(r)
 tr=enclosure(lo,hi);per=enclosure(lo/(4*9**4),hi/(4*9**4));old=np.load('fine9_CQC_orbit_'+p+'.npz')['per'].real
 assert per[0]<=old<=per[1],(p,per,old)
 rows.append([int(p,2),m,n,len(r),*tr,*per]);print(p,'weight',m,'aliases',n,'unique',len(r),'trace',*[format(x,'.18g')for x in tr],'percolor',*[format(x,'.18g')for x in per])
assert count==81*81-9 and total_hi<0
total=enclosure(total_lo,total_hi);per=enclosure(total_lo/(4*9**4),total_hi/(4*9**4));allcolor=enclosure(3*total_lo/(4*9**4),3*total_hi/(4*9**4))
print('FULL_GRID aliases',count,'zero',81*81-count,'unique',unique,'trace',*[format(x,'.18g')for x in total],'percolor',*[format(x,'.18g')for x in per],'three_colors',*[format(x,'.18g')for x in allcolor])
print('hex three colors',[float(x).hex()for x in allcolor]);np.savez('cert_fine9_full_grid_bounds_dec27.npz',rows=rows,total=total,percolor=per,allcolor=allcolor)
