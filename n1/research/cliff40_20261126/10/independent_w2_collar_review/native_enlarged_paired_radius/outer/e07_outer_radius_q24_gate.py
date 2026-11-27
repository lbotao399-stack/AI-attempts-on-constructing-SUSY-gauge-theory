from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
import re
# Exact moments on 24-cell; coordinates have squared value 1/2 on two selected axes.
Q=[(i,j,a,b)for i,j in combinations(range(4),2)for a,b in product((-1,1),repeat=2)]
assert len(Q)==24
for i in range(4):
 assert sum(F(1,2)for p,q,*_ in Q if i in (p,q))/24==F(1,4)
 assert sum(F(1,4)for p,q,*_ in Q if i in (p,q))/24==F(1,8)
for i,j in combinations(range(4),2):
 assert sum(F(1,4)for p,q,*_ in Q if (i,j)==(p,q))/24==F(1,24)
caps=[]
for i in (1,2):
 f=Path(f'e07_outer_positive_q24_{i}.txt').read_text()
 line=next(x for x in f.splitlines()if x.startswith('COMPLETE original positive q24'))
 assert f' {i} 31104 ' in line and f.count('genuine positive 24-cell q')==24
 ev=list(map(F,line.split('[')[1].split(']')[0].split()))
 rf,t=ev[0]+F('4.1e-7'),ev[1]+F('2e-8')
 assert t<F('.001')
 cap=rf*F('.97')/(1-F('1.50')*t)**12
 caps.append(cap)
 print('quantitative exact positive Haar mean Pf',i,float(cap),'native outward RF and T',float(rf),float(t))
pcap=35*max(caps)
assert pcap<35
print('exact even degree≤4 positive q polynomial L∞ cap via dimension 35',float(pcap))
s=Path('e07_outer_radius_sparse.py').read_text()
s=s.replace("p_had=(1+F('.29')*spatialmax)**32*(1+F('.29')*qmax)**4","p_had=pcap")
s=s.replace("['1e-23','5e-23','1e-22','2e-22','3e-22','1e-21']","['1e-20','5e-20','8e-20','1e-19','1.2e-19','1.3e-19','1.5e-19']")
s=s.replace(" rq=pair/(F('.0023')+DD)"," rq=pair/(F('.0023')+DD)\n bb1=F('.96969')*nrs[0][1]\n bb2=F('.94801')*nrs[1][1]\n broad=phys*(bb1+DN)+bb2+DN")
s=s.replace("'pair upper',float(rq))","'pair upper',float(rq),'independent broad normalization pair upper',float(broad/(F('.0023')+DD)))")
exec(s)
