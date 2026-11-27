from itertools import combinations,product
from collections import Counter
from fractions import Fraction as Q
import json
rows=[]
for r in (2,3):
 for h,l in product((r,r+1),repeat=2):
  for mu,nu in combinations(range(4),2):
   path=((mu,1),(nu,1),(mu,-1),(nu,-1))
   for leaf in range(4):
    t=h; ts=[t]
    for a,s in path[leaf:]+path[:leaf]:
     if a==0:t+=s
     ts.append(t)
    assert t==h and min(ts)>=r-1 and max(ts)<=r+2
    hlow,hhi=min(ts),max(ts)
    assert (mu!=0 and hhi==hlow) or (mu==0 and hhi-hlow==1)
    if mu!=0:
     kind='MAG_SINGLE_SLICE' if h==l else 'MAG_TRANSPORTED_OPEN_COLOR'
    elif l in (hlow,hhi):kind='ELECTRIC_CAR_ON_GAP_ENDPOINT'
    else:kind='ELECTRIC_CAR_SEPARATE_SLICE'
    outer='past' if (hlow,hhi)==(r-1,r) else 'future' if (hlow,hhi)==(r+1,r+2) else 'none'
    rows.append(dict(Jr=r,F_time=h,lambda_time=l,plane=[mu,nu],leaf=leaf,
      gauge_support=[hlow,hhi],F_transport='Ad(U0)' if h==r+1 else 'identity',lambda_transport='Ad(U0)' if l==r+1 else 'identity',
      formula_sign=(1 if r==2 else -1)*(1 if h==r+1 else -1)*(1 if l==r+1 else -1),
      outer=outer,kind=kind,same_gap_endpoint=(l if mu==0 and l in (hlow,hhi) else None),
      half_gap_CAR_move_authorized=False,projection='Cgamma0',m='0',native_leaf_coef='1/2',D4_coef='1/2'))
assert len(rows)==192
C=Counter(row['kind'] for row in rows);assert C=={'MAG_SINGLE_SLICE':48,'MAG_TRANSPORTED_OPEN_COLOR':48,'ELECTRIC_CAR_ON_GAP_ENDPOINT':72,'ELECTRIC_CAR_SEPARATE_SLICE':24}
B=Counter((row['outer'],row['kind'])for row in rows)
for o in ('past','future'):
 assert B[o,'ELECTRIC_CAR_ON_GAP_ENDPOINT']==12 and B[o,'ELECTRIC_CAR_SEPARATE_SLICE']==12
with open('e07_whole_order.json','w')as f:json.dump(rows,f,indent=2);f.write('\n')
print('native J2/J3 per site ordered categories',dict(C))
print('48 exterior leaf rows, 24 adjacent native CAR endpoints, 24 separated; no half-gap movement certified')
# Pick actual J2 magnetic plane (1,2), F3 lambda3, leaf0.
row=next(row for row in rows if row['Jr']==2 and row['F_time']==row['lambda_time']==3 and row['plane']==[1,2] and row['leaf']==0)
assert row['kind']=='MAG_SINGLE_SLICE' and row['formula_sign']==1
I=Q(3)*8**2*7*Q(1,2)**2*Q(1,2)**2
assert I==84
print('same original AP positive norm control J2 site magnetic leaf fully weighted: upper',I)
