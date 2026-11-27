from fractions import Fraction as Q
from pathlib import Path
import json,hashlib
M=Path(__file__).with_name('probe_preflight_manifest.json')
spec=json.loads(M.read_text())
rows=[r for r in spec['rows'] if r['order']==2]; assert len(rows)==20
def site_key(x,d):return (tuple(x),d)
links=sorted(set(site_key(x,d) for p in rows for x,d,k in p['links']))
def s1(j,idx):
 return Q(((idx+2)*(j+3))%11-5,16)
def s2(j,idx):return Q(((idx+3)*(j+4))%13-6,32)
w=[Q(4),Q(-1),Q(2),Q(-2)]
J=sum(map(abs,w)); D=sum(w)/J
assert J==9 and D==Q(1,3)
index={e:i for i,e in enumerate(links)}
Yh=[]
for p in rows:
 coeff={index[site_key(x,d)]:k for x,d,k in p['links']}
 V1=[sum(k*s1(j,e) for e,k in coeff.items()) for j in range(4)]
 V2=[sum(k*k*s2(j,e) for e,k in coeff.items()) for j in range(4)]
 A=[w[j]/abs(w[j]) for j in range(4)]
 B=[A[j]*V1[j] for j in range(4)]
 C=[A[j]*(V2[j]+V1[j]**2) for j in range(4)]
 q=[abs(x)/J for x in w]
 d1=sum(q[j]*B[j] for j in range(4))
 d2=sum(q[j]*C[j] for j in range(4))
 direct=-(D*d2-d1*d1)/(2*D*D)
 pair=sum(q[i]*q[j]*((A[i]*C[j]+A[j]*C[i])/2-B[i]*B[j])
          for i in range(4) for j in range(4))
 assert direct==-pair/(2*D*D)
 assert sum(q[j]*A[j]*(-V1[j]) for j in range(4))==-d1
 Yh.append(str(direct))
assert len(set(Yh))>=15
print("all 20 path IDs checked; unique native links",len(links),"same-law signed D0",D,
      "first synthetic coefficient",Yh[0],"distinct synthetic rows",len(set(Yh)))
