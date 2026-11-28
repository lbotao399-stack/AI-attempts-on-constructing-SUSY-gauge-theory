from fractions import Fraction as F
from pathlib import Path
import json
from hashlib import sha256
q=lambda x:F(str(x))
read=lambda f:json.loads(Path(f).read_text())
b=lambda x,e:(q(x)-e,q(x)+e)
def mul(x,y):
 d=[a*b for a in x for b in y];return min(d),max(d)
add=lambda x,y:tuple(a+b for a,b in zip(x,y))
neg=lambda x:(-x[1],-x[0])
div=lambda x,y:mul(x,(1/y[1],1/y[0]))
th=F('1e-7')/(1-F('1e-14')/4)
A=1/F('.79'); Z=F('.104');Zm=F('.384'); B=F('.000137'); Bm=F('.000032')
Y=F('.095');Ym=F('.071')
X=2*A*B;Xm=A*(2*Bm+2*Zm*X)
Xw=A*(2*B+2*Z*X)
Xmw=A*(2*Bm+2*Zm*X+2*Z*Xm+2*Zm*Xw)
eg=2*Y*Xw*th+F('3e-11');egm=2*(Ym*Xw+Y*Xmw)*th+F('7e-10')
el=4*(2*A*Zm+4*A*A*Z*Zm)*th+F('1e-7')
lpw=8*A*Z*th; lW=48*th
dP=F('8e-8')+F('1.2')*(lpw+lW)/(1-lpw-lW)
P=F('1.2')+dP
h=(F('.0061636165631'),F('.0064407164864'))
TT=[(F(0),F(0))]*4;det=[]
for i in range(6):
 fn=f'e07_kl_mass_full_e_r_p_{i}.json';a=read(fn)
 assert a['count']==356400 and len(a['by_e'])==275 and a['case']==i and 'full e and r and p' in a['scope']
 assert q(a['source_caps'][0])+F('1e-8')<Y and q(a['source_caps'][1])+F('1e-8')<Ym
 gg,gm,l=[q(z)+F('1e-18')for z in a['max_g_gm_l']]
 assert gg<F('1e-6') and gm<F('1e-6') and l<F('1.2')
 ep=F('2e-12') # includes floating normalized positive weights and e/r original mass params
 e=(dP+ep, dP*gg+P*eg+ep, dP*l+P*el+ep,
    dP*(gm+gg*l)+P*(egm+eg*l+(gg+eg)*el)+ep)
 UU=[b(x,ei)for x,ei in zip(a['tot'],e)]
 Ci=F(read(f'e07_quiet_kl_joint_product_{i}.json')['common_no_kl'])
 cbox=(Ci*(1-F('2e-7')),Ci/(1-F('2e-7')))
 scaled=[mul(u,cbox)for u in UU]
 TT=[add(t,v)for t,v in zip(TT,scaled)]
 det.append(dict(sheet=i,source_sha256=sha256(Path(fn).read_bytes()).hexdigest(),calc_pads=list(map(str,e)),four_moments_scaled=[list(map(str,t))for t in scaled]))
z,n,zp,np=TT;assert z[0]>0
out=div(add(mul(np,h),neg(mul(div(mul(n,h),z),zp))),z)
print('actual all-six physical full e,r,p and true w cap; fixed k,l Rprime:',*[float(x)for x in out])
target=read('e07_kl_mass_target_curvature.json')
threshold=F(target['remaining_need_Rprime_abs'])
assert max(map(abs,out))<threshold
Path('e07_kl_mass_full_e_r_p_gate.json').write_text(json.dumps(dict(scope='6 native frozen AP charts; true full e/r/p Haar + full repaired actual w cap, k1/l9 fixed; not full original five-link derivative',Rprime=list(map(str,out)),whole_fiber_unmet_slope_bound=str(threshold),deltas_by_sheet=det),indent=2))
