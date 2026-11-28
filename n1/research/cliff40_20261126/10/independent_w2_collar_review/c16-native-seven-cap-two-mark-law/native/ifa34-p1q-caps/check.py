import sys; sys.set_int_max_str_digits(100000)
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import contextlib,io,json
source=Path('ifa34-qcap/check.py')
qenv={'__file__':str(source)}
with contextlib.redirect_stdout(io.StringIO()):exec(source.read_text(),qenv)
gg=qenv['g']; p=qenv['p']; q=qenv['newq']
factors=gg['Jf']|gg['nf']|qenv['extra']|set(qenv['new'])
prims=gg['prims']|qenv['newprim']
assert len(factors)==124 and len(prims)==565
pp={x for x,T in gg['facA'].items() if p in T}
assert len(pp)==3 and pp<factors
assert len(pp&(gg['Jf']|gg['nf']))==1 and len(pp&(qenv['extra']|set(qenv['new'])))==2
assert all(x[0]=='even' for x in pp)
assert len([e for e in prims if p in e])==3
assert [e for e in prims if gg['co'](*e)[1]] and not any(p in e for e in prims if gg['co'](*e)[1])
assert p!=q and p not in gg['allcent']
def one(it,r):
 base=[tuple(map(Q,x))for x in it['raw_exact']]
 A,D,_=gg['log'](base)
 am,dm=map(lambda x:max(map(abs,x)),[A,D])
 N=len(prims); b=3*r; u=3*r*r/2; v=3*r*r+u*u
 ee=u+v/(2*(1-b)); ek=u+v/(1-b)
 eps=ek/(1-ee)
 # Two marked links: |A|,|A_k|,|L_ss|,|L_kss|<=2, |U|<=6, |U_k|<=10.
 # H=U-2*EA*A = L_ss+(A-EA)^2-(EA)^2 has standard deviation <= 2+8.
 # Full normalized tilt incurs the width of both endpoints (factor two below).
 hmax=Q(10)
 rho=2*ee/(1-ee)
 deltaD=2*rho+2*N*(rho+rho*rho)+2*eps
 cost=(10+4*am)*rho+N*hmax*(rho+rho*rho)+hmax*(1+rho)*eps+4*rho*(dm+deltaD)
 zr=base[0][1]
 pad=[ee,N*ee+ek,2*ee,2*((N+1)*ee+ek),6*ee,(6*N+10)*ee+6*ek]
 out=[(z[0]-e*zr,z[1]+e*zr)for z,e in zip(base,pad)]
 assert out[0][0]>0
 bound=Q(it['new_mixed_upper_exact'])+cost
 return dict(p1_radius=str(r),numerical_cost=float(cost),J_exact=str(bound),J_upper=float(bound),passes=bound<0,joint_raw_exact=[list(map(str,z))for z in out],joint_raw_approx=[list(map(float,z))for z in out],reference_A_D_bound=[float(am),float(dm)])
R=qenv['results']
result=[]
for k,i in [(3,0),(3,2),(4,0),(4,3)]:
 it=R[k]['merged'][i];result.append({'base_radii':it['radii'],'runs':[one(it,Q(1,t))for t in [240,360,480,600]]})
assert result[0]["runs"][-1]['passes']
print(json.dumps(dict(p1=p,p1_true_stars=sorted(pp),old_shared_block_common='p1 joins one old star and two q source-block stars; true integration uses combined measure',all_factors=len(factors),primitive_count=len(prims),common_raw_scale='divide by original 9 cap Haar volumes',results=result,source_sha=sha256(source.read_bytes()).hexdigest()),indent=2))
