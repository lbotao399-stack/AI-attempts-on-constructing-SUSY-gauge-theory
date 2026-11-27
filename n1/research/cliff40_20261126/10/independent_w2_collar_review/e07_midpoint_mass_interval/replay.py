import argparse,hashlib,io,json,math,os,subprocess,sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
for name in ('field','anchors','native-dir','midpoint','weighted-tube'):
    a.add_argument('--'+name,type=Path,required=True)
a=a.parse_args()
mreceipt=a.midpoint.read_bytes()
assert hashlib.sha256(mreceipt).hexdigest()=='d741ecd79df006a1d94ec5372e6743266ba1c2638334582f0ee969fe018626bc'
tb=a.weighted_tube.read_bytes()
assert hashlib.sha256(tb).hexdigest()=='ee3dffec32a5e7e4cff43f647405f79455d2c9604f132417cea8e42eeeaab023'
r0={'BBox':F('20.399'),'D4Box':F('54.091')}
norms=json.loads(tb)['weighted_actual_row_bounds']
assert norms['BB']<float(r0['BBox']) and norms['D4_B']<float(r0['D4Box'])
source=a.anchors.read_bytes()
assert hashlib.sha256(source).hexdigest()=='7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9'
args=[]
for name in ('field','anchors','native-dir','midpoint'):
    args.extend(['--'+name,str(getattr(a,name.replace('-','_')))])
e={**os.environ,**dict.fromkeys(('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'),'2'),'PYTHONOPTIMIZE':'0'}
responses=[]
for name in ('minus','center','plus'):
    cmd=[sys.executable,'-B','-W','error',str(Path(__file__).with_name('anchor.py')),'--anchor',name,*args]
    responses.append(json.loads(subprocess.run(cmd,env=e,check=True,timeout=20,capture_output=True).stdout))
fr=lambda x:F(float.fromhex(x))
h=F(1,5184); gamma=F(5,7776)
r=max(fr(t['r_upper_hex']) for t in responses)
assert r<F(1,10**10)
# Independently outward upper full Frobenius norm of P2=(X_-+X_+−2X_0)/(2h²).
down=lambda x:np.nextafter(x,-np.inf)
up=lambda x:np.nextafter(x,np.inf)
def cap_p2(v,u,w):
    l=down(down(v+w)-2*u); b=up(up(v+w)-2*u)
    # Here multiplying an ordinary finite normal float by 2 is exact.
    return up(np.maximum(abs(l),abs(b))*float(5184**2//2))
def sum_upper(x):
    a=np.ravel(x)
    while a.size>1:
        n=len(a)//2*2;a=np.concatenate((up(a[:n:2]+a[1:n:2]),a[n:]))
    return a[0]
with np.load(io.BytesIO(source),allow_pickle=False) as z:
    ps=[z[k] for k in ('minus','center','plus')]
    u=[cap_p2(*(p.real if k==0 else p.imag for p in ps)) for k in (0,1)]
    p2=F(float(up(np.sqrt(up(sum_upper(up(u[0]*u[0]))+sum_upper(up(u[1]*u[1])))))))
assert p2<F(541,1000)
# P quadratic; B source held fixed. Error identities D(t)P(t)−B=Σ L_i R_i+t(t²−h²)P2.
E=F(5,4)*r+F(2,5)*h**3*p2
Ed=4*r/h+2*h*h*p2
derivative_vector_error=Ed/gamma+E/gamma**2
def add(a,b):return a[0]+b[0],a[1]+b[1]
def scale(x,c):
    y=[x[0]*c,x[1]*c];return min(y),max(y)
def expand(x,r):return x[0]-r,x[1]+r
def formatbox(x):
    return [float(np.nextafter(float(x[0]),-np.inf)),float(np.nextafter(float(x[1]),np.inf))]
out={}
for k in ('BBox','D4Box'):
    minus,cen,plus=[tuple(map(fr,p[k])) for p in responses]
    mark_radius=E/gamma*r0[k]
    # Bernstein hull unnecessary: use interval coefficient triangle with t∈[-h,h].
    v=scale(add(plus,scale(minus,-1)),1/(2*h))
    acc=scale(add(add(plus,minus),scale(cen,-2)),1/(2*h*h))
    deriv_max=2*h*max(map(abs,acc))
    ders=expand(v,deriv_max+derivative_vector_error*r0[k])
    # Use whole-span derivative to cover around actual center; also independent quadratic residual.
    variation=h*max(map(abs,ders))
    center_true=expand(cen,r/gamma*r0[k])
    from_derivs=expand(center_true,variation)
    direct_expand=h*max(map(abs,v))+h*h*max(map(abs,acc))+mark_radius
    from_quad=expand(cen,direct_expand)
    whole=max(from_derivs[0],from_quad[0]),min(from_derivs[1],from_quad[1])
    assert whole[0]<=whole[1] and (whole[1]<0 if k=='BBox' else whole[0]>0)
    out[k]=dict(anchor_mark_boxes=[formatbox(x) for x in (minus,cen,plus)],derivative_box=formatbox(ders),
      change_from_center_abs_bound=float(np.nextafter(float(variation),np.inf)),true_mark_all_masses=formatbox(whole))
    if k=='BBox':bb=whole
    else:dd=whole
rat=sorted(x/y for x in dd for y in bb)
print(json.dumps(dict(status='PASS',scope='exact normalized U700050 fixed original source/AP, no new solves',mass_interval=['-1/2592','0'],
    center_mass='-1/5184',gamma='5/7776',primal_per_anchor_upper=[float(fr(t['r_upper_hex'])) for t in responses],
    quadratic_coefficient_norm_upper=float(p2),derivative_vector_error_upper=float(np.nextafter(float(derivative_vector_error),np.inf)),
    marks=out,entire_interval_negative_ratio=formatbox((rat[0],rat[-1]))),indent=2))

