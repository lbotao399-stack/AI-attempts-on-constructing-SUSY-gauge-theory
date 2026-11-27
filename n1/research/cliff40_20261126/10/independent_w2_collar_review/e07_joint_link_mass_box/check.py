import argparse,hashlib,io,json,math
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
for x in ('anchors','mass-receipt','row-receipt'):a.add_argument('--'+x,type=Path,required=True)
a=a.parse_args()
pins={'anchors':'7953ccdccd497f6a646e2db392fb6ec228658fe3aee83b815aa0b1506b1263d9',
'mass_receipt':'5ddca05ca036c85b92a733855f14c70d0c4cbbf18549f7bde74b75e8a30032ba',
'row_receipt':'ee3dffec32a5e7e4cff43f647405f79455d2c9604f132417cea8e42eeeaab023'}
def read(k):
    v=getattr(a,k).read_bytes()
    assert hashlib.sha256(v).hexdigest()==pins[k]
    return v
r=json.loads(read('mass_receipt')); norms=json.loads(read('row_receipt'))['field_specific_directed_upper']
g=F(5,7776); h=F(1,5184)
# Caps rounded up from directed replay; make these threshold comparisons explicit.
rr=F(4206,10**15); p2=F(541,1000)
assert max(r['primal_per_anchor_upper']) < float(rr) and r['quadratic_coefficient_norm_upper']<float(p2)
e=(F(5,4)*rr+F(2,5)*h**3*p2)/g
Dfloor=F('0.00397288180188'); Bfloor=F('0.01435663686684')
assert r['marks']['D4Box']['true_mark_all_masses'][0]>float(Dfloor)
assert -r['marks']['BBox']['true_mark_all_masses'][1]>float(Bfloor)
O,BB,L2,L3=map(F,('1.158864','17.601930','31.448085','30.786394'))
assert all(norms[k]<float(b) for k,b in zip(('B_source','B_sink_t3','DeltaF_t2','DeltaF_t3'),(O,BB,L2,L3)))
with np.load(io.BytesIO(read('anchors')),allow_pickle=False) as b:
    X=[b[x] for x in ('minus','center','plus')]
assert all(b.shape==(1296,4,3,12) and b.dtype==np.complex128 and np.isfinite(b).all() for b in X)
up=lambda z:np.nextafter(z,np.inf)
def norm(y):
    z=np.concatenate((up(y.real.ravel()**2),up(y.imag.ravel()**2)))
    while z.size>1:
        k=(z.size//2)*2
        z=np.concatenate((up(z[:k:2]+z[1:k:2]),z[k:]))
    return F(float(up(np.sqrt(z[0]))))
Xcap=F(5,4)*max(map(norm,X))+e
N=6; V=N**4
xyz=np.indices((N,)*4).reshape(4,-1).T
ix=np.arange(V).reshape((N,)*4)
f=np.stack([np.roll(ix,-1,axis=j).ravel() for j in range(4)],axis=1)
b=np.stack([np.roll(ix,+1,axis=j).ravel() for j in range(4)],axis=1)
planes=tuple(combinations(range(4),2))
def count(base,axis):
    out=np.zeros((V,6),dtype=int)
    for j,(u,v) in enumerate(planes):
        steps=[(u,1),(v,1),(u,-1),(v,-1)]
        for k in range(4):
            cur=np.arange(V)
            for d,s in steps[k:]+steps[:k]:
                if s==1:
                    if d==axis:out[:,j]+=cur==base
                    cur=f[cur,d]
                else:
                    cur=b[cur,d]
                    if d==axis:out[:,j]+=cur==base
    return out
def out(x,upper):
    return float(np.nextafter(float(x),np.inf if upper else -np.inf))
def cap_squared(v):
    z=int(np.sum(v*v,dtype=np.int64))
    k=math.isqrt(z)
    return z,k+(k*k<z)
# Direct exact weighted graphs and clover incidence for simultaneous link changes.
def hi_sqrt(v):
    if not v:return F(0)
    d=10**18
    q=math.isqrt(v.numerator*d*d//v.denominator)
    b=F(q+1,d);assert b*b>=v
    return b
def fn(a):
    v=list(a.flat);return hi_sqrt(sum(x*x for x in v))
def budget(spec):
    n=np.zeros((V,6),dtype=object); adj={}; direct={}
    seen=set()
    for coord,ax,delta in spec:
        i=int(ix[coord]); j=int(f[i,ax])
        assert (i,ax) not in seen;seen.add((i,ax))
        n+=count(i,ax)*delta
        adj.setdefault(i,[]).append((j,delta))
        adj.setdefault(j,[]).append((i,delta))
        if ax==0:direct[i]=delta
    dmax=max(sum(v for i,v in row) for row in adj.values())
    dD=2*dmax
    assert dD<g
    loc={i:F(5,4)*max(norm(x[i]) for x in X)+e for i in adj}
    local_sum={i:sum(v*loc[j] for j,v in ns) for i,ns in adj.items()}
    force=2*hi_sqrt(sum(t*t for t in local_sum.values()))
    dx=force/(g-dD)
    dO=fn(n[0,3:]); dB=fn(n[xyz[:,0]==3,3:])
    dLs=[]; dtransport=[]
    for dt in (2,3):
        ii=np.flatnonzero(xyz[:,0]==dt); nn=f[ii,0]
        dr=np.array([direct.get(int(i),F(0)) for i in ii],dtype=object)
        dLs.append(fn(n[ii]+n[nn]+8*dr[:,None]))
        dtransport.append(max(dr))
    bW=(BB+dB)*(O+dO)
    bd=dB*(O+dO)+BB*dO
    lp=sum(dLs)
    dW=F(3,4)*(O+dO)*(L2+L3+lp)
    dd=F(3,4)*(lp*(O+dO)+(L2+L3)*dO)+O*(L2*dtransport[0]+L3*dtransport[1])
    mins=Bfloor-bW*dx-bd*Xcap,Dfloor-dW*dx-dd*Xcap
    return dict(endpoint_count=len(adj),maximum_endpoint_degree=max(map(len,adj.values())),
        graph_operator_perturbation_cap=str(dD),native_state_forcing_cap=out(force,True),
        row_change_caps=[out(z,True) if z else 0 for z in (dO,dB,*dLs,*dtransport)],
        floors_minus_BB_D4=[out(x,False) for x in mins],certifies_signs=min(mins)>0)
spec=[((0,0,0,0),1,F(1,2**27)),((3,3,3,3),1,F(1,2**19)),((3,3,3,3),0,F(1,2**19))]
primary=budget(spec)
assert primary['certifies_signs'] and primary['endpoint_count']==5 and primary['maximum_endpoint_degree']==2
control=budget([(p,a,2*d) for p,a,d in spec])
assert not control['certifies_signs']
print(json.dumps(dict(status='PASS',scope='same field and all original bare masses; simultaneous selected three normalized links only',
 mass_interval=['-1/2592','0'],exact_radii=[dict(base=p,axis=a,chord=str(d)) for p,a,d in spec],
 certified_box=primary,double_radius_certificate_fails=control,input_sha256=pins),indent=2))

