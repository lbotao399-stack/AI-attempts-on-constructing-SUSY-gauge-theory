import numpy as np, time, sys
sys.path.insert(0, '.')
from lasso import *
t0=time.time()
# (a) squares vs PB@5a646d1:41  V_1 = 0.5, 1.369312, 3.261484, 7.167860, 31.149865
for d in [1,2,4,8,32]:
    for n in [150,250]:
        v,b,tl = energy_segments(square_segments(d), Tmax=400.0*d*d, n=n)
        print('square d=%d n=%d V1=%.6f tail=%.2e'%(d,n,v[0],tl[0]))
# Tmax dependence
for T in [50.,400.,4000.]:
    v,b,tl = energy_segments(square_segments(4), Tmax=T*16, n=250)
    print('d=4 Tmax=%g*d^2 V1=%.6f'%(T,v[0]))
# (b) single lasso loop: method A vs method B (field of that loop)
ell=3; mu=1
y=np.array([[2,1,0,2]])
segs=lasso_segments(y,mu,ell,runs_hier(y,1))
vA,_,_=energy_segments(segs,Tmax=400.*ell*ell,n=250)
shp=[ell]*4; shp[mu]=2*ell
J=[np.zeros(shp) for _ in range(4)]
for (a,s,L,g) in segs:
    for m in range(int(L[0])):
        p=s[0].copy(); p[a]+=m
        J[a][tuple(p)]+=g
print('closure', divergence(J))
for n in [64,96]:
    vB,b,tl,f0=energy_field(J,Tmax=400.*ell*ell,n=n)
    print('lasso y=(2,1,0,2) mu=1 ell=3: A=%.6f B(n=%d)=%.6f'%(vA[0],n,vB))
print('time',time.time()-t0)
