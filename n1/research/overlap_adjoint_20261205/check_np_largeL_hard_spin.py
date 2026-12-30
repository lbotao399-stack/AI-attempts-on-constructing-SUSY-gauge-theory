
import numpy as np
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex);I=np.eye(4);Gam=G[0]@G[1]@G[2]@G[3];PP=(I+Gam)/2;PM=(I-Gam)/2
T=PP@(1j*Gam@G[0]/2)@PM;Bplus=1j*T;Fa=-T
rng=np.random.default_rng(2731);err=0
def pr(F,X):return np.vdot(F,X)/np.vdot(F,F)
for _ in range(100):
 v,d,z=rng.normal(size=(3,4));K=-1j*np.einsum('i,iab->ab',v,G);Kp=-1j*np.einsum('i,iab->ab',d,G);D=(I-K)/(1+v@v);H=PM+Gam@D;Q=I-H;Hd=Gam@(-D@Kp@D);ZK=(-1j*np.einsum('i,iab->ab',z,G))@Gam;Z0=Q@PM@ZK@PP@H;Bz=H@PM@ZK@PP@H;BM=-1j*H@Hd@Q;M=(PP+PM@K@PP)@PP;Mp=(I-M)@Z0@M
 g=1j*rng.normal();m=1j*rng.normal();C=g*Q@PM;Cb=g.conjugate()*PP@H;Zf=m*Q@PM-g*Z0@H@PM;Zb=m.conjugate()*PP@H-g.conjugate()*PP@H@Bz
 lhs=-pr(Bplus,Cb@BM@C)+pr(Fa,Cb@M@Zf+Zb@M@C+Cb@Mp@C);wv=2*(v@z)*v-(v@v)*z;r=1+v@v
 rhs=2*abs(g)**2*(d[0]-wv[0])/r**2+4*(g.conjugate()*m).real*v[0]/r
 err=max(err,abs(lhs-rhs))
print('hard path Clifford random100 max error',err)
