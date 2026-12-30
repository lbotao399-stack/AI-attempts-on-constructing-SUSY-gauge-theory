"""Native U root-leg normalization check in the same doubled bare master."""
import numpy as np
import check_E12_K_to_U_bare_one_loop_master_dec27 as m
G,Ci=m.G,m.Ci
tt=(G@Ci)[:,:2,2:];ed=np.linalg.inv(Ci[2:,2:])
V=np.einsum('kj,mj->km',ed,tt[:,0,:])
assert np.max(abs(V+G[:,0,2:].T))==0
def U_B(r,s):
 a=1j*np.einsum('nm,km->nk',r+s,V)
 M=np.zeros((len(r),4,4),complex);M[:,0,2:]=a;M[:,2:,0]=-a
 return np.concatenate([np.concatenate([M,M],axis=-1),np.concatenate([M,M],axis=-1)],axis=-2)
def Uamp(p,q):
 P=np.linalg.inv(m.Spsi(p));Q=np.linalg.inv(m.Spsi(-q))
 return P@m.Sleft(p,[],0)@U_B(-p,-q)@m.Sright(-q,[],0)@Q
q=np.array([[0.,0.,.013,0.]])
print('upper dotted derivative matrix',V)
for mu in range(4):
 spin=int(np.argmax(abs(V[:,mu]))+2)
 p=np.zeros((1,4));p[0,mu]=.007
 f=Uamp(p,q);g=Uamp(-p,q)
 der=(f[0,0,spin]-g[0,0,spin])/.014;den=1j*G[mu,0,spin]
 print('axis',mu,'spin',spin,'derivative',der,'native denominator',den,'normalized',der/den)
 assert abs(der/den-1)<1e-12
print('PASS exact native U root-leg sign, independent nonzero q')
