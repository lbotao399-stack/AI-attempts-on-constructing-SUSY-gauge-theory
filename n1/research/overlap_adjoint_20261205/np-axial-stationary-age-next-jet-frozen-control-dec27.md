# Higher large-age coefficient: frozen-harmonic control and actual local jet target

Research-only. The actual finite-age inherited endpoint requires primitive combined stationary source tensors and native derivative cofactors. The following controlled frozen-harmonic model deliberately replaces the primitive T(p1) by T(0) and drops primitive mixed U and native Z0 cofactor corrections. It tests finite cumulative free end errors and their parity, not physical NLO or native finite-age value.

Set η=M^-1, s=|u|². Exact finite sinc identity yields w_M=w(1+sη²/6+O(η⁴s²)), and stationary fine free vector v_f(ηu)η=(2u/s)(1−sη²/3+O(η⁴s²)). The latter follows from w(p)^2=1−|p|²/3+O(|p|⁴) and nonprimary aliases order eight; compact away zero bounds remainder uniformly in centered box. Thus A_M=¼Σ w_M² (ηv_f)(ηv_f)^T=A+η² A_1+O(η⁴), A_1=−C/3 with C=Σw² uuᵀ/s. Weight derivative A'_M=A'+η² A'_1+O(η⁴), A'_1=(−C'+2D)/3, C'=Σ(w²)' uuᵀ/s, D=Σw² u_e uuᵀ/s². Similarly z_M=Σ(w_M²)'ηv_f=z+η² z_1+O(η⁴), z_1=4Ce/3. The coarse v and d=∂_e v fixed by exact stationary law, do not put d=y_M+z_M at finite M! Uniform weighted fourth moments are summable (W_r² decays 8th power each axis); soft derivative w'_M=O(p), and omitted centered aliases O(M^-7) give justified η² expansion in normalized integral. In frozen harmonic case constant P±/M selectors vanish exactly.

Let b1=tr A1,b'1=tr A'1,y1=2b1 e−4A1e, wvec1=2(v·z1)v−v²z1, r0=1+v². Differentiating scalar limit gives exact frozen coefficient
 B_free=(CA/κ)∫[2 y1·(d−wvec)/r0²−2 y·wvec1/r0²−4(2eᵀA'1 v−b'1 v_e)/r0].
No finite mesh sign certificate for B_free; numerical tests below compare exact finite cumulative free expressions and Taylor coefficient.

N6 R1 (coarse R2): limit .030638544078906926; M3 .02727991634960153 (M²diff −.03022764956374857), M9 .03024062190397487 (−.03223169616949661), M27 .030594007199539506 (−.032467385058849496), M81 .030633591519608355 (−.032493741557929404). Analytic coefficient N6 −.03249704052861046. N8 limit .03099219858330409; M3 .02755179630414807 (−.03096362051240418), M9 .03058495262482301 (−.03298692263696746), M27 .030946622878635748 (−.03322468870322248), M81 .030987130563919107 (−.03325127518487763). Analytic N8 coefficient −.033254602626566404, N12 −.03319255132720378, N20 −.03319250814331767. All CA=2 κ=1. Algebraic convergence is quantitatively confirmed in this model.

## Actual second coefficient via finite primitive jets

Under combined stationary T analytic and mixed U first moments, fixed alias normalized end matrices E(η),F(η),D_E(η),D_F(η) admit Taylor coefficients with leading continuum ends from scalar proof. Write E0=−w E_c X_u, F0=w X_u H_+, E1=w E_c P_-, F1=w P_+ H_+, E2=−s E0/6, F2=−s F0/6. For differentiated ends use exact finite formula in finite-rate note, differentiate in η; pure phase D0,D1 follow by w',S∞ replacement, D2 includes universal S1 from z1 plus w u_e/3 derivative and native Z0_f quadratic cofactor. In particular native correction explicitly uses lim η^-2 Z0(ηu)=Z_{0,2}(u) (fixed analytic quadratic leading term), J_f Z0 I_f→−X_u Z_{0,2}(u) X_u, and S_Z/η→−Σ w² E_c X_u Z_{0,2}(u) X_u. No need evaluate all hard stationary momenta to get this old-age Taylor correction; all those free endpoint symbols explicit.

Let T_k(u)=[η^k]T(ηu), k=0,1,2, and U_k^L,U_k^R=[η^k] mixed primitive tensor, k=0,1. T0 harmonic known; T1/T2 only first two primitive momentum derivatives, U0/U1 only value and first derivative. With final reader contractions ℓ_phase, ℓ_plus and ℓ_conn exactly as prior age formula, actual coefficient B in M²p_{a,h}=A_const+η²B+o(η²) is sum over aliases and normalized p integral of:
- four T terms ℓ_phase(F_i⊗E_j T_k), ℓ_plus(F_i⊗D_{E,j} T_k), ℓ_plus(D_{F,i}⊗E_j T_k), ℓ_conn(F_i⊗E_j T_k), summed i+j+k=2, with original phase minus convention;
- two mixed U terms ℓ_plus(F_i⊗E_j U_k^{L/R}), summed i+j+k=1, since inherited source factor η.
This is the exact finite-jet coefficient target; no independent additional primitive Hessian beyond T2, U1 and free native graph jet. Inversion parity from finite-rate note cancels coefficient η once all selectors/source signs included. Higher even expansion needs sufficient analytic moments and the same native endpoint parity; not asserted for actual masks. This provides actual stationary finite-age tail correction if those finite jets are computed from stationary source recurrence, not an absolute physical κ coefficient.

## Code: finite frozen-end replay
```python
import numpy as np,itertools,time
pi=np.pi
def vf(pts,R=1):
 v=np.zeros_like(pts)
 for r in itertools.product(range(-R,R+1),repeat=4):
  u=pts+2*pi*np.array(r);s=np.sum(u*u,axis=1)
  w2=np.prod(np.sinc(u/(2*pi))**8,axis=1)
  v+=2*(w2/s)[:,None]*u
 return v
def coarse(pts,R=2):
 N=len(pts);v=np.zeros_like(pts);z=v.copy();A=np.zeros((N,4,4));b=np.zeros(N)
 for r in itertools.product(range(-R,R+1),repeat=4):
  u=pts+2*pi*np.array(r);s=np.sum(u*u,axis=1);w2=np.prod(np.sinc(u/(2*pi))**8,axis=1)
  f=8*(.5/np.tan(u[:,0]/2)-1/u[:,0])
  v+=2*(w2/s)[:,None]*u;z+=2*(w2*f/s)[:,None]*u
  A+=(w2/s**2)[:,None,None]*u[:,:,None]*u[:,None,:];b+=w2/s
 y=2*b[:,None]*np.array([1,0,0,0])-4*A[:,:,0];return v,y+z
def frozen(pts,M,R=1):
 N=len(pts);v,d=coarse(pts,2);z=np.zeros_like(v);A=np.zeros((N,4,4));Aw=A.copy()
 for r in itertools.product(range(-R,R+1),repeat=4):
  u=pts+2*pi*np.array(r);s=np.sum(u*u,axis=1)
  if M==np.inf:
   w2=np.prod(np.sinc(u/(2*pi))**8,axis=1);f=8*(.5/np.tan(u[:,0]/2)-1/u[:,0]);x=2*u/s[:,None]
  else:
   w2=np.prod((np.sinc(u/(2*pi))/np.sinc(u/(M*2*pi)))**8,axis=1)
   f=8*(.5/np.tan(u[:,0]/2)-.5/M/np.tan(u[:,0]/(2*M)))
   x=vf(u/M)/M
  z+=(w2*f)[:,None]*x;A+=(w2/4)[:,None,None]*x[:,:,None]*x[:,None,:];Aw+=(w2*f/4)[:,None,None]*x[:,:,None]*x[:,None,:]
 b=np.trace(A,axis1=1,axis2=2);bw=np.trace(Aw,axis1=1,axis2=2);y=2*b[:,None]*np.array([1,0,0,0])-4*A[:,:,0]
 rr=1+np.sum(v*v,axis=1);wvec=2*np.sum(v*z,axis=1)[:,None]*v-np.sum(v*v,axis=1)[:,None]*z
 pa=2*(2*np.sum(y*(d-wvec),axis=1)/rr**2-4*(2*np.sum(Aw[:,:,0]*v,axis=1)-bw*v[:,0])/rr)
 return float(pa.mean())
for N in [6,8]:
 pts=2*pi*(np.array(list(itertools.product(range(N),repeat=4)))+.5)/N-pi
 lim=frozen(pts,np.inf); print('N',N,'lim',lim,flush=True)
 for M in [3,9,27,81]:
  q=frozen(pts,M);print('M',M,'value',q,'diff',q-lim,'M²diff',M*M*(q-lim),flush=True)

```

## Code: analytic frozen second coefficient
```python

import numpy as np,itertools, math
pi=np.pi
def coeff(pts,R=1):
 N=len(pts);v=np.zeros_like(pts);z=v.copy();A=np.zeros((N,4,4));Aw=A.copy();C=A.copy();Cw=A.copy();D=A.copy()
 for r in itertools.product(range(-R,R+1),repeat=4):
  u=pts+2*pi*np.array(r);s=np.sum(u*u,axis=1);w2=np.prod(np.sinc(u/(2*pi))**8,axis=1);f=8*(.5/np.tan(u[:,0]/2)-1/u[:,0]);uu=u[:,:,None]*u[:,None,:]
  v+=2*(w2/s)[:,None]*u;z+=2*(w2*f/s)[:,None]*u
  A+=(w2/s**2)[:,None,None]*uu;Aw+=(w2*f/s**2)[:,None,None]*uu;C+=(w2/s)[:,None,None]*uu;Cw+=(w2*f/s)[:,None,None]*uu;D+=(w2*u[:,0]/s**2)[:,None,None]*uu
 b=np.trace(A,axis1=1,axis2=2);bw=np.trace(Aw,axis1=1,axis2=2);y=2*b[:,None]*np.array([1,0,0,0])-4*A[:,:,0];d=y+z
 A1=-C/3;Aw1=(-Cw+2*D)/3;z1=4*C[:,:,0]/3
 b1=np.trace(A1,axis1=1,axis2=2);bw1=np.trace(Aw1,axis1=1,axis2=2);y1=2*b1[:,None]*np.array([1,0,0,0])-4*A1[:,:,0]
 rr=1+np.sum(v*v,axis=1);wvec=2*np.sum(v*z,axis=1)[:,None]*v-np.sum(v*v,axis=1)[:,None]*z;wvec1=2*np.sum(v*z1,axis=1)[:,None]*v-np.sum(v*v,axis=1)[:,None]*z1
 pa1=2*(2*np.sum(y1*(d-wvec),axis=1)/rr**2-2*np.sum(y*wvec1,axis=1)/rr**2-4*(2*np.sum(Aw1[:,:,0]*v,axis=1)-bw1*v[:,0])/rr)
 return float(pa1.mean())
for N in [6,8,12,20]:
 pts=2*pi*(np.array(list(itertools.product(range(N),repeat=4)))+.5)/N-pi
 print('N',N,'M^-2 coefficient',coeff(pts),flush=True)

```
