from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import json
p=Path('fifth-spin2-first-q-moment.py')
assert sha256(p.read_bytes()).hexdigest()=='6e2e590f6af0f2e0720ecc25a8194210eeff91a8ba0c6ed73d8bf3aec33028ec'
t=p.read_text();exec(compile(t[:t.index('qnorm=')].rsplit('rh=',1)[0],str(p),'exec'),globals())
# Orthogonal literal q and active s/w axes, actual original field, not sampled fit.
xq=ivf(F(5,8));xs=ivf(F(9,16));pq=iv.sqrt(1-xq*xq);ps=iv.sqrt(1-xs*xs)
q=[xq,pq,I(0),I(0)];active=[xs,I(0),ps,I(0)]
rh=iv.sqrt(1-x*x)
zz=delta([I(1),I(0),I(0),I(0)])
di=delta(active)
def trI(M):
 V,E=M
 a=float(np.trace(V).real)
 u=float(inflate(np.sum(np.diag(E))+2.**-48*np.sum(ab0(np.diag(V)))))
 return d((a,u))
# Analytically exact normalized Lebedev 26 rule; verify all even coordinate
# moments <=6 and odd by component reflections. Axial nodes and one edge plane
# have zero for both off-diagonal P2 tests and need no native solve.
for f,g,k in product(range(4),repeat=3):
 if f+g+k>3:continue
 def df(f):return 1 if f<1 else (2*f-1)*df(f-1)
 raw=(F(2,21)*sum(int(all(v==0 for j,v in enumerate((f,g,k)) if j!=i))for i in range(3))+
 F(16,105*2**(f+g+k))*sum(int(i==0) for i in (f,g,k))+F(72,280*3**(f+g+k)))
 assert raw==F(df(f)*df(g)*df(k),df(f+g+k+1))
D=[]
for j in (0,2):
 for a,b in product((-1,1),repeat=2):
  u=[I(0)]*3;u[1]=I(a)/iv.sqrt(I(2));u[j]=I(b)/iv.sqrt(I(2))
  D.append((u,F(4,105)))
for ss in product((-1,1),repeat=3):
 D.append(([I(z)/iv.sqrt(I(3)) for z in ss],F(9,280)))
assert len(D)==16
HH=[(u,w,delta([x]+[rh*v for v in u])) for u,w in D]
# Four actual drivers: sym and anti of s and of w, with two independent probes.
Dd=[]
for j in (1,3):
 b=[zz]*5;b[j]=di;b=DB(b)
 s=M(B(np.eye(60)*0.5),A(b,tr(b)));anti=A(b,s,-1);Dd += [s,anti]
KD=[M(z,K)for z in Dd]
src=scalecomb(R,pack(q[1:]));T=[[d((0,0))for _ in range(2)]for _ in Dd];ct=0
for i,(r,dr,_) in enumerate(rr0):
 n=(i//12)+3;Wm=ivD((weight(n)-weight(5-n))/12)
 Pn=scalecomb(P,pack(r[1:]))
 fs=[scalecomb((F0[0][j],F0[1][j]),pack(q[1:])) for j in range(3)]
 direct=scalecomb(tuple(np.array([z[j] for z in fs]) for j in range(2)),pack(r[1:]))
 for u,w,dh in HH:
  ct+=1
  W=tuple(ivD(ivf(w*F(15,2))*u[1]*u[j])*Wm for j in (0,2))
  d0=DB([zz,zz,dr,zz,dh]);M0=A(idem(60),M(d0,K))
  f,pf,_,_=fact(M0);pf=d(pf)
  X=f(M(d0,src));Tsrc=A(src,M(K,X),-1)
  obs=diagmark(A(direct,M(Pn,X),-1))
  for k,dist in enumerate(Dd):
   dx=f(M(dist,Tsrc))
   dObs=diagmark(A(B(np.zeros((4,4))),M(Pn,dx),-1))
   ell=trI(f(KD[k]))*d((F(1,2),0))
   val=pf*(dObs+ell*obs)
   for j in (0,1):T[k][j]=T[k][j]+W[j]*val
assert ct==576
# alpha T_anti=alpha*s0*ST(qvec*svec), beta T_sym=beta*ST((qvec cross svec)*svec).
aa=[];bb=[]
for k in (0,2):
 assert T[k][0].l<=0<=T[k][0].h and T[k+1][1].l<=0<=T[k+1][1].h
 aa.append(T[k+1][0].div(ivD(xs*pq*ps/2)))
 bb.append(T[k][1].div(ivD(pq*ps**2/2)))
R40=rad(0,ivf(40));R24=rad(0,ivf(24))
ch=4*rad(2,ivf(40))/R40-1
qmom=(rad(1,ivf(24))-rad(3,ivf(24)))/R24
g1=ivD((-I(10)/9)*(ch/3)*qmom*(rad(2,ivf(40))-rad(4,ivf(40)))/R40)
g2=ivD((-I(2)/3)*(ch/3)*qmom*(R40-2*rad(2,ivf(40))+rad(4,ivf(40)))/R40)
Ms=[g1*a+g2*b for a,b in zip(aa,bb)]
old=Path('fifth-spin2-first-q-moment.json')
assert sha256(old.read_bytes()).hexdigest()=='1cb5718dedc4271b8da1131dabf96fcbe3a0f28e0c989e0f95940f1c689a123e'
q0=DI(*map(F,json.loads(old.read_text())['full_qsw_k0_native_linear_q_term_signed_exact']))
out=q0+sum(Ms,d((0,0)))
assert any(z.l>0 or z.h<0 for z in Ms)
print(json.dumps(dict(status='TRUE_NATIVE_COMPLETE_SPATIAL_S_W_FIRST_KINETIC_MOMENTS_ORIGINAL_P2',
 evaluated_native_r_h=ct, h_points=16,skip_exact_zero_Lebedev_points=10,
 genuine_native_cross_mode_zero_control_intervals_display=[[fl(a) for a in v]for v in T],
 true_T_anti_alpha_intervals_display=list(map(fl,aa)),true_T_sym_beta_intervals_display=list(map(fl,bb)),
 exact_spatial_anti_radial_factor_display=fl(g1),exact_spatial_sym_radial_factor_display=fl(g2),
 full_qsw_k0_first_s_and_w_moments_display=list(map(fl,Ms)),full_qsw_k0_first_s_and_w_moments_exact=list(map(intv,Ms)),
 full_qsw_k0_all_first_q_s_w_sum_display=fl(out),full_qsw_k0_all_first_q_s_w_sum_exact=intv(out),
 none_of_full_kinetic_order_ge2_implied=True)))
