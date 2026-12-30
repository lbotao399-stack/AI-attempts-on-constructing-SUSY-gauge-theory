"""Complete selected 2-complex-mode Gaussian ideal CQC contraction, NOT full/native forcing."""
from pathlib import Path
import subprocess,sys,os,json,runpy
import numpy as np
from math import pi
here=Path(__file__).parent
helper=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_overlap_q_hessian.py')
def hel(s):
 env=dict(os.environ,HEL_SIGN=str(s),OPENBLAS_NUM_THREADS='1')
 result=subprocess.run([sys.executable,str(here/'check_selected_two_mode_axial_dec27.py'),str(helper)],env=env,check=True,capture_output=True,text=True)
 print(result.stdout,flush=True)
 rows=[line[len('RESULT_JSON '):] for line in result.stdout.splitlines()if line.startswith('RESULT_JSON ')]
 assert len(rows)==1
 row=json.loads(rows[0]);assert row['helicity']==s and row['Coff']<1e-11 and row['Cdiagdiff']<1e-11
 return row['Cdiag'],np.array([complex(*z) for z in row['axial']])
cplus,aplus=hel(1);cminus,aminus=hel(-1)
assert abs(cplus-cminus)<1e-12
# Independent scalar Sherman–Morrison for the principal transverse marginal.
L=3;J=6;Nc=4;Nf=L*Nc;kappa=1.
kl=(2*pi/Nc+2*pi*np.arange(-1,2))/L
box=np.sin(L*kl/2)/(L*np.sin(kl/2));ql=box**J/L
Gl=1/(4*np.sin(kl/2)**2)
den=1/kappa+np.sum(ql**2*Gl)
c=Gl[1]-(Gl[1]*ql[1])**2/den
assert abs(c-cplus)<1e-11
# Positive local linear profile x_1/L = i/L d/dP_1 e^{-iP*x}.
hess=runpy.run_path(str(helper))['hessian']
k=np.array([pi/6,0.,0.,0.]);axis=np.array([0.,1.,0.,0.])
def H(d,mu=2,nu=3):return hess((Nf,)*4,k,d*axis-k,mu,nu)
h0=H(0.);assert abs(h0)<1e-12
Ds=[];Rs=[]
for ep in [.02,.01,.005]:
 D=(H(ep)-H(-ep))/(2*ep);Ds.append(D)
 if len(Ds)>1:Rs.append((4*Ds[-1]-Ds[-2])/3)
 print('q delta',ep,'central derivative',D,'Richardson',Rs[-1]if Rs else None,flush=True)
swap=(H(.005,3,2)-H(-.005,3,2))/.01
assert abs(swap+Ds[-1])<1e-12 and abs(Rs[-1]-Rs[-2])<1e-8
assert max(abs(aplus+aminus))<1e-10
q=Rs[-1].real/L # Q_23=i*q, Q_32=-i*q by linear pseudoscalar symmetry.
# Directional Y'' is 2 B(v,vbar). Helix difference /4 = i(B_32-B_23).
d=(aplus[1]-aminus[1]).real/4
# Full 2-complex-mode connected circular Gaussian Wick:
# q=z^T Q zbar, y=z^T B zbar/Vf, Cov(q,y)=c^2 Tr(Q B)/Vf = c^2 q*d/Vf.
per_color=c*c*q*d/Nf**4;three_colors=3*per_color
print('SELECTED_RESULT '+json.dumps({'c':c,'q_fine_profile_derived':float(q),'helical_B':float(d),'V_f':Nf**4,'per_color_axial_over_h2':float(per_color),'three_color_axial_over_h2':float(three_colors),'derivative_richardson_difference':float(abs(Rs[-1]-Rs[-2]))}))
