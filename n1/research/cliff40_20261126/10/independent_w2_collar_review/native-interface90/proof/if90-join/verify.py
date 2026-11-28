from pathlib import Path
from fractions import Fraction as Q
from math import factorial as f
import json
from hashlib import sha256
import contextlib, io, runpy
src=Path('native48_orbit_shell_sixth_interface89_exact.py').read_text()
exec(src.split('def raw')[0])
# Freeze actual previous five factor error constants and full first-order subset arithmetic.
exec(src[src.index("oldrank=json.load"):src.index("q87=(4,7,8,4)")])
D=Path('if90-join')
Z,K,S,T=[tuple(map(Q,row)) for row in json.loads((D/'n11-8-125.json').read_text())]
C=1144
K,T=sub(K,mul(Z,(C,C))),sub(T,mul(S,(C,C)))
S,T=add(S,mul(Z,(7,7))),add(T,mul(K,(7,7)))
assert Z[0]>0
def mx(z):return max(map(abs,z))
def ceil_exp(x):
 N=48
 return sum(x**i/f(i) for i in range(N+1))+(x**(N+1)/f(N+1))/(1-x/Q(N+2))
# exp(g) Chebyshev T_m(g/8) coefficient: 2 I_m(8) at m>0. Use
# 2 * 4^m/m! * exp(16/(m+1)); tail m≥p is geometric with r≤4/(p+1).
def uniform_cheb_tail(p):
 return 2*Q(4**p,f(p))*ceil_exp(Q(16,p+1))/(1-Q(4,p+1))
# Integral/quadrature each normalized positive; C-even angular and symmetric q
# yield actual relative reference denominator at least E[V] by Jensen.
q0=2*uniform_cheb_tail(22)
qk=16*uniform_cheb_tail(21)
assert q0<Q('1.520e-7') and qk<Q('6.968e-6')
E,Smax,ks=Q(1216),Q(14),Q(400)
# The q-dependent factors have no source; conditional s curvature averages
# invariantly before absolute control. |centered k of V| <= E+8.
q0s=[q0,(E+8)*q0+qk,Smax*q0,((E+8)*Smax+ks)*q0+Smax*qk]
rank=[v0,E*v0+k0,Smax*v0,(E*Smax+ks)*v0+Smax*k0]
old=list(map(Q,['1e-8','1e-4','1e-6','.01']))
# Iterative comparison; finite n=125 residual for new q h5 and primitive caps
# is dominated by these inherited finite pads (same-or-smaller modal leakage).
# Rank/finite errors are bounded at each q before quadrature: quadrature Z
# ratio <=1+q0, so scale these contributions accordingly.
rad=[a+(1+q0)*(b+c) for a,b,c in zip(q0s,rank,old)]
outside=list(map(Q,['.000225672','.288567957','.003221965','4.240961874']))
with contextlib.redirect_stdout(io.StringIO()):
 fgate=runpy.run_path('if90_sufficient_gate.py')
assert all(fgate[k]<=d for k,d in zip(('x0','xK','xS','xT'),outside))
r=[(x+y)/(1-rad[0]) for x,y in zip(rad,outside)]
z0,zk,zs,zt=[pad(j,Z[1]*den) for j,den in zip((Z,K,S,T),r)]
assert z0[0]>0
def mixed(j):
 a,b,c,d=j
 return sub(div(d,a),mul(div(b,a),div(c,a)))
Rfar=mixed((z0,zk,zs,zt))
Rnom=mixed((Z,K,S,T))
Rrad=mixed(tuple(pad(j,Z[1]*x/(1-rad[0])) for j,x in zip((Z,K,S,T),rad)))
cap=[mx(div(j,z0)) for j in (zk,zs,zt)]
convert=lambda a:[float(x) for x in a]
def dec_out(x):
 N=10**12
 def asstr(a):
  p='-' if a<0 else ''; a=abs(a);u,r=divmod(a,N);return f'{p}{u}.{r:012}'
 return [asstr(x[0].numerator*N//x[0].denominator),asstr(-((-x[1].numerator*N)//x[1].denominator))]
custody_names=['native48_orbit_shell_sixth_4ax_input_125.txt','native48_orbit_shell_sixth_detpayload_input_125.txt',
 'native48_orbit_shell_sixth_interface89_exact.py','if90_sufficient_gate.py',
 'if90-join/topology.py','if90-join/node_moments.py','if90-join/verify.py','if90-join/near.cpp','if90-join/det.cpp','if90-join/n11.weights','if90-join/n11-8-125.json']
custody={n:sha256(Path(n).read_bytes()).hexdigest() for n in custody_names}
receipt=dict(nodes=11,old_terms=8,each_local_radial_rule=125,nominal=convert(Rnom),
 radial_reference=convert(Rrad),actual_anchored=convert(Rfar),strict_negative=Rfar[1]<0,
 actual_anchored_outward_decimal_12=dec_out(Rfar),full_orbit_claimed=False,sha256=custody,scope="true native C16 fixed four +e0 pins all 90 right (64 cap +26 jointly integrated distal), ten original marks, k=1; not full orbit",
 raw_W_jet_numerical_and_old_rank_bound=convert(rad),raw_W_jet_angular_shell_bound=convert(outside),
 q11_uniform_cheb=convert((q0,qk)),abs_final_score_caps=convert(cap))
print(json.dumps(receipt,indent=2))
(D/'verified.json').write_text(json.dumps(receipt,indent=2)+'\n')
