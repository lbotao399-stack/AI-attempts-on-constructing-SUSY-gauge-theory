from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
root='e07_kl_outer_radial_mass_target.py'
src=Path(root).read_text()
inner=src[:src.index('start=F(s')]
charts=[];dep=[root]
for ii in (2,4):
 inner_i=inner.replace('_p_4.json',f'_p_{ii}.json').replace('_1_4.json',f'_1_{ii}.json').replace("==4 and old['count']",f"=={ii} and old['count']")
 ns={};exec(inner_i,ns)
 charts.append(ns);dep += [ns[x] for x in ('ref','prt')]
h=ns['h'];m=ns['m'];M2=ns['M2']
# A separate max per atom is not enough under mixed charts for covariance:
# extract joint maxima for f, f_m and relative log density tangent.
A,G,L=(max(chart[key] for chart in charts) for key in ('a','g','b'))
L1=h*(G+2*A*L)+ns['wgauge'];eps=L1*m+M2*m*m/2
transport='e07_kl_actual_outer_complement.py';tr=Path(transport).read_text()
# Load exact b center, original quiet radii, physical word/tree and standard budgets.
E={};exec(tr[:tr.index("ratio=F(shell['ratio_lower'])")],E)
rb,Q1,n,t=map(E.__getitem__,('B0','Q1','n','t'))
b,q,source,pla=map(E.__getitem__,('b','q','source','pla'))
assert E['distance2']>(2*rb)**2 and t==F('1e-19') and Q1==F('2e-10')
assert q not in source
# Single original b displacement at fixed e,w,c moves exactly b and q.
# Lipschitz q=w b e c^-1 saturates the b chord; no other physical link moves.
# Its six each incident physical Wilson terms share the marked one.
hitsb={z for z in pla if b in z[3]};hitsq={z for z in pla if q in z[3]}
assert (len(hitsb),len(hitsq),len(hitsb&hitsq))==(6,6,1)
assert set(next(iter(hitsb&hitsq))[3]) == {q,E['c'],((5,0,0,1),0),b}
# B0 has only spatial clover leaves at t0; b is spatial at t5, q temporal.
assert b[0][0]==5 and q[1]==0
I,J,C,S=map(E.__getitem__,('I','J','C','S'))
B=2*t
# Whole native rank <=16 and operator norm <=4B for the b/q difference
# by summing two rank-eight local changes. Use Frobenius guard on b-only
# source motion after q, conservative actual full source <=15000B.
d=4*B; lg=(8*J*d)/(1-J*d)+80*B
bg=2*(15000*B*J*S+C*I*J*d*S)
# All other busy motion independently rb after this literal center move.
d0=20*rb
l0=7776*J*d0/(1-J*d0)+16*8*7776*rb
g0=2*(15000*rb*J*(S+100*rb)+(C+15000*B)*J*J*d0*(S+100*rb)+(C+15000*B)*J*100*rb)
assert I/(1-I*(d+d0+16*Q1))<J
a0=2*C*I*S
dR=h*(bg+g0+a0*(lg+l0))
# Exact quiet C,S budgets at shifted center, including actual b-only C.
# Import the existing 827-node quiet bound: it already paid wider B+rb.
Ns,Ds=E['Ns'],E['Ds']
pr='e07_true_shell_signed_cancellation.json';P=json.loads(Path(pr).read_text())
U=F(P['ratio_upper']); pad=eps+dR+Ns
out=(U+pad)*(1-Ds)
assert out<-F('4e-14')
print('joint |Rprime(0)| / total mass displacement',float(L1),float(eps))
print('true rank16 b/q + remaining busy drift and quiet N drift',float(dR),float(Ns))
print('actual joint two-sheet strict ratio upper, all target',float(out))
dep += [pr,transport,ns['cur'],ns['pref'],'e07_kl_mass_outer_quiet_even_collar.py','e07_native_w_tilt_affine_exact.json']
Path('e07_kl_exact_shift_paired_radial_mass.json').write_text(json.dumps(dict(
 scope='original t2+t4 disjoint gauge-fixed outer collars, identical previous shifted t4 annulus and added t2 same exact exterior radii, signed joint ratio under original positive D, all target; no entire complement sign',
 direction_b=E['b'],stereo=str(t),busy_chord=str(rb),quiet_chord=str(Q1),quiet_directions=n,
 L1=str(L1),mass_pad=str(eps),busy_pad=str(dR),quiet_N_pad=str(Ns),native_same_Z_upper=str(out),
 input_sha256={f:sha256(Path(f).read_bytes()).hexdigest()for f in dep}),indent=2))
