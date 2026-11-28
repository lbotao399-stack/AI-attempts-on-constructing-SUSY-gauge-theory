from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations
import json
born='e07_kl_b_source_annulus.py';X={}
exec(Path(born).read_text().split('# Odd antipodal')[0],X)
G=X['t'];q,b,c=(G[k]for k in ('q','b','c'))
A=G['active'];edges=set(G['all_edges']); word,plane,shift=map(G.__getitem__,('word','plane','sh'))
P=G['pla'];xx=((4,3,2,2),3); assert xx in G['source']
assert xx not in set(G['tree'])|G['Q']|A|G['wal']|{q,b,c}
loops=set().union(*(word((3,3,3,3),((i,1),)*6)for i in range(4)))
assert xx not in loops
B0=set().union(*(word((0,0,0,0),plane(i,j)[u:]+plane(i,j)[:u])for i,j in combinations(range(1,4),2) for u in range(4)))
assert xx not in B0
hxb={w for *_,w in P if xx in w}
assert len(hxb)==6 and all(not (set(w)&(A|{q,b,c})) for w in hxb)
def ends(z):return {z[0],shift(z[0],z[1],1)}
assert not (ends(xx)&(ends(q)|ends(b)))
leaves=[]
for t in (2,3,4):
 for xyz in product(range(6),repeat=3):
  for i,k in combinations(range(4),2):
   a=plane(i,k)
   for u in range(4):
    w=word((t,*xyz),a[u:]+a[:u])
    assert w.count(xx)<=1
    if xx in w:leaves.append((t,xyz,i,k,u))
assert len(leaves)==22
# x is at original I, direction spatial 3 away from unit-subspace
# exceptions on time5 axis1; no direct time shift derivative.
assert xx[1]==3
base='e07_kl_b_extended_holdout.json';a=json.loads(Path(base).read_text())
Ds=lambda k:F(a['directed'][k])
# The previous raw bounds can be applied with x literally fixed at I
# rather than averaged on its old radius rb. All ordinary, quiet, and
# b estimates are uniform in the fixed busy displacement and do not
# need x to move during the first steps. Freeze tree in same exact frame.
r0,r1=Ds('holdout_inner'),Ds('holdout_outer')
assert (r0,r1)==(F('1.95e-9'),F('2e-8'))
lo,hi=F('1e-9'),F('1e-8')
theta=hi/(1-hi*hi/4)
target_lo,target_hi=lo,hi
J=F(24);I=F(22);Cs=F('26.06633');S=F('.001')+100*X['rb'];h=X['h']
assert F('.01')+max(r1,hi)+X['Q1']<F('.01001')
assert I/(1-I*(20*X['rb']+16*X['Q1']+4*r1+2*hi))<J
# One physical link rank8 analytic derivatives. Direct curvature
# coefficient uses exact individual source-read incidence, including
# both temporal source slots and the original signed half factor.
Cder=F(8)*len(leaves)
g=2*S*Cs*J
g1=2*S*(Cder*J+Cs*J**2*2)
g2=2*S*(Cder*J+2*Cder*J**2*2+Cs*(2*J**3*4+J**2*4))
L1=4*J*2+48
L2=4*(J*4+(J*2)**2)+48
E=1/(1-L1*theta)
mom=F(3,5)*(hi**5-lo**5)/(hi**3-lo**3)/(1-hi*hi/4)**3
Dn=E*(L2+L1*L1)*mom/2
Nn=h*E*(g2+2*L1*g1+(L2+L1*L1)*g)*mom/2
U=(Ds('conditional_ratio_upper')+Nn)*(1-Dn)
assert U<0
Dlo=Ds('D_raw_lower')*(1-Dn); Nhi=U*Dlo
assert Nhi<0
gain=(hi**3*(1-hi*hi/4)-lo**3)/X['rb']**3
assert gain>F('6e34')
# Compare both independently specified b and x geometric Haar factors
# and original true D transport extra (normalizer remains uncut).
bs=Ds('b_Haar_gain_lower')
# An actual original earlier paired b certificate shares D0 reference;
# same opening bound 1−5m, ordinary and quiet exponent true. Old b raw
# denominator rel change <= previous wider original pad, uniformly.
pair='e07_kl_b_annulus_matched_pair.py';s=Path(pair).read_text()
PJ={};exec(s[:s.index('# Equal original Haar b')],PJ)
oldDhi=sum(PJ['Dhi'])
true_D_gain=bs*gain*Dlo/oldDhi
assert true_D_gain>F('6e37')
print('physical x exact direct leaves',len(leaves),xx)
print('true x raw N/D errors with all b mixed',*[float(z)for z in (Nn,Dn)])
print('paired actual same-D upper/raw upper, geometric x gain, true D gain vs original old b and x tiny cap',*[float(z)for z in (U,Nhi,gain,true_D_gain)])
srcs=[born,base,pair,'e07_kl_b_annulus_sparse_native_curvature.py','e07_kl_b_extended_holdout.py']
val=dict(x_chord_low=lo,x_chord_high=hi,b_chord_low=r0,b_chord_high=r1,x_N_error=Nn,x_D_error=Dn,same_native_ratio_upper=U,
 D_raw_lower=Dlo,N_raw_upper_per_bx_and_other_Haar=Nhi,x_Haar_gain_lower=gain,actual_D_gain_lower=true_D_gain)
Path('e07_kl_two_source_link_holdout.json').write_text(json.dumps(dict(scope='actual same t2/t4 common negative with complete angular b and x noncentral source variables, no ambient claim',
 x=xx,derivative_leaves=leaves,directed={k:str(v)for k,v in val.items()},pins={r:sha256(Path(r).read_bytes()).hexdigest()for r in srcs}),indent=2))
