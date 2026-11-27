from fractions import Fraction as F
from pathlib import Path
import argparse,hashlib,json
a=argparse.ArgumentParser()
a.add_argument('--signed-transfer-receipt',type=Path,required=True)
a.add_argument('--pointwise-mass-receipt',type=Path,required=True)
a=a.parse_args()
def read(p,h):
    b=p.read_bytes()
    assert hashlib.sha256(b).hexdigest()==h
    return json.loads(b)
T=read(a.signed_transfer_receipt,'404b17ecb009c4f580b11c0fad53b98099077000169384537e2fe58a402e1bd5')
M=read(a.pointwise_mass_receipt,'5ddca05ca036c85b92a733855f14c70d0c4cbbf18549f7bde74b75e8a30032ba')
assert M['marks']['BBox']['true_mark_all_masses'][1]<0<M['marks']['D4Box']['true_mark_all_masses'][0]
assert T['mass_abs_cap']=='1/41472' and T['rho']=='1/10000000'
assert T['verified_Haar_negative_support_upper']=='10^-14777' and T['verified_Haar_enlarged_bad_upper']=='10^-14770'
assert T['negative_vacuum_over_Pplus_upper']=='10^-494'
# Twist rotations remove unitarily on open two-bond path; T T† reduces to [[2,-1],[-1,2]], norm 3.
twice=[[2,-1],[-1,2]]
assert all(sum(twice[i][j]*v[j] for j in range(2))==ev*v[i]
           for v,ev in (((1,1),1),((1,-1),3)) for i in range(2))
# Vertex/source Fro^2, actual sink slice sizes and two weighted D4 bonds.
c2_BB=16*3 * (16*3*216)
j2=64*6*216
c2_D4=F(1,4)*3*(2*j2)*(16*3)
assert c2_BB==497664 and c2_D4==5971968
eta=F(1,41472);rho=F(1,10**7); P=7776
sigma=F(P,P-1)*((4+eta)**2+4)
Q=F(1,10**494)
out={}
for name,c2 in (('BB',c2_BB),('D4_x_B',c2_D4)):
    C=706 if name=='BB' else 2444
    assert C*C>c2
    # Search small exact integer exponent; squared comparison avoids floating roots.
    exp=next(k for k in range(5059,5070) if c2*sigma**(P-1)<10**(2*k))
    Bad=F(1,10**(14770-exp-9224))
    Neg=F(1,10**(14777-exp-9224))
    abs_cap=C/rho+Bad
    diff=2*(Q*abs_cap+Neg)/(1-Q)
    cap=F(1413 if name=='BB' else 4889,10**487)
    assert diff<cap
    out[name]=dict(physical_operator='raw original projected thermal point-spectator, not coherent Gram',
        exact_row_product_squared_bound=str(c2),rounded_C_good=C,raw_pf_mark_cap=f'10^{exp}',
        negative_mark_over_Zplus_cap=f'10^-{14777-exp-9224}',bad_mark_over_Zplus_cap=f'10^-{14770-exp-9224}',
        signed_minus_abs_cap_times_1e484=float(cap*10**484),
        proved_mantissa_times_1e484=float(diff*10**484))
print(json.dumps(dict(status='PASS',scope='same original signed β8 N6 law, bare |m|<=1/41472; both native spin projections',
    signed_transfer_commit_prefix='1f9df8b3',pointwise_sign_not_ensemble=True,rows=out),indent=2))

