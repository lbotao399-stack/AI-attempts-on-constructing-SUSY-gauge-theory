import contextlib,io,json
from fractions import Fraction as F
from decimal import Decimal
from pathlib import Path
from hashlib import sha256
from criterion import robust_drifts,weighted,exact_actions_key,reduce_character_bins,raw_sum,projective
p=Path(__file__).parent
fix='310dcb7032fa1bf2a7f5800a3eaf897a0dcf177c1af3fe7e73a97b6c6f38455b'
assert sha256((p/'aggregate.json').read_bytes()).hexdigest()==fix
with contextlib.redirect_stdout(io.StringIO()):import native_base as b
d=b.d;pt=d.point
def absbox(x):return pt(max(abs(x.lo),abs(x.hi)))
def rep(m):
 u,v=b.blocks(m)
 return {k:absbox(d.mul(pt(F(1,2)),d.add(u[k],v[k]))) for k in u}
# Absolute limits for centered e_r=(b_r-mu_A_r*b_Z)/Z_A before dividing by 1+zeta>=1/2.
tol={k:pt(v) for k,v in dict(c1=F(1,100),c2=F(1,100),tau1=F(1,100),tau2=F(3,40_000_000),
                             s1=F(1,100),s2=F(3,40_000_000)).items()}
de={k:d.mul(pt(2),v) for k,v in tol.items()}
truth=json.loads((p/'aggregate.json').read_bytes())['native_equal_weight']
out={}
for s,m in b.mass.items():
 base=rep(m)
 pp=robust_drifts(d,base,de,(('s2','tau1'),('s1','tau2')))
 dd=robust_drifts(d,base,de,(('c1','tau2'),('c2','tau1')))
 ub=Decimal(truth[s]['D'][1]); lb=Decimal(truth[s]['P'][0]); puh=Decimal(truth[s]['P'][1])
 assert d.u.add(ub,dd.hi)<Decimal('-4.5')
 plo=d.d.subtract(lb,pp.hi); phi=d.u.add(puh,pp.hi)
 if s=='lo':assert plo>Decimal('4e-8')
 if s=='hi':assert phi<Decimal('-4e-8')
 out[s]=dict(P_protected=[str(plo),str(phi)],D_upper=str(d.u.add(ub,dd.hi)),
             P_drift_upper=str(pp.hi),D_drift_upper=str(dd.hi))
# Exact-action/character packing regressions. Equal coefficients with
# opposite signs cancel in the CORRECT bin (before absolute bounds).
law=exact_actions_key(F(4),tuple([F(0)]*36),tuple([F(23328)]*36))
q2=exact_actions_key(F(4),(F(1),*law[1][1:]),law[2])
raws=[
 ((law,(0,11)),{'s2':F(1000)}),
 ((law,(0,11)),{'s2':F(-1000)}),
 ((law,(0,13)),{'s2':F(3)}),
 ((law,()),{'z':F(-5)}),
 ((law,()),{'z':F(5)}),
 ((q2,(0,11)),{'s2':F(-3),'z':F(0)})]
rec=reduce_character_bins(raws)
assert rec[law,(0,11)]=={'s2':F(0)} and rec[law,()]=={'z':F(0)} and len(rec)==4
assert sum(abs(v.get('s2',F(0))) for v in rec.values())==6
try:
 reduce_character_bins([((law,(1,)),{'z':F(1)})])
 raise AssertionError('signed partition entered nonempty character')
except ValueError as e: assert 'empty character' in str(e)
# False-positive regression: separate normalized means give +1/-2, while true
# raw weighted aggregation has both negative endpoints.
def marks(Z,s2):
 return weighted(dict(z=F(1),c1=F(0),c2=F(1),tau1=F(1),tau2=F(0),s1=F(0),s2=F(s2)),F(Z))
detail=[]
for x in (3,-3):
 A,B=marks(1,x),marks(9,-1)
 wrong=(A['s2']/A['z']+B['s2']/B['z'])/2
 raw=raw_sum([A,B]);true=raw['s2']/raw['z']
 assert true<0 and raw['c2']==raw['tau1']==raw['z']
 direct,zeta,eps=projective(A,B)
 assert true==direct['s2'] and zeta==9 and eps['s2']==-9*(1+x)
 detail.append([str(wrong),str(true)])
assert detail==[['1','-3/5'],['-2','-6/5']]
# Arbitrarily large common multiplicative offset cancels exactly, preserving
# source row ratios and signs despite raw absolute errors.
A=marks(1,3);B=weighted(A,F(1000000))
v,z,r=projective(A,B)
assert z==1000000 and not any(r.values()) and v['s2']==3
print(json.dumps(dict(scope='joint raw complement target on genuine finite two-orbit bracket; ambient estimates absent',native_receipt_sha256=fix,
    required_signed_partition_ratio_lower='-1/2',centered_residual_tol={k:v.wire() for k,v in tol.items()},
    certificate=out,action_character_control='only matching exact key cancels; distinct action or character retained',
    absolute_after_equal_bin_cancellation='6',wrong_separate_normalizer_vs_true=detail),indent=2))
