from fractions import Fraction as F
import json
gamma=F(5,7776)
delta=F(1,2**52)
xcap=F(6000) # sqrt(12)/gamma < 6000, exact fallback
assert 12<(gamma*xcap)**2 and gamma>16*delta
# D(U)-D(U0) norm <=16 delta; exact solution and analytic mark row bounds.
dx=16*delta*xcap/(gamma-16*delta)
d4_error=17280*dx+172800*delta*xcap
bb_error=2160*dx+17280*delta*xcap
# Conservative outward rounding of published exact center mark intervals.
d4_min=F('0.00389391210994')
minus_bb_min=F('0.01435249966375')
assert d4_min>d4_error and minus_bb_min>bb_error
def gate(p,d,b,eF,eH):
    N=p*d-eF; H=p*b-eH
    if min(N,H)<=0:return {'status':'UNKNOWN','margins':[float(N),float(H)]}
    return {'status':'NEGATIVE_RATIO','margins':[float(N),float(H)],'ratio':[-float(1/H),-float(N)]}
assert gate(F(1,10),F(1,3),F(1,4),F(1,100),F(1,100))['status']=='NEGATIVE_RATIO'
assert gate(F(1,10),F(1,3),F(1,4),F(1,100),F(1,40))['status']=='UNKNOWN'
print(json.dumps(dict(status='PASS',scope='exact arithmetic at existing normalized N6 field, no solved data added',
    local_product_ball_radius=str(delta),positive_Pf_via_gap_floor=str(gamma-16*delta),X0_frobenius_upper=int(xcap),
    local_variation_caps={'D4':float(d4_error),'BB':float(bb_error)},
    local_positive_raw_floors={'D4':float(d4_min-d4_error),'minus_BB':float(minus_bb_min-bb_error)},
    Haar_ball_product_lower_exponent=4*6**4,whole_ensemble_evidence='UNKNOWN: neither weighted good mass nor adverse mark moments certified'),indent=2))

