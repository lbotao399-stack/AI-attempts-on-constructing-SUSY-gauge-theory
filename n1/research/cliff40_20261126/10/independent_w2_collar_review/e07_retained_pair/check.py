from fractions import Fraction as F
import json
def scalar_schur(a,b,c,z):return a-z-b*b/(c-z)
a,b,c=F(1,16),F(1,2),F(2)
lo,hi=F(-1,8),F(-1,32)
vals=[scalar_schur(a,b,c,z) for z in (lo,hi)]
assert vals[0]>0>vals[1]
# Approx response to (c-z) x=b with exact residual on each endpoint.
approx=[]
for z,w0 in zip((lo,hi),(F(1,4),F(1,4))):
    res=abs(b-(c-z)*w0)
    err=abs(b)*res/(c-abs(z))
    center=a-z-b*w0
    approx.append(dict(z=str(z),true_residual=str(res),Schur_interval=[str(center-err),str(center+err)]))
    assert center-err<=scalar_schur(a,b,c,z)<=center+err
# A Kramers low pair at exact zero cannot get a sign from gap of complement.
assert scalar_schur(F(1,8),b,c,F(0))==0
# Same probe and complement abs gap, but if its inertia grade is not known it changes total sign.
toy=[(F(1),F(0),F(2)),(F(1),F(0),F(-2))]
assert [a*c for a,b,c in toy]==[2,-2]
# A mixed-sign complement with grading diag(1,-1) need not commute.
# For C=((2,k),(k,-2)), Re(GC)=diag(2,2), exact for any real k.
k=F(7,3)
GC=[[F(2),k],[-k,F(2)]]
assert [[(GC[i][j]+GC[j][i])/2 for j in range(2)] for i in range(2)]==[[2,0],[0,2]]
assert k!=0
# Positive exterior estimate cannot supply globally retained complement gap by subtraction.
assert F(1295,5184)-4<0
print(json.dumps(dict(status='PASS',scope='exact rational Kramers-paired toy and actual structural premises only; no solve',
    low_pair_bracket=[str(lo),str(hi)],schur_endpoint_values=list(map(str,vals)),one_vector_residual_examples=approx,
    same_probe_different_pf=[2,-2],exact_zero_gate='UNKNOWN',noncommuting_signed_complement_gate='Re(GC)=2 I'),indent=2))

