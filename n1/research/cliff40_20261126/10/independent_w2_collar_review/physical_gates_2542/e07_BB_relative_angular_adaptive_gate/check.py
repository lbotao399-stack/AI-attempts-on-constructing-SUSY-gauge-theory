from fractions import Fraction as F
import json,sys
eps=F(706,10**573)
def I(pair):
 l,u=map(F,pair);assert l<=u;return l,u
def gate(G,R2,R3,P0=None):
 g,Ghi=I(G); a,b=I(R2); c,d=I(R3)
 assert 0<=g<=Ghi and F(-1,2)<=a<=b<=1 and -1<=c<=d<=1
 lo=max(a+c-1,-b-(1+d)/2)
 hi=min(F(1,2)+b-c/2,1+d-a)
 if P0 is not None:
  p,q=I(P0);assert 0<=p<=q<=1
  lo=max(lo,3*p-b-(1+d)/2);hi=min(hi,3*q-a-(1+c)/2)
 assert lo<=hi
 if lo*g>eps: return ('POSITIVE',lo,hi)
 if -hi*g>eps: return ('NEGATIVE',lo,hi)
 if g<=eps:return ('NEED_AP_MARK_MARGIN',lo,hi)
 m=(a+b)/2;n=(c+d)/2
 ll=max(m+n-1,-m-(1+n)/2);uu=min(F(1,2)+m-n/2,1+n-m)
 if ll*g<=eps and -uu*g<=eps and P0 is None:return ('PIVOT_MARKED_K0_FRACTION',lo,hi)
 return ('REFINE_ANGULAR_OR_MARKED_INTERVAL',lo,hi)
if len(sys.argv)>1:
 x=json.load(open(sys.argv[1]))
 r,lo,hi=gate(x['BB_AP'],x['r2'],x['r3'],x.get('p0'))
 print(json.dumps(dict(arithmetic_result=r,lower=str(lo),upper=str(hi),actual_source_provenance_not_checked=True)));raise SystemExit
assert gate(['1e-4','1e-3'],['.8','.9'],['.7','.8'])[0]=='POSITIVE'
assert gate(['1e-4','1e-3'],['1','1'],['-1','-1'])[0]=='NEGATIVE'
assert gate(['1e-4','1e-3'],['.25','.25'],['0','0'])[0]=='PIVOT_MARKED_K0_FRACTION'
assert gate(['1e-4','1e-3'],['.25','.25'],['0','0'],['.4','.5'])[0]=='POSITIVE'
c=706; cm=7776;m1=F(10**7)+F(1,10**579);m2=F(10**14)+F(1,10**580);rv=1+F(1,10**580)
L=c*cm*(rv*m2+rv*rv*m1*m1)
assert L<2*10**21
print(json.dumps(dict(status='PASS',epsilon_B='7.06e-571',positive_odd_partition_discards_partition_ratio_from_lower_gate=True,adaptive_marked_k0_route='exact LP from r2,r3, then p0 if irresolvable',native_BB_mass_abs_derivative_cap='2e21',real_same_partial_moments_measured=False),indent=2))
