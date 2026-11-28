from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
sys.path.insert(0,str(Path.cwd()))
exec(Path('if90-join/topology.py').read_text())
J=Path('if90-join/verified.json')
assert sha256(J.read_bytes()).hexdigest()=='854476ff5b87d58428eb838e528a0ae733ec23674b09b55175d3e45a5d3897be'
anchor=json.loads(J.read_text()); lo,hi=map(Q,anchor['actual_anchored_outward_decimal_12']); assert hi<0
W=v['W']; YA=set().union(*(v['fin'][x] for x in W)); allv=W|YA
EO={tuple(sorted((x,y))) for x in W for y in nb(x) if y not in YA}
All={tuple(sorted((x,y))) for x in allv for y in nb(x)}
assert len(W)==90 and len(YA)==326 and len(EO)==278 and len(All)==2886
assert all(len(nb(e))==8 and len(v['C1'][e]['odd'])==8 for e in YA)
B=tuple(sorted(map(tuple,v['D']['boundary'])))
assert B==((5,3,4,3),(5,3,8,3),(13,15,4,3),(13,15,8,3))
bridges=[]; opened=set()
for p in B:
 assert p not in allv
 touched=[(a,b) for a,b in sorted(All) if p in (a,b)]
 e,=touched; assert co(*e)==(1,0)
 other,=set(e)-{p}; assert other in YA
 assert all(co(other,j)[1]==0 for j in nb(other)); opened.add(other)
 bridges.append(e)
marks=[e for e in All if co(*e)[1]]
assert len(marks)==10 and all(abs(co(*e)[1])==1 for e in marks)
assert len(set(marks)&EO)==3 and not (set(bridges)&set(marks))
shape={}
for e in sorted(YA):
 if any(co(e,p)[1] for p in nb(e)):
  p,=[p for p in nb(e) if p in W]
  assert co(e,p)==(1,0)
  shape[e]=mm([co(e,a) for a in nb(e) if a!=p])
assert sorted(shape.values())==[[7,-1,1],[7,-1,3],[7,1,3]]
assert len(opened)==4 and not set(shape)&opened
ordinary=EO|{tuple(sorted((e,x))) for e in opened for x in nb(e)}
assert len(ordinary)==310
M=Q(4*(len(YA)-len(opened))+len(ordinary)); assert M==1598
R,R1,R2=Q(1,12),Q(7,864),(Q(2,6**3)+Q(3,6**4)+Q(3,6**5))/8
A0=Q(7,2); AP=3+6*(2*R+128*R1)
disjoint=[x[2] for x in shape.values()]
g2=sum(16*e-2 for e in disjoint); assert g2==106
Ulo=-3-R*g2-12*R1;Uhi=3+12*R1+A0*A0
U=max(abs(Ulo-Q(7,4)),abs(Uhi-Q(7,4)))
V=3+g2*(2*R+128*R1)+12*(4*R1+128*R2)+2*A0*AP
assert U<Q('13.7') and V==Q(1229,6) and AP==Q(92,9)
def bounds(d):
 b=4*d; C=1/(1-b); r=(2+8*C)*d*d; L=r/(1-r)
 N=b*C/(1-r); a=A0*N/2
 return (V*L,U*M*(2*L+L*L),
 U*((2+16*C)*d*d/(1-r)+L*b),
 2*a*(AP*N/2+A0*M*N/2+a*M*L+(A0*C/(2*(1-r))+a)*b))
def text(q):
 N=10**12;a=-((-q.numerator*N)//q.denominator);p='-' if a<0 else '';u,r=divmod(abs(a),N)
 return f'{p}{u}.{r:012}'
out={}
for n in [600,575,570,568,567,566]:
 d=Q(1,n); w=bounds(d); u=hi+sum(w)
 out[n]={'upper_delta':text(sum(w)),'upper_physical':text(u),'strict_negative':u<0,'four_link_product_Haar_lower':float((Q(21,100)*d**3)**4)}
assert out[575]['strict_negative']
assert not out[566]['strict_negative'] # this bound, not a positive actual witness
assert Q(21,100)<=Q(7,33)*Q(99,100) and 1-Q(1,64)>Q(99,100)**2
receipt=dict(anchor_sha=sha256(J.read_bytes()).hexdigest(),sign_chart='four SU(2) pins simultaneously, independent axis directions, each quaternion chord <=1/575; k=1',pins=B,primitive_pin_edges=bridges,opened_unmarked_C1=sorted(opened),mark_count=len(marks),effective_score_cap=int(M),three_source_fields=list(shape.values()),source=dict(cap_U_shifted=str(U),cap_V=str(V),cap_A=str(A0),cap_A_k=str(AP)),radii=out,global_claim=False)
print(json.dumps(receipt,indent=2))
Path('if90-separator/receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
