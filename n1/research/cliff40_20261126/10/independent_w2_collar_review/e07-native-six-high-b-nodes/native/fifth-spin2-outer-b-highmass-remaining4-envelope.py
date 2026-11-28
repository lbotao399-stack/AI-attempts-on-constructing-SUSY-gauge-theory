"""Safe optional stopping via analytic interpolation; never treats unknown native rows as marks."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import json,sys
def read(p,h=None):
 p=Path(p);r=p.read_bytes()
 assert h is None or sha256(r).hexdigest()==h
 return json.loads(r)
ev=Path('fifth-spin2-outer-b-highmass-even.py');src=ev.read_text();sc={}
exec(compile(src[:src.index('budget=')],str(ev),'exec'),sc)
iv.dps=65;f=sc['Fiv'];pair=sc['pair'];L=sc['L'];den=sc['den'];Z=sc['Z'];contour=sc['contour_s']
def ivr(a):
 x,y=map(F,a);return f(x)+iv.mpf([0,1])*f(y-x)
def enc(v):
 z=pair(v);return {'exact':list(map(str,z)),'display':list(map(float,z))}
def ab(v):return max(map(abs,pair(v)))
book=read('fifth-spin2-outer-b-highmass-envelope-nodes.json')
main=read('fifth-spin2-outer-b-highmass-deck.json','03cb01c40748980c43f8e72d0d3ce793883756f6b3e62d3d810dabe401e2dc08')
arr=book['outer_nodes'];assert all(all(z[k]==v for k,v in m.items())for z,m in zip(arr,main['outer_nodes']))
X=[ivr(z['x_exact'])for z in arr]
ww=[f(L**3/2)*ivr(z['base_jacobi_weight_exact'])for z in arr]
sel=[2,3,4,5,6,7];others=[i for i in range(10)if i not in sel]
u=f(F(4,25));theta=2*iv.atan2(u,f(1));anchor=(theta/f(L))**2
u2=f(F(4,25)-F(1,2**21));theta2=2*iv.atan2(u2,f(1));anchor2=(theta2/f(L))**2
qs=[X[i]for i in sel]+[anchor,anchor2]
curves=[]
for k in range(9,65):
 r=F(k,4);a=(r+1/r)/4;dist=a-F(1,2);M=pair(contour(r))[1]
 curves.append((a,dist,M))
def pe(x,S):
 z=F(1)
 for y in S:z*=ab(x-y)
 return min(M*a*z/(d**(len(S)+1))for a,d,M in curves)
pure=f(F(117,1000))*2/iv.pi*Z(f(64))/den*sc['A']/15*iv.exp(sc['B']+2*sc['A']/14)
cap=pair(pure)[1]
def as_uc(x):return f(-x)+iv.mpf([0,1])*f(2*x)
def poly(z):
 p=[f(1)]
 for x in z:
  p=[a+b for a,b in zip([f(0)]+p,[-x*a for a in p]+[f(0)])]
 return p
def integ(p):return f(L**3/2)*sum(z*f(F(2,2*i+3))for i,z in enumerate(p))
null=poly(qs+qs)
amp=min([cap/8]+[M/(8*(a+F(1,2))**(len(null)-1))for a,d,M in curves])
assert all(amp*(a+F(1,2))**len(null[:-1]) < M/4 for a,d,M in curves)
null_added=integ(null)*f(amp)
assert null_added.a>0
out=dict(status='SAFE_OUTER_OMITTED_NODE_ENVELOPE_NOT_A_NATIVE_FILL',
 measured_candidate_i=sel,optional_extra_actual_anchors=2,proof_degree=len(qs)-1,
 theoretical_cauchy_remainder_displays={str(k):float(pe(X[k],qs))for k in others},
 native_real_F_cap_display=float(cap),normalized_amplitude_analytic_null_effect=enc(null_added),
 analytic_null_degree=2*len(qs),null_scale=str(amp),no_whole_sign_inferred=True)
if '--actual' in sys.argv:
 Y=[];seen={}
 for i in sel:
  g=read(f'fifth-spin2-highmass-gj{i}-verified.json')
  assert g['i']==i and g['native_b']==arr[i]['b_native']
  seen[i]=ivr(g['true_at_exact_gauss_node_weighted_term']['exact']);Y.append(seen[i]/ww[i])
 a=read('fifth-spin2-outer-q28-complete.json','4586b2716b5c7e2ff89da7cf4b950127960c0d8a92d1f3406ec6d184d5c28f92')
 b=f(F(a['b0']))
 ref=2/iv.pi*(iv.sin(theta)/theta)**2*Z(iv.sqrt(2176+1920*b))/den
 Y.append(ivr(a['full_fixed_b_actual_true_kernel']['exact'])*ref)
 a2=read('fifth-spin2-secantB-short-endpoint.json');b2=f(F(a2['b'][0]));Y.append(ivr(a2['full_fixed_b_actual_true_kernel']['exact'])*(2/iv.pi*(iv.sin(theta2)/theta2)**2*Z(iv.sqrt(2176+1920*b2))/den))
 def interp(S,T,x):
  g=f(0)
  for i in range(len(S)):
   y=T[i]
   for j in range(len(S)):
    if i!=j:y*=(x-S[j])/(S[i]-S[j])
   g+=y
  return g
 omitted={}
 for i in others:
  bound=[-cap,cap]
  for S,T in ((qs,Y),(qs[:-1],Y[:-1]),(qs[:-2],Y[:-2])):
   lo,hi=pair(interp(S,T,X[i])+as_uc(pe(X[i],S)))
   bound=[max(lo,bound[0]),min(hi,bound[1])]
  assert bound[0]<=bound[1]
  omitted[i]=ww[i]*ivr(bound)
 Y=[f(sum(pair(yi))/2)for yi in Y]
 # Compare coarse certificate to an explicit even analytic null preserving every complete sample.
 base=[f(0)]*len(qs)
 for i,yy in enumerate(Y):
  rest=[q for j,q in enumerate(qs)if i!=j]
  tmp=yy
  for r in rest:tmp/=qs[i]-r
  for j,z in enumerate(poly(rest)):base[j]+=tmp*z
 baseint=integ(base)
 def dist(v):
  a,b=pair(v)
  return min(abs(a),abs(b))if a*b>0 else F(0)
 def deno(i):
  from functools import reduce
  return reduce(lambda a,b:a*b,(dist(qs[i]-q)for k,q in enumerate(qs)if k!=i),F(1))
 assert all(a>0 for a in [deno(i)for i in range(len(qs))])
 assert all(sum(ab(z)*(a+F(1,2))**i for i,z in enumerate(base)) <M/4 for a,d,M in curves)
 assert sum(ab(z)for z in base)<cap/4
 E=F(read('fifth-spin2-outer-b-highmass-even.json')['pure_outer_analytic_abs_error_exact'])
 I=sum(seen.values())+sum(omitted.values())+as_uc(E)
 out.update(actual_unmeasured_bounds={str(k):enc(v)for k,v in omitted.items()},
    actual_measured_true_weighted_sum=enc(sum(seen.values())),broad_safe_full_integral_interval=enc(I),
    both_signs_in_analytic_contour_envelope=(baseint+null_added).a>0 and (baseint-null_added).b<0,
    null_countermodel_base_integral=enc(baseint),can_sign_without_remaining=I.b<0 or I.a>0)
print(json.dumps(out))
