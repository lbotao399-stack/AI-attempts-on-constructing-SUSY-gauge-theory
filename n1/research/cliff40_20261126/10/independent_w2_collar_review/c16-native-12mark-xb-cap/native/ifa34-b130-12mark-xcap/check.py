import sys;sys.set_int_max_str_digits(100000)
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import contextlib,io,json
src=Path('ifa34-b130-harmonic/merge.py'); P={'__file__':str(src)}
with contextlib.redirect_stdout(io.StringIO()):exec(src.read_text(),P)
g=P['g']; x=P['P']['x']; j=P['j']; allprim=P['allprim']; co=g['co']
owners=P['previous']; roster={f for f,V,m in g['groups']['B'] if x in V}
assert roster==set(owners) and len(roster)==8 and x!=j and x not in P['prevfree']
near={t for t in allprim if x in t}; marked={t for t in near if co(*t)[1]}
assert len(near)==8 and len(marked)==2 and all(abs(co(*t)[1])==1 for t in marked)
assert all(('bond',t) in owners for t in marked)
N=len(allprim);M=sum(bool(co(*t)[1])for t in allprim)
assert N==874 and M==12 and all(abs(co(*t)[1])<=1 for t in allprim)
add=g['a'];sub=g['sub'];mul=g['m'];scale=g['scalar'];div=g['d']
def enclosure(r):
 H=(8,2,2) # heat exponent, source gradient, source curvature
 inv=1/(1-H[0]*r)
 e=4*r*r+(Q(64,3)*r*r+16*r**4)*inv/2
 first=[h*r*r*(Q(1,2)+Q(8,3)*inv) for h in H]
 def second(i,j):return H[i]*H[j]*r*r*inv/3
 db,da,dl=first
 ab=second(0,1);bl=second(0,2);aa=second(1,1)
 dbl=N+1
 # Source-score factors under original unnormalized primitives:
 # Z,K,S,M,U,T = 1,B,A,(B+1)A,L+A^2,(B+1)L+(B+2)A^2.
 U=M+M*M; T=(N+1)*M+(N+2)*M*M
 return [e,
         N*e+db,
         M*e+da,
         dbl*M*e+dbl*da+M*db+ab,
         U*e+dl+2*M*da+aa,
         T*e+dbl*dl+(M+M*M)*db+bl+(N+2)*(2*M*da+aa)+2*M*ab+H[0]*r*aa]
def err(t,raw):
 dr=[div(z,raw[0]) for z in raw]
 _,b,a,m,u,v=dr
 # Independent centered perturbation bounds, with exact normalization by E exp(D).
 db,da,dm,du,dv=[(-h,h)for h in t]
 # T - B U - 2 A M + 2 A² B, expand all differences before interval arithmetic.
 p1=sub(dv,add(add(mul(b,du),mul(u,db)),mul(db,du)))
 p2=scale(add(add(mul(a,dm),mul(m,da)),mul(da,dm)),-2)
 deltaa2=add(scale(mul(a,da),2),mul(da,da))
 p3=scale(add(add(mul(mul(a,a),db),mul(deltaa2,b)),mul(deltaa2,db)),2)
 return add(add(p1,p2),p3)
out=[]
for i in [5,9,10,11,14]:
 it=P['out'][i]
 if not it['passes']:continue
 raw=[tuple(map(Q,x))for x in it['all_six_raw']]
 for t in [450,600,800,1100,1600]:
  r=Q(1,t); E=enclosure(r); e=E[0]
  slots=[(z[0]-w*raw[0][1],z[1]+w*raw[0][1])for z,w in zip(raw,E)]
  assert slots[0][0]>0
  # Each exact base normalized slot is within this old raw enclosure.
  # New-normalized change=(Δraw-old_norm ΔZ)/(old_Z+ΔZ).
  mx=[max(map(abs,div(z,raw[0]))) for z in raw]
  dlt=[(w+e*s)/(1-e)for w,s in zip(E,mx)][1:]
  c=err(dlt,raw)
  upper=Q(it['J_upper_exact'])+c[1]
  out.append(dict(prior_case=i,previous_radii=it['prior_radii']+[it['j_radius']],xB_radius=str(r),bound_exact=str(upper),new_J_upper=float(upper),passes=upper<0,mixed_transport=float(c[1]),raw_exact=[list(map(str,z))for z in slots]))
assert any(z['passes']for z in out) and any(not z['passes']for z in out)
print(json.dumps(dict(released_xB=x,j=j,center=[1,0,0,0],xB_native_factors=sorted(roster),xB_true_marked=sorted(marked),marks=M,primitive_count=N,reduced_factors=181,scaling='common native raw / product of eleven Haar cap masses',source_sha=sha256(src.read_bytes()).hexdigest(),results=out),indent=2))
