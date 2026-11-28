from fractions import Fraction as Q
from pathlib import Path
from math import prod
from hashlib import sha256
import json
root=Path('ifleft74-tilt')
g=Path('ifleft74-loop/geometry.json');j=Path('ifleft74-nonaxial/verified.json')
J=json.loads(j.read_text());G=json.loads(g.read_text())
assert sha256(j.read_bytes()).hexdigest()=='18a3a674662572d85247ea4d93a1f48dc88ed39bcaaff0dc2830ea8c039398d1'
assert G['thermal_uniform_raw_bound']==397 and len(G['retained_left_marks'])==5
p2=(5,3,8,3); w=(5,2,7,3); x=(5,3,6,3);z=(5,2,5,3)
N=G['all_native_nonunaries']
assert [f for f,s in N if list(p2) in s]==[[5,2,8,3]]
assert ([5,2,8,3],[list(w),list(p2)])==tuple((f,s) for f,s in N if f==[5,2,8,3])[0]
assert any(f==[5,2,6,3] and {tuple(q) for q in s}=={w,x,z} for f,s in N)
# Complete all-even integration; center each effective even fixed score by 4.
# Proof pins expanded count: 45 true even C1 and 37 ordinary primitive.
assert (397-37)//8==45
E=Q(4*45+37);assert E==217
# Baseline q2 arm B0: expose original midpoint e, absorb outside h6 and all
# 4 w unary even fields (one h3 with norm <=4, 3 h7 with norm <=8).
# Remove its two direct and one e primitive edges. Score of B0 [-3,39].
E0=Q(4*(45-1-5)+(37+8-3)+21);assert E0==219 and E0<=230
# Native source log derivatives after removing the p1 marked scalar:
# A per mark R|g_s| <= (1/8)*4; Ak per mark <= (1+1/4)/2*4.
A,Ak=Q(1),Q(5)
D=Q(1,2); Dk=Q(32,4)*(Q(2,4)+Q(1,16)+Q(1,64))
assert Dk==Q(37,8)
M=Dk+D*E+2*A*Ak+2*E*A*A
unary=Q(576,25)*(Q(2,3)+Q(1,9)+Q(1,27))/4
Voff=Q(3,4); Vkoff=Dk/2+A*Ak
X=Q(230)
def p(l):return Q(1,prod(range(1,2*l+2,2)))
def b(l,sharp):
 h=(Q('.043356') if l==1 else Q('.0009452') if l==2 else p(l)**2) if sharp else p(l)**2
 return (2*l+1)*h*p(l)
def uv(sharp):
 # ratio tails <=1/2 beyond first omitted l, also score weighted.
 a=sum(b(l,sharp) for l in range(1,7))+2*b(7,sharp)
 ak=sum((84+3*l)*b(l,sharp) for l in range(1,7))+2*(84+21)*b(7,sharp)
 return a,ak
anch=Q(J['physical_generic_continuum_interval'][1]);assert anch<Q('-2.2737')
def up(x,D=10**12):
 a=-((-x.numerator*D)//x.denominator);s='-' if a<0 else '';u,v=divmod(abs(a),D)
 return f'{s}{u}.{v:012}'
def cert(d,sharp):
 a,k=uv(sharp);eps=a/(1-a);C=k/(1-a)
 off=Vkoff*eps+Voff*X*eps*(1+eps)+Voff*C + A*(Ak*eps+A*X*eps*(1+eps)+A*C)+ A*eps*(Ak+E*A)
 leak=2*off*d+(2*M+unary)*d*d
 return dict(eps=float(eps),thermal_tilt_score=float(C),offdiag_cap=float(off),tensor_norm=float(M),unary_axial_tensor_cap=float(unary),sin_radius=str(d),response_upper=float(anch+leak),response_upper_outward=up(anch+leak),strict=anch+leak<0)
results={}
for label,sharp in [('generic',False),('validated_h6',True)]:
 for n in (43,44,45,46,48,52,95,98,100,105,110,115):
  results[f'{label}_{n}']=cert(Q(1,n),sharp)
assert results['generic_100']['strict'] and results['validated_h6_44']['strict']
assert not results['generic_98']['strict'] and not results['validated_h6_43']['strict']
out=dict(scope='actual restricted eight-odd left closed loop; 66 left odds and outside pinned; previous quartet radials; p2 polar and azimuth both arbitrary; n in cap around p1 (sin theta radius, theta<=pi/2)',angular_source_m=[-2,-1,0,1,2],theta_is_directed_source_axis=True,case=results,sha={str(p):sha256(p.read_bytes()).hexdigest() for p in [g,j]})
(root/'verified.json').write_text(json.dumps(out,indent=2)+'\n')
for k in ['generic_100','generic_105','generic_110','validated_h6_46','validated_h6_48']:
 print(k,results[k])
