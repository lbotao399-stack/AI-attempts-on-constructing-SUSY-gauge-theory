from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
root=Path('.')
from math import isqrt
cert=json.load(open('native48_ladder_720_cert.json'))
def sqrt_up(x):
 c=10**20
 return Q(isqrt((x*c*c).numerator//(x*c*c).denominator)+1,c) if x else Q()
rms={int(n):sqrt_up(Q(x)**2/Q(int(n)+1)) for n,x in cert['char_mu'].items() if int(n)!=0}
for n in (2,4,6,8,10,12,14,16,18):assert rms[n]==0
def A(j,x):
 a=Q(1,factorial(j));s=a
 for i in range(1,41):
  a*=x/Q(i*(j+i));s+=a
 return s+a*x/Q(41*(j+41))/(1-x/Q(42*(j+42)))
def complex_error(r,cap):
 assert cap+Q(3,2)*r<12 or r==0
 v=cap+Q(3,2)*r;g=(cap+r)**2/4
 F8=sum((cap*cap/4)**j/Q(factorial(j)*factorial(j+1)) for j in range(41))
 term=lambda n: Q(n+1)**2*(v/2)**n*A(n+1,g)/F8
 t=Q(43,41)**2*(v/2)**2/(42*43)
 return sum(term(n)*rms[n] for n in range(20,41,2))+term(40)*t/(1-t)
def constants(cap):
 cap=Q(cap)
 P=[complex_error(Q(),cap)]
 radii=[]
 for d in (1,2,3):
  e,r=min((complex_error(Q(j,20),cap)*Q(d*20,j)**d,Q(j,20)) for j in range(1,49))
  P.append(e);radii.append(r)
 C=[P[0]]
 for d in (1,2,3):
  from math import comb
  C.append(P[d]+sum(comb(d,i)*C[i] for i in range(d)))
 return (P,C,radii)
from collections import Counter
n=[list(map(int,l.split())) for l in open('native48_ladder_discrete_input.txt').read().splitlines()[1:]]
sites={15,0,1,2}; cap=Counter(); active=Counter()
for a,b,c,d,*col in n:
 if b not in sites or d not in sites:continue
 anchor=((a,b),(c,d))
 for q in set(anchor):cap[q]+=1
 for pos,sign,ang in zip(col[::3],col[1::3],col[2::3]):
  if pos<2 and ang:active[anchor[pos]]+=abs(ang)
for rail in (0,1):cap[rail,15]+=2 # boundary lambda0 has two auxiliary odd stars per rail
wires=sorted((v,active[q]) for q,v in cap.items())
assert wires==sorted([(8,1),(8,1),(6,1),(6,0)]+[(8,0)]*4)
cc={a:constants(a) for a in (6,8)}
assert cc[8][0][0]<Q('1.1e-7')
def m(A,B):
 return tuple(sum(A[i]*B[n-i] for i in range(6) if 0<=n-i<6 and i//3+(n-i)//3<2 and i%3+(n-i)%3<3) for n in range(6))
def do(H,direct,aux,tag):
 G=(Q(1),Q(),Q(),Q(),Q(),Q())
 gmin=Q(1)
 for cap,active in wires:
  hi=H if H<cap else cap
  C=cc[cap][1]
  gmin*=1-C[0]
  # jet order 1,s,s²,t,st,s²t; store divided by the 2! for second s.
  e0,e1,e2,e3=C
  w=(1+e0,active*e1,active*(e2+e1)/2,hi*e1,active*(e2*hi+e1*direct),
     active*(e3*hi+e2*hi+2*e2*direct+e1*direct)/2)
  G=m(G,w)
 A,B,CC,R,S,TT=G
 delta=G[0]-gmin
 rgB=2*aux
 X,Y,T=Q(6),Q(0),Q(48)
 Xk=Q(6)*direct+3*H
 Tk=78*direct+72*H
 gt=R+delta*rgB/4
 gss=2*CC+2*X*B+delta*T/4
 terms={
 'local_Gsst':2*TT,'Cov_Gss_B':CC*rgB,'local_Gst_X':2*S*X,'local_Gs_Xk':2*B*Xk,
 'Cov_GsX_B':B*X*rgB,'Cov_Gt_T':R*T/2,'Cov_G_Tk':delta*Tk/2,'third_cumulant':delta*T*rgB/4,
 }
 gsst=sum(terms.values())
 # Boundary comparison factor H=V0_product/lambda0_product, on each original full auxiliary law.
 eh=Q('1e-10');eth=Q('5e-9');glo=1-eh;dh=2*eh
 uh_t=eth+dh*rgB/4;uh_ss=dh*T/4
 uh_m=(eth*T/2+dh*(78*direct)/2+dh*T*rgB/4)/glo+uh_ss*uh_t/glo**2
 assert 2*uh_m<Q('.000004')
 eK=gt/gmin
 ess=gss/gmin
 eMix=gsst/gmin+gss*gt/gmin**2
 # small exact lambda0 -> N16 transfer pads applied to both laws
 errs=[eK+Q('.000004'),ess+Q('.000004'),eMix+Q('.000004')]
 if not Path(tag).is_file() or not Path(tag).stat().st_size:return dict(errors=list(map(float,errs)),no_run=True,unnormalized_mixed_transfer_components={k:float(v) for k,v in terms.items()})
 a=json.loads(open(tag).readline(),parse_float=Q)['jets']
 def pad(x):
  y=max(abs(t) for t in x)*Q('1e-16')
  return x[0]-y,x[1]+y
 A,_,B,K,_,D=map(pad,a)
 def mul(u,v):return min(x*y for x in u for y in v),max(x*y for x in u for y in v)
 def div(u,v):
  assert v[0]>0;return mul(u,(1/v[1],1/v[0]))
 k=div(K,A);ss=div(B,A);ssK=div(D,A);x=mul(ss,k)
 mx=(2*(ssK[0]-x[1]),2*(ssK[1]-x[0]))
 ss=tuple(2*t for t in ss)
 def box(v,e):
  b=10**8
  return [float(Q((v[0]-e)*b//1,b)),float(Q(-(-((v[1]+e)*b)//1),b))]
 return dict(atomic=list(map(lambda b:box(b,Q()),(k,ss,mx))),
     error_absolute=list(map(float,errs)),Haar=[box(b,e) for b,e in zip((k,ss,mx),errs)],
     delta_G_range=float(delta),min_G=float(gmin),unnormalized_mixed_transfer_components={k:float(v) for k,v in terms.items()})
print(json.dumps(dict(field_constants={cap:[list(map(float,P)),list(map(float,C)),list(map(str,r))] for cap,(P,C,r) in cc.items()},
 
 global_k=do(8,1,352,'native48_ladder_near_global720.jsonl'),
 endpoints_scalar_strictly_positive=True,degree19_positive_rule=True),indent=2))
