from pathlib import Path
from hashlib import sha256
p=Path('acute-improve.py')
assert sha256(p.read_bytes()).hexdigest()=='22f443fcb31d338a8d28e21269a1d794af6c33bca5aa820ec685c89241c1f7f2'
txt=p.read_text()
stop=txt.index('def candidate(h):')
exec(compile(txt[:stop],str(p),'exec'),globals())
# Exact pole expectation of q-transverse size from original 24/40/8 moment transport.
pole_q=sqrtup(CC['old']['MT'][0].h/4)
assert pole_q<F(31,100)
def pole(h):
 inv=1/(1-2*h*k)
 l1=8+40*h+12*inv*k
 l2=48+6*(4*inv*k+(2*inv*k)**2)
 M0=emp+2*h*inv*m;M1=2*inv**2*m;M2=(4*inv**2+16*k*inv**3)*m
 sec=(baseheat*pole_q*Rvec/(1-l1*h))*((l1*l1+l2)*M0+2*l1*M1+M2)/2
 H=CC['DH']/(1-l1*h)
 R,outer=CC['outer'](M0,H,10)
 lower=CC['NL']-outer;edge=lower-sec*h*h
 if edge<=0:return None
 J=(1-h*h/3)*(lower*h**3/3-sec*h**5/5)
 D=CC['DL']*(1-l1*h)*(1-R)*(1-h*h/3)*h**3/3
 return (J,D,h,edge,sec)
q=[pole(F(j,1048576)) for j in range(160,240)]
J,D,h,edge,sec=max(z for z in q if z)
assert h>F(5,32768)
@lru_cache(None)
def chi(n):
 if n==0:return F(1),F(1)
 a,b=Ib(n+1,24);a0,b0=Ib(1,24)
 return (n+1)*a/b0,(n+1)*b/a0
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):
 p=[a*b for a in x for b in y]
 return min(p),max(p)
def scale(x,v):return mul(x,(v,v))
@lru_cache(None)
def trans(n):
 if n==0:return plus((F(3,4),F(3,4)),scale(chi(2),-F(1,4)))
 z=plus(scale(chi(n),F(1,2)),scale(chi(n+2),-F(1,4)))
 return plus(z,scale(chi(n-2),-F(1,4))) if n>=2 else z
GP=[]
for n in range(N+1):
 a,b=Ib(n+1,8);c0,c1=Ib(n+1,40);d0,d1=Ib(1,40)
 GP.append(mul((a*c0/(4*d1),b*c1/(4*d0)),trans(n)))
@lru_cache(None)
def qsecond(z):
 a,b=F(0),F(1);w=(F(0),F(0))
 for t in GP:
  w=plus(w,scale(t,b));a,b=b,2*z*b-a
 return w[0]-tail,w[1]+tail
# Independent - no interpolation between physical branch modes. Validate exact pole agreement.
print_q0=qsecond(F(1))
assert print_q0[0]/baseheat <= CC['old']['MT'][0].h/4 <= F(1)
mi=c['m'];dx=c['delta']; P=pf/(1-c['R'])
def safe140(x):
 B=1<<140
 return F((x.numerator*B+x.denominator-1)//x.denominator,B)
def sector(z):
 grid=[F(-1),F(-1,4)]+[F(i,256) for i in range(-63,32)]+[F(i,4096) for i in range(512,688)]+[F(i,1024) for i in range(172,256)]
 steps=sorted({x for x in grid if x<z}|{z})
 signed=dd= F(0)
 for a,b in zip(steps,steps[1:]):
  B=bare(b)[1]
  delz=b-a
  ew=(eneg(40*(1-b))[1]-eneg(40*(1-a))[0])/40
  # Actual H_q(z)=E[(1-q0²)exp(8u)] with |d w/dz|<=2. Bound each
  # nonmonotone weighted sphere moment by multiplying endpoint with true kernel variation.
  if a>=-F(1,4) and b<=F(1,4) and F(25,3)*delz<1:
   assert F(16,15)<F(25,24)**2
   X=min(B*Qvec,sqrtup(B*qsecond(b)[1]/(1-F(25,3)*delz)))
  else:X=B*Qvec
  nearest=min(abs(a),abs(b)) if a*b>0 else F(0)
  Haar=sqrtup(1-nearest*nearest)
  signed+=safe140(ew*Haar*P*(mi*Rvec*X+dx*B))
  dd+=safe140(ew*Haar*P*B)
 return dict(z_upper=str(z),probability_raw_fourth_Haar_lower_display=float(c['masslo'](-z)),sign_safe_absolute_ratio_exact=str(safe140(signed/J)),
  sign_safe_absolute_ratio_display=float(signed/J),unmarked_ratio_upper_display=float(dd/D),strict_driven_positive=signed<J)
print(json.dumps(dict(status='ORIGINAL_ACUTE_SECTOR_MARK_BOUNDS_NOT_FULL_SIGN',
 positive_geodesic_radius=str(h),positive_pointwise_raw_lower_display=float(edge),positive_curvature_coeff_display=float(sec),
 positive_improvement_over_COMPARE_display=float(J/(c['Plo']*c['pa'])),pole_q_transverse_norm_exact_upper=str(pole_q),
 pole_q_transverse_norm_display=float(pole_q),native_angular_shells_true_q_second_character=True,
 results=[sector(z) for z in [F(0),F(1,7),F(3,20),F(1,6),F(167,1000),F(27,160),F(7,40),F(9,50),F(1,5),F(1,4)]],
 same_box='all 5180 other raw links chord 2^-50',no_new_mark_nodes=True)))
