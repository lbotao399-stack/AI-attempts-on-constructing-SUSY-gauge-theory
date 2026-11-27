from cube import *
from itertools import combinations
C_E,C_F=Counter(),Counter()
for ax in range(3):
 j,k=(i for i in range(3) if i!=ax)
 for phase in range(2):
  squares=[x for x in product(range(N),repeat=3) if x[ax]==0 and (x[j]+x[k])%2==phase]
  assert len(squares)==N**2//2
  owns=Counter(q for a in squares for q in [(a,j),(shift(a,k),j),(a,k),(shift(a,j),k)])
  assert len(owns)==2*N*N and set(owns.values())=={1}
  ps=[tuple((x+z*(i==ax))%N for i,x in enumerate(a)) for a in squares for z in range(N)]
  E={q for a in ps for q in cube(a)}
  fs={(w if side==0 else shift(w,h),i,j) for w in ps for i,j in combinations(range(3),2) for h in range(3) if h not in (i,j) for side in (0,1)}
  assert len(E)==3*N**3 and len(fs)==5*N**3//2
  C_E.update(E);C_F.update(fs)
assert set(C_E.values())=={6} and set(C_F.values())=={5} and len(C_E)==len(C_F)==3*N**3
g=F(6,5); p0=F('4.76655131002')
def cert(s):
 z,r=series(s,g/2); zz,rr=series(s,g)
 c=raw(z,[1]); G=(raw(zz,[1])+rr)/(c-r)**2
 L=12
 hi=lambda x:F((10**24*x).__ceil__(),10**24)
 H=[]
 for l,q in enumerate(char(2*L+1)):
  a=raw(z,q); H.append(F(1) if not l else hi((abs(a)+r*(l+1))/((l+1)*(c-r))))
 T=[[hi(H[i]**2*H[j]**2*sum((u+1)*H[u] for u in range(abs(i-j),i+j+1,2))) for j in range(L+1)] for i in range(L+1)]
 mv=lambda v:[sum(x*w for x,w in zip(row,v)) for row in T]
 v=[F(1)]*(L+1)
 for _ in range(8):
  y=mv(v);v=[max(F(1,10**14),hi(x/y[0])) for x in y]
 rho=max(x/y for x,y in zip(mv(v),v))
 b=g*((s+4/s) if s>=1 else (8-3*s))
 weight=hi((sum(b**i/factorial(i) for i in range(100))+b**100/factorial(100)/(1-b/101))/(c-r))
 dt=G/(L+2)**2
 assert rho>weight*dt**2
 rho+=(weight*dt)**2/(rho-weight*dt**2)
 return (5*ln(c+r)[1]+((N-2)*ln(rho)[1]+5*ln(G)[1])/N)/6
vals=[]
for s in [F(3,4),F(7,8),F(15,16),F(1),F(17,16)]:
 p=cert(s); V=(p0-p)/s
 vals.append((V,p,s))
 print(str(s),float(p),float(V),flush=True)
x,p,s=max(vals); B=(12+F(3,1259712))*(3-x)/4
assert x>F('1.2')
print(json.dumps(dict(graph_cover='three axis × two checkerboard phase',native_link_multiplicity=6,native_face_multiplicity=5,tube_measure_gamma=str(g),tilt=str(s),aux_pressure_upper=float(p),chi2_lower=float(x),B_upper=float(B),residual=float(s*(F('1.3517')-x))),indent=2))
