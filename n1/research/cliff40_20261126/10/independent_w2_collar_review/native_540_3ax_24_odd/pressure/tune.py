import mpmath as m
from trial import *
m.mp.dps=18
Z=lambda k:2*m.besseli(1,k)/k
U=lambda k:2*m.besseli(2,k)/(k*k)
g=Z(29);h=m.besseli(2,29)/m.besseli(1,29)
D=29*h-m.log(g)
ps=Counter()
for x in product(range(N),repeat=3):
 for i,j in combinations(range(3),2):
  links=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
  terms=[A[q] for q in links if q in A]
  pair=[p for a,p in terms if a==1 and (2,p) in terms]
  c=Counter(a for a,p in terms if p not in pair)
  ps[c[0],c[1]+c[2],len(pair)]+=1
for k in (20,21,22,23,24,25,26,27,28,29):
 l=8
 H=lambda x:m.sqrt(k*k+l*l+2*k*l*x)
 rho=lambda x:2/m.pi*m.sqrt(1-x*x)*m.exp(k*x)
 z=m.quad(lambda x:rho(x)*Z(H(x)),[-1,1]);a=m.quad(lambda x:rho(x)*x*Z(H(x)),[-1,1])/z
 p=m.quad(lambda x:rho(x)*(l+k*x)*U(H(x)),[-1,1])/z
 dv=2*k*a+l*p-m.log(z)
 ell=(8*sum(c*h**i*a**j*p**q for (i,j,q),c in ps.items())-(647*D+5509*dv))/(3*N**3)
 print(k,float(ell),float(a),float(p))
