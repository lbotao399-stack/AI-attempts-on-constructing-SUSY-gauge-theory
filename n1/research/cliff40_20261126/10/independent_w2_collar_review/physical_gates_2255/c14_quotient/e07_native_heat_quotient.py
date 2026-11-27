from fractions import Fraction as Q
from math import factorial

def I(n,N=160):
 t=Q(4**n,factorial(n));s=t
 for j in range(1,N+1):t*=Q(16,j*(n+j));s+=t
 return s,s+t*Q(16,(N+1)*(N+n+1))/(1-Q(16,(N+2)*(N+n+2)))
rat=lambda x,y:(x[0]/y[1],x[1]/y[0])
u=rat(I(2),I(1))
for r in (4,8,16,20,24,32):
 k=(u[0]**r,u[1]**r)
 # Required eta mass on configurations with at most r fundamental edges and no higher labels, for B<=128.9.
 print('r',r,'Wilson min',float(k[0]),'eta required',float(1/(Q('128.9')*k[0])))
# Gauge-invariant Fock-vacuum plaquette subspace consists of vacuum and one fundamental loop.
# K^{1/2} on this compression = diag(1,u_1²), use a certified rational midpoint within actual Wilson interval.
a,b=u[0]**2,u[1]**2;q=(a+b)/2
assert a<=q<=b
Khalf=[[Q(1),Q(0)],[Q(0),q]]
V=[[Q(2),Q(1)],[Q(1),Q(3)]] # deliberately noncommuting algebra control, not measured native V.
def mat(a,b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)]for i in range(2)]
def tr(a):return sum(a[i][i] for i in range(2))
def norm2(a):return sum(v*v for row in a for v in row)
S=mat(mat(Khalf,V),Khalf); S2=mat(S,S); S3=mat(S2,S)
F=mat(mat(V,Khalf),S2)
assert mat(Khalf,F)==S3
num,den=norm2(F),norm2(S3)
p0=sum(x*x for x in F[0])/num
assert den/num==p0+(1-p0)*q*q
assert den==tr(mat(S3,S3))
easy=mat(Khalf,V); assert easy!=mat(V,Khalf)
assert norm2(mat(V,Khalf))!=norm2(mat(Khalf,V)) or easy!=mat(V,Khalf)
print('two-sector native-Wilson interval midpoint / non-native-V control B',float(num/den),'eta0',float(p0))
