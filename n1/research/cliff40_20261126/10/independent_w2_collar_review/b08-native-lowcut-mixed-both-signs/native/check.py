from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().with_name('native.py')
assert sha256(p.read_bytes()).hexdigest()=='909870296a42c43d6403f08433ac11a0526983018cf01621270661670688e49d'
G={'__file__':str(p)}
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'),G)
Y,plus,one,mul,inv=map(G.get,('Y','plus','ONE','qmul','qi'))
eta=Q(1,2**40); x=((1-eta**2)/(1+eta**2),2*eta/(1+eta**2));e=x[1]
pw=[one,x,mul(x,x),mul(mul(x,x),x)]
G['link']=lambda z,mu:pw[z[1]%4] if mu==2 else one
assert [G['clov3'](0,1,2,j) for j in range(4)]==[-2*e+4*e**3,2*e,2*e,-2*e+4*e**3]
for s in [-1,1]:
 G['link']=lambda z,mu:x if mu==1 and z[0]%36==1 else (inv(x) if s==1 else x) if mu==1 and z[0]%36==10 else one
 assert [G['clov3'](t,0,1) for t in (0,11,13)]==[e,s*e,0]
m=Q(1,2592);g=plus(1+m,0);k=plus(2+m,1)
L=Y(g,11);H=Y(g,13);B0=Y(k,11);B1=Y(k,13)
# Allow all smaller eta analytically in the native exact mode multipliers:
M0=(-Q(1,2**73),Q(0)); M2=(Q(4)-Q(1,2**72),Q(4))
assert e< Q(1,2**39)
u=[] 
for j in range(2):
 v=[2*(a*(H[j]-L[j])+b*(B1[j]-B0[j])) for a in M0 for b in M2]
 u.append((min(v),max(v)))
ev=Q(1,2**21); em=Q(1,2**19)
assert 4*216*Q(31,10)**2*(2+19*16)*Q(1,2**43)<ev
assert 18*(16*6*eta+4*Q(1,2**21))<Q(1,19)
assert 18*36**4*eta**2+8*36**3*eta**2+6*Q(1,2**43)<Q(1,2**14)
t=(2*L[1],-2*L[0])
interval=lambda h,e:(h[0]-e,h[1]+e)
prod=lambda a,b:[x*y for x in a for y in b]
upper=max(prod(interval(u[0],em),interval((t[0],t[0]),ev)))-min(prod(interval(u[1],em),interval((t[1],t[1]),ev)))
assert upper < -Q(1,60000)
print('full original low-cut magnetic/electric anchor mixed P/e^4 ~',float(4*(2*(B1[0]-B0[0])*t[0]-2*(B1[1]-B0[1])*t[1])))
print('directed every-hot-node upper/e^4 in negative chamber:',float(upper),'; positive lower exact opposite')
