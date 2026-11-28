from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().with_name('anchor')/'native.py'
assert sha256(p.read_bytes()).hexdigest()=='909870296a42c43d6403f08433ac11a0526983018cf01621270661670688e49d'
G={'__file__':str(p)}
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'),G)
q,qi,one,old,mul=map(G.get,('q','qi','ONE','link','qmul'))
def new(x,mu):
 if mu==1 and x[0]%36 in (12,13):return qi(q)
 return old(x,mu)
def action(link):
 # uniform over x2,x3; times and x1 mod4 give exact measure.
 G['link']=link
 return sum((1-G['leaves'](t,a,b,x)[0][0] for t in range(36) for x in range(4)
   for a in range(4) for b in range(a+1,4)),Q(0))*36**3/4
assert action(old)==action(new)==36**4+Q(8,5)*36**3
assert mul(q,q)[0]==Q(-7,25) and mul(q,qi(q))[0]==1
only=lambda x,mu:q if mu==1 and x[0]%36 in (11,12) else one
flipped=lambda x,mu:qi(q) if mu==1 and x[0]%36==12 else only(x,mu)
assert action(flipped)-action(only)==Q(32,25)*36**3
eta=Q(1,2**40)
q=((1-eta**2)/(1+eta**2),2*eta/(1+eta**2)); e=q[1]
U=lambda x,mu:q if mu==1 and x[0]%36 in (1,12,13) else one
getV=lambda s:lambda x,mu:q if mu==1 and x[0]%36==1 else (q if s==1 else qi(q)) if mu==1 and x[0]%36==10 else one
for link,row in [(U,(1,1,-1)),(getV(1),(1,-1,0)),(getV(-1),(1,1,0))]:
 assert action(link)==4*36**3*(1-q[0])
 assert tuple(G['clov3'](t,0,1)/e for t in (0,11,13))==row
Y,plus=G['Y'],G['plus']
g=plus(1+Q(1,2592),0)
a,b=Y(g,11);c,d=Y(g,13)
t=lambda l,r:(2*(l*b-r*d),2*(r*c-l*a))
u,v=t(1,-1)
w,z=t(-1,0)
P=-v*w+u*z
err=Q(1,65536)
assert 4*216*Q(31,10)**2*(2+900*16)*Q(1,2**43)<err
prodlo=lambda a,b:min((a+i*err)*(b+j*err) for i in (-1,1) for j in (-1,1))
lo=prodlo(-v,w)+prodlo(u,z)
assert lo>Q(7,10000)
assert 12*36**4*288*eta<Q(1,64)
assert Q(24*76,2**21)<Q(1,64)
assert 2**45*16*36**3*eta**2<Q(1,128)
print(f'old action {36**4+Q(8,5)*36**3}, difference 0; native Haar inversion generic delta {Q(32,25)*36**3}')
print(f'actual plus P/e^4={float(P):.16g}, per-node rigorous lower/e^4={float(lo):.16g}')
print('same exactly matched low Wilson level in both exterior signs, beta A <1/128')
