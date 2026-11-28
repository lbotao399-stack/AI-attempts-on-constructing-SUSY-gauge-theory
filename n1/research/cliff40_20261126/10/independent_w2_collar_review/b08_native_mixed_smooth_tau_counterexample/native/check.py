from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from json import dumps
p=Path('/tmp/ward-N36-interior-collar.c9f4r6/native.py')
assert sha256(p.read_bytes()).hexdigest()=='909870296a42c43d6403f08433ac11a0526983018cf01621270661670688e49d'
G={'__file__':str(p)}
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'),G)
qmul,qi,plus,Y=map(G.get,('qmul','qi','plus','Y'))
one=(F(1),F(0));N=36
def cay(x):return ((1-x*x)/(1+x*x),2*x/(1+x*x))
def links(eta):
    e=eta**4;q,r=cay(e),cay(eta)
    rs=[one,r,qmul(r,r),qmul(qmul(r,r),r)]
    def link(x,mu):
        if mu==1 and x[0]%N in (1,12,13):return q
        if mu==2:return rs[x[1]%4]
        return one
    def word(x,steps):
        y=list(x);p=one
        for a,s in steps:
            if s<0:y[a]-=1
            v=link(y,a);p=qmul(p,v if s>0 else qi(v))
            if s>0:y[a]+=1
        assert tuple(y)==x
        return p
    def clov(x,a,b):
        return sum(word(x,z)[1] for z in (
         ((a,1),(b,1),(a,-1),(b,-1)),
         ((b,1),(a,-1),(b,-1),(a,1)),
         ((a,-1),(b,-1),(a,1),(b,1)),
         ((b,-1),(a,1),(b,1),(a,-1))))/2
    E=[clov((t,0,0,0),0,1) for t in range(N)]
    B=[clov((0,x,0,0),1,2) for x in range(4)]
    r3=rs[3]
    assert B==[r[1]-r3[1],2*r[1],2*r[1],r[1]-r3[1]]
    assert sum(B)/4==2*r[1]**3 and sum((-1)**j*x for j,x in enumerate(B))==0
    C=[sum(E[j]*E[(t+j)%N] for j in range(N))/N for t in [11,12,13]]
    assert C==[q[1]**2/18,q[1]**2/18,-q[1]**2/36]
    M0=(sum(B)/4)**2;M2=sum(x*x for x in B)/4-M0
    assert M0>C[1] and M2>0
    for t in range(N):
     for x in range(4):
      for a,b in [(0,2),(0,3),(1,3),(2,3)]:
       assert clov((t,x,0,0),a,b)==0
    return C,M0,M2
out=[]
for eta in [F(1,2**24),F(1,2**25)]:
 assert 6*eta< F(1,311040)
 E,M0,M2=links(eta)
 for m in [F(-1,2592),F(1,2592)]:
  Q=plus(1+m,0);R=plus(2+m,1)
  x=[Y(Q,t) for t in [11,12,13]];y=Y(R,12)
  c2=4*((M0-E[1])*x[1][1]+M2*y[1])
  t1=2*(E[0]*x[0][1]-E[2]*x[2][1])
  t2=2*(E[2]*x[2][0]-E[0]*x[0][0])
  assert c2>0 and t1>0 and t2*m<0
  out.append(dict(eta=str(eta),m=str(m),c2=float(c2),tau1=float(t1),tau2=float(t2)))
print(dumps(dict(samples=out,scope='exact actual smooth mixed translation family; not ambient'),sort_keys=True))
