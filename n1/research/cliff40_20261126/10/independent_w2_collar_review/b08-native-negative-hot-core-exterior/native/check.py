from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().with_name('anchor')/'native.py'
assert sha256(p.read_bytes()).hexdigest()=='909870296a42c43d6403f08433ac11a0526983018cf01621270661670688e49d'
G={'__file__':str(p)}
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'),G)
P,D,_,X=G['vals'](Q(1,2592),False)
c1,c2,d1,d2,tau1,tau2=X
s2,s1=d1-2*tau2,d2-2*tau1
assert P==s2*tau1-s1*tau2<Q(-3,1000)
eta=Q(1,2**13)
assert 12*1547934105600>2**44
assert Q(1,864)-4*Q(1,2**21)>Q(1,900)
assert 4*216*Q(11,5)**2*Q(31,10)**2*(2+900*16)*Q(1,2**43)<eta
mul=lambda a,b:max((a+i*eta)*(b+j*eta) for i in [-1,1] for j in [-1,1])
hi=mul(s2,tau1)+mul(-s1,tau2)
assert hi<Q(-28,10000)
for a,val in [('s2',s2),('s1',s1),('tau1',tau1),('tau2',tau2),('P',P),('hot-core node product upper',hi)]:
 print(a,float(val))
print("strict directed normalized upper < -0.0028 on every independent original node pair")
