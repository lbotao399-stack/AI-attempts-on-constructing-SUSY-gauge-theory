from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
p=Path(__file__).resolve().with_name('anchor')/'native.py'
assert sha256(p.read_bytes()).hexdigest()=='909870296a42c43d6403f08433ac11a0526983018cf01621270661670688e49d'
G={'__file__':str(p)}
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'),G)
q,qi,one,old=map(G.get,('q','qi','ONE','link'))
def new(x,mu):
 if mu==1 and x[0]%36 in (12,13):return qi(q)
 return old(x,mu)
G['link']=new
leaf=G['clov3']
assert [leaf(t,0,1) for t in (0,11,13)]==[Q(4,5),Q(-4,5),Q(4,5)]
for t in range(36):
 assert [leaf(t,1,2,x) for x in range(4)]==[Q(2),Q(8,5),Q(6,5),Q(8,5)]
 for x in range(4):
  assert all(leaf(t,a,b,x)==0 for a,b in ((0,2),(0,3),(1,3),(2,3)))
# Explicit true six staple condition: temporal unit links and identical spatial slices t5 and t6.
for mu in (1,2,3):
 for x in range(4):assert new((5,x,0,0),mu)==new((6,x,0,0),mu)
m=Q(1,2592)
P,D,_,X=G['vals'](m,False)
c1,c2,d1,d2,tau1,tau2=X
s2,s1=d1-2*tau2,d2-2*tau1
Y,plus=G['Y'],G['plus']
g=plus(1+m,0)
y0L,y1L=Y(g,11); y0H,y1H=Y(g,13)
E11=leaf(0,0,1)*leaf(11,0,1); E13=leaf(0,0,1)*leaf(13,0,1)
new1=2*(E11*y1L-E13*y1H); new2=2*(E13*y0H-E11*y0L)
assert (new1,new2)==(-tau1,-tau2)
assert s2*new1-s1*new2==-P>Q(3,1000)
err=Q(1,2**13)
def prodlo(a,b):return min((a+i*err)*(b+j*err) for i in [-1,1] for j in [-1,1])
positive_lo=prodlo(s2,new1)+prodlo(-s1,new2)
assert positive_lo>Q(7,2500)
assert Q(7,2500)/4>Q(1,2**11) and 900<2**10
print('Negative anchor K without Pf factors',float(P))
print('Positive anchor K without Pf factors',float(-P))
print('Each positive node pair normalized lower',float(positive_lo))
print('Actual core integral in flat Pf^2 units > 2^-'+str(150*36**4+11))
