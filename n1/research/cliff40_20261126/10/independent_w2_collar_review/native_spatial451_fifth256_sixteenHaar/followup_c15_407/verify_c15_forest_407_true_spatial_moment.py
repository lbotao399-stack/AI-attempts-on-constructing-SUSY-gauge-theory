from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F

p=Path(__file__).resolve().parent/'verify_c15_forest_407_spatial.py'
src=p.read_bytes()
assert sha256(src).hexdigest()=='6e700ad2b0e40621e740cf0d5f6d28c30215967da393c3832443ffa2ea7a1bb0'
src=src.decode()
key='combined=[F(0)]*(7+n)'
assert src.count(key)==1
src=src.replace(key,key+'\nnewTS=F(0); oldTS=F(0)\nmaxTSlocal=[F(0)]*n\nrowSpatial=[F(0)]*n')
key=' dg=Gq.diagonal()'
assert src.count(key)==1
src=src.replace(key,''' # Certificates for the actual spatial coupling in the mixed Schur factor.
 rr=mm(U,U.T).diagonal()+mm(V,V.T).diagonal()
 color=(2 if charge==1 else 1)
 oldcols=[]; newcols=[]
 def subF(A,B):
  v=F(sum(int(x)**2 for x in A.ravel())+sum(int(x)**2 for x in B.ravel()),S*S)
  return v
 for i,(x,e) in enumerate(extra):
  j=14+i; ell=j+n
  sl=list(range(4*j,4*j+4))+list(range(4*ell,4*ell+4))
  if (x,e) in new: newcols+=sl
  else: oldcols+=sl
  b=subF(U[:56,sl],V[:56,sl])
  assert b<F(7,1000)
  ee=F(15,S)+3*err
  maxTSlocal[i]+=color*(b+(F(17,100)+ee)*ee)
  r=F(sum(int(rr[j]) for j in sl),S*S)
  assert r<F(12,100)
  ee=F(116,S)+3*err
  rowSpatial[i]+=color*(r+(F(7,10)+ee)*ee)
 b=subF(U[:56,newcols],V[:56,newcols])
 assert b<F(54,1000)
 ee=F(110,S)+8*err
 newTS+=color*(b+(F(47,100)+ee)*ee)
 b=subF(U[:56,oldcols],V[:56,oldcols])
 assert b<F(145,1000)
 ee=F(282,S)+8*err
 oldTS+=color*(b+(F(77,100)+ee)*ee)
 dg=Gq.diagonal()''')
en={'__file__':str(p)}
exec(compile(src,str(p),'exec'),en)
newTS,oldTS=en['newTS'],en['oldTS']
maxTSlocal,rowSpatial=en['maxTSlocal'],en['rowSpatial']
assert newTS<F(160,1000) and oldTS<F(430,1000)
assert max(maxTSlocal)<F(20,1000) and max(rowSpatial)<F(155,1000)
print('actual TS added/base Frobenius, max per site, max row energy',float(newTS),float(oldTS),float(max(maxTSlocal)),float(max(rowSpatial)))
es=en['es']
a=F(118,100)
ds,dt=F(288,1000),F(776,1000)
assert F(1,10)+2*F(155,1000)/ds<a
u=F(4); s=F(40)-2*u*F(20,1000)
assert s==F(3984,100)
s0=s-8
q=F(328,1000)
assert (s0-a*a/4)*q*q-a*q-3>0
b,c=F(201,1000),F(9796,10000)
assert b>8/s and c*c<1-(8/s)**2
assert 2*(1-c)+(1+a*b)*q*q<F(174,1000)
M=F(235,1000)
assert F(160,1000)+F(430,1000)*F(174,1000)<M
rho=F(2,5)
pwr=sum(rho**j/(j+1) for j in range(24))+rho**24/(25*(1-rho))
k=F(1145,100)
assert 2*pwr/(dt*ds)<k
v=k*k/(4*u)
co=F(358,10)
a0,a1,aS=F(34,1000),F(126,1000),F(557,1000)
assert 40-2*a1*(2*v)>co
ey0,ey1=F(84,1000),F(123,1000)
assert F(3)/(6*8*co/(co+8)*(1-F(3)/(2*(co-8)))-2*a0*(2*v))<ey0
assert F(3)/(co-8)+F(128)/(co-8)**2*ey0<ey1
Y=a0*ey0+aS*ey1
h0,h1=F(102,1000)/dt,F(285,10000)/dt
pref=es(u*M+v*Y+h0+6*h1)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
lo=[]
for r,l,b,p in ((F(140,1000),F(187,1000),F(1614,10**4),F(345,1000)),(F(124,1000),F(151,1000),F(1454,10**4),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 assert F(1005,1000)*M*(a0*r+aS*l)<b*b
 lo.append(p/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+k*b)[1]*F(1265,1000)/F(1001,1000))
assert lo[0]/(lo[0]+F(810,1000)*pref)>F(62,10**4)
assert F(757,1000)*pref/(F(757,1000)*pref+lo[1])<F(9898,10**4)
print('PASS true coupled 407 exact same-law spatial moment: .0062<p<.9898')
