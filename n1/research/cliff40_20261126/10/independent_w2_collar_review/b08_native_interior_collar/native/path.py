from pathlib import Path
p=Path(__file__).with_name('native.py')
# exec original exact native geometry plus exact thermal-block functions; skip limit-specific outputs.
exec(compile(p.read_text().split('out={}',1)[0],str(p),'exec'))
cL,cR=F(59,100),F(61,100)
uL,uR=(1+cL)**2,(1+cR)**2
vL,vR=(1-cR)**2/2,(1-cL)**2/2
e11,e12,e13=(EE(k,True) for k in (11,12,13))
reserve=F(15,10**8)
for m in (F(-1,1000000),F(0)):
 gz=plus(1+m,0);gh=plus(2+m,1)
 p=[];mag=[]
 aa,ab=Y(gz,11),Y(gz,13);ba,bb=Y(gh,11),Y(gh,13)
 t1=-2*(e13*ab[1]-e11*aa[1]);t2=2*(e13*ab[0]-e11*aa[0])
 for u,v in product((uL,uR),(vL,vR)):
  x=2*(u*(ab[0]-aa[0])+v*(bb[0]-ba[0]))
  y=2*(u*(ab[1]-aa[1])+v*(bb[1]-ba[1]))
  p.append(x*t1-y*t2)
  mag.append(abs(t1)+abs(t2)+abs(x)+abs(t2)+abs(e13*ab[1]*2-e11*aa[1]*2+y+2*t1))
 E=reserve*max(mag)+2*reserve**2
 if m<0: assert min(p)-E>0
 else: assert max(p)+E<0
 print(m,float(min(p)-E),float(max(p)+E))
c1=4*((uR+abs(e12))*F(1,100)+vR*F(1,500))
c2=4*((uL-e12)*F(12,25)-vR*F(1,500))
p1=2*(e11-e13)*F(12,25);p2=2*(e11-e13)*F(1,100)
D=c1*p2-c2*p1+40*reserve+2*reserve**2
assert D<F(-24,100)
print('D upper along entire deformation and entire cap',float(D))
