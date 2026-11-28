from fractions import Fraction as F
from itertools import product
import json
# Signed cofactor and action control only: not a physical field sample.
def E(values,weights):
 return sum((x*w for x,w in zip(values,weights)), F(0))
def norm(weights):
 z=sum(weights,F(0));assert z>0
 return [x/z for x in weights]
def main(flip=1):
 p=norm(list(map(F,[1,2,1])))
 S=list(map(F,[0,1,3]))
 x=[(F(2)*flip,F(-1)*flip),(F(2)*flip,F(0)),(F(3)*flip,F(2)*flip)]
 y=[(F(3),F(0)),(F(2),F(1)),(F(1),F(1))]
 e=(1,-1)
 ixs=list(product(range(3),repeat=2))
 pp=[p[i]*p[j] for i,j in ixs]
 B=[S[i]+S[j] for i,j in ixs]
 psi=[sum((F(e[k],2)*(x[i][k]*y[j][k]+x[j][k]*y[i][k]) for k in range(2)),F(0)) for i,j in ixs]
 t=[F(9,10)**int(b) for b in B]; R=[r/E(t,pp) for r in t]
 ex=[E([r[k] for r in x],p) for k in (0,1)]; ey=[E([r[k] for r in y],p) for k in (0,1)]
 C=lambda a,b:E([u*v for u,v in zip(a,b)],p)
 Gx=[[C([r[i] for r in x],[r[j] for r in x]) for j in (0,1)]for i in (0,1)]
 Gy=[[C([r[i] for r in y],[r[j] for r in y]) for j in (0,1)]for i in (0,1)]
 Gxy=[[C([r[i] for r in x],[r[j] for r in y]) for j in (0,1)]for i in (0,1)]
 A=sum(e[i]*ex[i]*ey[i] for i in (0,1))
 raw2=sum(F(e[i]*e[j],2)*(Gx[i][j]*Gy[i][j]+Gxy[i][j]*Gxy[j][i])for i,j in product(range(2),repeat=2))
 c=sum(e[i]*((C([r[i] for r in x],S)-ex[i]*E(S,p))*ey[i]+ex[i]*(C([r[i] for r in y],S)-ey[i]*E(S,p)))for i in (0,1))
 var=E([b*b for b in B],pp)-E(B,pp)**2
 assert A==E(psi,pp) and raw2==E([z*z for z in psi],pp)
 assert c==E([z*b for z,b in zip(psi,B)],pp)-A*E(B,pp)
 vv=raw2-A*A-c*c/var
 a=E([r*b for r,b in zip(R,B)],pp)-E(B,pp)
 rr=E([r*r for r in R],pp)-1-a*a/var
 assert vv>=0 and rr>=0
 cent=A+c*a/var; rad2=vv*rr
 actual=E([r*z for r,z in zip(R,psi)],pp)
 assert (actual-cent)**2<=rad2
 assert cent*flip>0 and cent*cent>rad2 and actual*flip>0
 return dict(sign=flip,exact_margin_squared=str(cent*cent-rad2),source_means_and_gram_valid=True)
print(json.dumps(dict(positive=main(1),negative=main(-1),scope='rational receiver self-test; no physical gauge inputs')))
