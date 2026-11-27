from fractions import Fraction as F
from itertools import product
rows=((F(1,3),F(1),F(1,4),F(3,4),F(1,4)),
      (F(2,3),F(3),F(1,7),F(4,7),F(1,9)))
atoms=[]
for mass,mark,r,rc,om in rows:
    mean=(r+om*rc)/(1+om)
    v=om*(r-rc)**2/(1+om)**2
    atoms.extend(((mass/(1+om),mark,r,mean,v),(mass*om/(1+om),mark,rc,mean,v)))
assert sum(a[0] for a in atoms)==1
ys=[];yh=[];dv=F(0)
for (p,a,r,h,v),(q,b,s,k,w) in product(atoms,repeat=2):
    ys.append((p*q,(a-b)*(r-s)/2)); yh.append((p*q,(a-b)*(h-k)/2))
    dv+=p*q*(a-b)**2*(v+w)/4
def avg(xs):return sum(p*y for p,y in xs)
def var(xs):return sum(p*y*y for p,y in xs)-avg(xs)**2
assert avg(ys)==avg(yh) and var(ys)-var(yh)==dv>0
print("paired covariance / exact variance decrease:",avg(ys),dv)
