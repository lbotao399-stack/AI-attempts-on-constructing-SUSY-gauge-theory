from itertools import combinations, product
from fractions import Fraction as F

def mult(a,b):
    return (-1)**sum((b & ((1<<j)-1)).bit_count() for j in range(4) if a>>j&1), a^b
def source(f, c, g=0):
    out=[F(0)]*16
    for (i,j),v in f.items():
        sign, idx=mult((1<<i)+(1<<j),g)
        out[idx]+=c*sign*v
    return out
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(c,x): return [c*y for y in x]
pairs = list(combinations(range(4),2))
def curv(t,seed):return {ij: (t+seed+1)**2*(k+1)+ t**3-k*seed for k,ij in enumerate(pairs)}
def sub(x,y):return {ij:x[ij]-y[ij] for ij in pairs}
def ori(x,s):return {ij:s*x[ij] for ij in pairs}
ct=0
for N in (3,4,5,8):
  for t, seed, seam in product(range(N),range(5),(1,-1)):
    # A seam factor multiplies the gluino, not the reindexed gauge curvature.
    fm,f,fp=[curv(k%N,seed) for k in (t-1,t,t+1)]
    ap=seam if t==N-1 else 1
    am=seam if t==0 else 1
    dp,dm=sub(fp,f),sub(fm,f)
    direct_p=add(source(dp,F(ap,2)),source(dp,F(-ap,2),1))
    direct_m=add(source(dm,F(am,2)),source(dm,F(am,2),1))
    # Evaluate Z,Y at each actual shifted time, independently of the base row.
    def zy(k):
      g0,g1,g2=[curv(l%N,seed) for l in(k-1,k,k+1)]
      lap={ij:g0[ij]+g2[ij]-2*g1[ij] for ij in pairs}
      der={ij:F(g2[ij]-g0[ij],2) for ij in pairs}
      return (add(source(lap,F(-1,2)),source(der,-1,1)),
              add(source(der,1),source(lap,F(1,2),1)))
    zp,yp=zy(t+1); zm,ym=zy(t-1)
    assert direct_p==sc(F(ap,2),add(zp,yp))
    assert direct_m==sc(F(am,2),add(zm,sc(-1,ym)))
    ct+=2
cb=0
nd=4
dim=(3,3,3,3)
def shift(x,i,k):
    return tuple((v+k)%dim[j] if i==j else v for j,v in enumerate(x))
for site in product(*(range(n) for n in dim)):
  for seed in range(3):
    def A(x,i):
      return ((sum((j+2)*(v+1)**2 for j,v in enumerate(x))+i+seed)**3) % 23
    def face(x,i,j):
      return A(x,i)+A(shift(x,i,1),j)-A(shift(x,j,1),i)-A(x,j)
    def clov(x,i,j):
      return sum(face(shift(shift(x,i,r),j,s),i,j)
                 for r,s in product((-1,0),repeat=2))
    def der(i,j,k):return clov(shift(site,i,1),j,k)-clov(shift(site,i,-1),j,k)
    for i,j,k in combinations(range(4),3):
      cyc=der(i,j,k)+der(j,k,i)+der(k,i,j)
      rhs=add(source({p:der(i,j,k) if p==(j,k) else 0 for p in pairs},-1,1<<i),
              source({p:-der(j,k,i) if p==(i,k) else 0 for p in pairs},-1,1<<j),
              source({p:der(k,i,j) if p==(i,j) else 0 for p in pairs},-1,1<<k))
      assert rhs[(1<<i)+(1<<j)+(1<<k)] == -cyc==0
      cb+=1
print(ct,'exact temporal projector/reindex and seam tests; ',cb,'exact 4d centered clover cubic cancellation tests',sep='')
