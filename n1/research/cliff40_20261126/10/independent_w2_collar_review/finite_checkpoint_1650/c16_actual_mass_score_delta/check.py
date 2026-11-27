import sys,hashlib,json
from pathlib import Path
from fractions import Fraction as F
import numpy as np
p=Path('/tmp/ward-n6-archived-pivot.wLryNq')
sys.path.insert(0,str(p))
from ratio import cp,cm,cs,cn,cd,ad,enclosure
from gram import pt,add,sub,mul,up
raw=Path('/tmp/ward-heavy-anchor-pins.kwAtUx/fields/810019.f64')
def pin(f,d): assert hashlib.sha256(f.read_bytes()).hexdigest()==d
pin(raw,'b8c339e42c0087d88a859932f07a51ea9bd1dbbe42e4a2cae953893109d77733')
pin(p/'anchors.npy','6ecf6eccc7fead8c2808fbf6d6e34ec10a0342a964f9f044fc3d7616be81471f')
pin(p/'receipt.json','d623d065e4ca43f9b0d70e3adc0bb9145c4ebcb12b00ee03cd413088864d3405')
r=json.loads((p/'receipt.json').read_text());X=np.load(p/'anchors.npy',allow_pickle=False)
# C has exactly one signed unit per spin row. Only sign changes/permutations.
CX=np.stack((X[:,3],-X[:,2],X[:,1],-X[:,0]),axis=1).reshape(-1,12);X=X.reshape(-1,12)
def isum(x):
 while len(x[0])>1:
    m=len(x[0])//2
    z=add((x[0][:2*m:2],x[1][:2*m:2]),(x[0][1:2*m:2],x[1][1:2*m:2]))
    if len(x[0])%2:z=tuple(np.append(z[k],x[k][-1]) for k in range(2))
    x=z
 return x[0][0],x[1][0]
def extend(x,h):return add(x,(-h,h))
Z=[[cp(0) for _ in range(12)] for _ in range(12)]
T=[[cp(0) for _ in range(12)] for _ in range(12)]
for i in range(12):
 for j in range(i+1,12):
    v=r['compressed_complex_centers'][i][j]; e=r['compressed_component_radii'][i][j]
    Z[i][j]=tuple(extend(pt(x),e) for x in v); Z[j][i]=cn(Z[i][j])
    a,b=pt(X[:,i].real),pt(X[:,i].imag);c,d=pt(CX[:,j].real),pt(CX[:,j].imag)
    m=isum(sub(mul(a,c),mul(b,d))),isum(add(mul(a,d),mul(b,c)))
    ei,ej=(r['inverse_error'][k] for k in (i,j))
    rho=up(up(187*up(ei+ej))+up(ei*ej)) # ||X_exact,col||<=4*98304/2113<187.
    T[i][j]=tuple(extend(x,rho) for x in m);T[j][i]=cn(T[i][j])
def mm(A,B):
 out=[]
 for i in range(12):
    l=[]
    for j in range(12):
        s=cp(0)
        for k in range(12):
            z=cm(A[i][k],B[k][j]);s=(add(s[0],z[0]),add(s[1],z[1]))
        l.append(s)
    out.append(l)
 return out
base=ad(tuple(map(F,map(float,np.frombuffer(raw.read_bytes(),dtype='<f8').reshape(1296,4,4)[0,1]))))
tests={'identity':(F(1),F(0),F(0),F(0)),'rotate_x':(F(3,5),F(4,5),F(0),F(0)),
 'rotate_yz':(F(1,3),F(0),F(2,3),F(2,3))}
for name,q in tests.items():
 R=ad(q);K=[[cp(0) for _ in range(12)] for _ in range(12)]
 for s in range(2):
    for i in range(3):
      for j in range(3):
        x,y=3*s+i,6+3*s+j
        K[x][y]=(enclosure(-(R[i][j]-base[i][j])),pt(0));K[y][x]=cn(K[x][y])
 A=mm(K,Z);B=mm(K,T)
 for i in range(12):A[i][i]=(add(A[i][i][0],pt(1)),A[i][i][1])
 # outward Gaussian elimination; ratio proof certifies invertibility; verify every pivot directly.
 for i in range(12):
    a=A[i][i]
    A[i]=[cd(x,a) for x in A[i]];B[i]=[cd(x,a) for x in B[i]]
    for j in range(12):
      if j==i:continue
      f=A[j][i]
      A[j]=[cs(x,cm(f,y)) for x,y in zip(A[j],A[i])]
      B[j]=[cs(x,cm(f,y)) for x,y in zip(B[j],B[i])]
 re=pt(0);im=pt(0)
 for i in range(12):re=add(re,B[i][i][0]);im=add(im,B[i][i][1])
 re=mul(re,pt(.5)); im=mul(im,pt(.5));assert im[0]<=0<=im[1]
 print(name,'mass_score_after_minus_before',list(map(float,re)),'imaginary enclosure',list(map(float,im)))
