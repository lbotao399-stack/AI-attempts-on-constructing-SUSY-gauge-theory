"""Independent rational exterior-algebra regression for the centered onsite doubled local axial source.
Uses shared exact donor-convention rational fixtures, no interacting measure computation.
"""
import runpy
from fractions import Fraction as F
m=runpy.run_path('check_local_axial_majorana.py')
mm,add,scale,T,diag,tr,comm,quad,expA,wedge,combine,sourcecoef,bitlist,sign=[m[x] for x in ('mm','add','scale','T','diag','tr','comm','quad','expA','wedge','combine','sourcecoef','bitlist','sign')]
def block(a,b,c,d):return [u+v for u,v in zip(a,b)]+[u+v for u,v in zip(c,d)]
def eq(a,b):assert a==b
def integ(P,W,n):
 full=(1<<n)-1
 return sum(c*P.get(full^w,F(0))*sign(w,full^w) for w,c in W.items())
count=0
for kind in ('mixed2','mixed4','zero'):
 D,C,G,S=m['real_block_projector'](kind);n=len(D);I=diag([1]*n);Z=diag([0]*n)
 one=[I[i]+I[i] for i in range(n)]
 A=block(mm(C,D),Z,Z,scale(-1,C));L=block(mm(G,add(I,scale(-1,D))),G,mm(G,D),Z)
 eq(add(mm(T(L),A),mm(A,L)),diag([0]*(2*n)));eq(mm(one,L),mm(G,one))
 E=expA(A);normalizer=m['expA'](scale(-1,C)).get((1<<n)-1,F(0));assert normalizer
 xi={}
 for w in range(1<<n):
  O={0:F(1)}
  for i in bitlist(w):O=wedge(O,{1<<i:F(1),1<<(n+i):F(1)})
  xi[w]=O
 full_centered={w:(-1)**(w.bit_count()*(w.bit_count()-1)//2)*integ(E,O,2*n)/normalizer for w,O in xi.items()}
 J=sourcecoef(expA(mm(C,D)),n);corrected=wedge(J,expA(C)) # -C^-1=C
 eq({w:c for w,c in full_centered.items() if c},corrected);count+=len(xi)
 for f in ([1]*n,[2,2,-3,-3,2,2,-3,-3],[1,1,0,0,1,1,0,0]):
  Fp=diag(f);FF=block(Fp,Z,Z,Fp);M=scale(F(1,2),add(mm(FF,L),mm(L,FF)));B=add(mm(T(M),A),mm(A,M));delta=comm(FF,A)
  eq(B,scale(F(1,2),add(mm(T(L),delta),scale(-1,mm(delta,L)))));eq(mm(one,M),mm(mm(Fp,G),one));eq(tr(M),tr(mm(Fp,mm(G,add(I,scale(-1,D))))))
  Evariation=wedge(quad(B),E)
  for w,O in xi.items():
   scalar=integ(E,O,2*n)
   ch=sum(f[j]*G[j][j] for j in bitlist(w))
   eq(integ(Evariation,O,2*n)+ch*scalar,tr(M)*scalar);count+=1
 print(kind,'raw Pf',J[0],'index',tr(L),'centered nonzero source coefficients',sum(bool(c) for c in full_centered.values()))
print('PASS',count,'exact centered source/contact/Ward coefficients, including saturation')
