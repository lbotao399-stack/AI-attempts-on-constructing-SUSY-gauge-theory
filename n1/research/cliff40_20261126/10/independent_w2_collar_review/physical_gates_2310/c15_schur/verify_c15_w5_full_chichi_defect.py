import numpy as np
from itertools import product
def run(p,root):
 i=pow(root,3,p); assert i*i%p==p-1 and pow(root,6,p)==p-1
 inv=lambda a:pow(int(a)%p,-1,p)
 def matinv(a):
    n=len(a); b=np.hstack((a%p,np.eye(n,dtype=np.int64))); 
    for j in range(n):
      k=next(k for k in range(j,n) if b[k,j])
      b[[j,k]]=b[[k,j]]
      b[j]=b[j]*inv(b[j,j])%p
      v=b[:,j].copy(); v[j]=0
      b=(b-v[:,None]*b[j])%p
    return b[:,n:]
 sx=np.array([[0,1],[1,0]]); sy=np.array([[0,-i],[i,0]]); sz=np.diag([1,-1]); I=np.eye(4,dtype=np.int64)
 gam=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,np.eye(2,dtype=np.int64))]
 assert all(np.array_equal((g@g)%p,I) for g in gam)
 V=list(product(range(6),repeat=4)); coarse=list(product(range(2),repeat=4)); ks=V
 # Exact finite-field Fourier transform; time half shift implements fine AP.
 def ft(a, sign):
    for ax in range(4):
      delta=(ax==0)
      vals=np.array([[pow(root,sign*(2*k+delta)*x,p) for x in range(6)] for k in range(6)])
      if sign==1: vals=vals.T
      a=np.moveaxis(np.tensordot(vals,a,axes=(1,ax)),0,ax)%p
    return a
 def mkQ():
    Q=np.zeros((4*6**4,64),dtype=np.int64)
    H=np.zeros_like(Q)
    for j,c in enumerate(coarse):
       for d in product((-1,0,1),repeat=4):
         x=tuple((3*c[k]+d[k])%6 for k in range(4))
         unwrap=3*c[0]+d[0]
         seam=(-1 if unwrap<0 or unwrap>=6 else 1)
         # Q^T: centered AP extension across boundary.
         ix=4*V.index(x)
         Q[ix:ix+4,4*j:4*j+4]=seam*inv(9)*I%p
         if j==0 and d[:2]==(1,1):
            k=sum(a!=0 for a in d)
            H[ix:ix+4,4*j:4*j+4]=4*i*inv(9*k*(k-1))*I%p
    return Q,H
 Q,H=mkQ()
 DF={}
 for k in ks:
   D=4*I
   for ax,g in enumerate(gam):
     r=pow(root,2*k[ax]+(ax==0),p)
     D=D-inv(2)*(r*(I-g)+inv(r)*(I+g))
   DF[k]=matinv(D)
 def green(Y, trans=False):
   Y=ft(Y.reshape((6,)*4+(4,-1)),-1)
   for k in ks:
     kr=tuple((-v-(ax==0))%6 for ax,v in enumerate(k))
     d=DF[kr].T if trans else DF[k]
     Y[k]=(d @ Y[k])%p
   return ft(Y,1).reshape(5184,-1)*inv(1296)%p
 R=green(Q); L=green(Q,True).T
 assert np.array_equal((Q.T@R)%p,(L@Q)%p)
 W=(np.eye(64,dtype=np.int64)+Q.T@R)%p
 Wi=matinv(W)
 # Verify independent direct AP stencil against the Fourier inverses.
 x=4*V.index((1,0,0,0)); y=4*V.index((1,1,0,0))
 def direct(F, tr=False):
   F=F.reshape((6,)*4+(4,-1))
   O=4*F
   for ax,g in enumerate(gam):
      for s in (-1,1):
         P=np.roll(F,-s,axis=ax)
         if ax==0: P[5 if s==1 else 0]*=-1
         P=np.einsum("ab,...bc->...ac",(I+(s if tr else -s)*(g.T if tr else g)),P)
         O-=inv(2)*P
   return O.reshape(5184,-1)%p
 assert np.array_equal(direct(R),Q)
 assert np.array_equal(direct(L.T,True),Q)
 def defect(F,n):
   B=np.zeros_like(F)
   B[x:x+4]=(-pow(4*i,n,p)*inv(2)*(I-gam[1]))@F[y:y+4]%p
   B[y:y+4]=(-pow(-4*i,n,p)*inv(2)*(I+gam[1]))@F[x:x+4]%p
   return B
 B=defect(R,1)
 dW=(H.T@R-L@H-L@B)%p
 # Q'(charge+) = H^T, (Q^T)'(charge+) = -H, Q''=(-16)/(4i)*H^T, similarly its transpose.
 H2=(-16*inv(4*i)*H)%p
 GB=green(B); GH=green(H)
 d2W=(H2.T@R+L@H2-2*(H.T@GH)-2*(H.T@GB)+2*(L@defect(GH,1))+2*(L@defect(GB,1))-L@defect(R,2))%p
 J=(-3*Wi@dW@Wi)%p
 J2=(3*Wi@(2*dW@Wi@dW-d2W)@Wi)%p
 print(p,root,'same site charged derivative', np.trace(J[:4,:4])%p,
       'same site color-and-spin trace curvature',2*np.trace(J2[:4,:4])%p, 'components',J2[:4,:4].tolist())
 return J,J2
if __name__=='__main__':
 A,B=run(97,6); assert 2*np.trace(B[:4,:4])%97==19
 A,B=run(193,49); assert 2*np.trace(B[:4,:4])%193==133

