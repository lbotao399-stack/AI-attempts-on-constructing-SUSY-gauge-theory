from pathlib import Path
import hashlib
from fractions import Fraction as F
import numpy as np
d=Path(__file__).resolve().parent
pins=[
 ('verify_c15_star_projected_green.py','b519ce24ff2eaba4a95e54dedbefa919c26d2a259c3ae6ff479f388f53c05120',1),
 ('verify_c15_star_projected_green0.py','954adb7c21ac9f410cc102ccdf3e5e2e7829da8a617042d555906a07724d102b',-1)]
for file,sha,charge in pins:
 p=d/file
 assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 env={}
 exec(compile(p.read_text(),file,'exec'),env)
 n,idxg=(env[x] for x in ('scale','inds'))
 err=env['mat_err']
 rows=(0,2,7,9)
 xs=env['xs']
 assert [xs[idxg[k]] for k in rows]==[(1,0,0,0),(1,1,0,0),(2,0,0,0),(2,1,0,0)]
 idx=[4*k+a for k in rows for a in range(4)]
 I=env['I']; ga=np.asarray(env['gam'][0].real,dtype='int64')
 assert np.all(env['gam'][0].imag==0)
 G,H=[env[f][np.ix_(idx,idx)] for f in ('Hr','Hi')]
 D=np.zeros((16,16),dtype=np.int64); R=D.copy()
 for j in range(4):
    s=1 if j<2 else -1
    D[4*j:4*j+4,4*j:4*j+4]=I+s*ga
    R[4*j:4*j+4,4*j:4*j+4]=I-s*ga
 U=D@G@R; V=D@H@R
 A=U.T@U+V.T@V; B=U.T@V-V.T@U
 assert F(int(np.trace(A)),(4*n)**2)<(F(11,100)-4*err)**2
 for _ in range(5):
    A,B=A@A-B@B,A@B+B@A
 assert int(np.trace(B))==0
 assert F(int(np.trace(A)),(4*n)**64)<(F(45,1000)-err)**64
 for a in range(2):
    i=4*a;j=4*(a+2)
    tr=np.trace(G[j:j+4,i:i+4]@(I-ga))+np.trace(G[i:i+4,j:j+4]@(I+ga))
    c=charge*F(int(tr),2*n)
    assert F(45,1000)<c-4*err<c+4*err<F(1,20)
    print('charge',charge,'link',a,'certified trace coefficient signed approx',float(charge*c))
remainder=3*F(11,100)**2/(1-F(9,100))
assert remainder<F(4,100)
x=F(24,100); y=F(4,100)
assert 1-x+x*x/2-x*x*x/6>F(39,50)
assert 1/(1-y)==F(25,24)
P=F(25,24)/F(39,50)
assert P<F(1336,1000)
M=P*94**4
assert F(21,80)/M>F(1,2**29)
assert F(3,25)**3/9*160*F(32,87)**6/M>F(1,2**41)
print('PASS: exact spin-hop projection, global original two-link positive lift in (.78,25/24), true full conditional bracket')
