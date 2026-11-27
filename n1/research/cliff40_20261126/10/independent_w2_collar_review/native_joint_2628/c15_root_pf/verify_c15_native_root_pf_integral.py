from pathlib import Path
import hashlib
from fractions import Fraction as F
p=Path(__file__).resolve().parent/'verify_c15_star_projected_exact_anchor.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='a09b582a8f1dcc2a1f23c92edab5a5fcaba7c76e022a825bec35bb326c801306'
s=p.read_text()
# Avoid platform BLAS floating flags for the candidate only. Exact residual is retained.
s=s.replace('(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)))',"(np.einsum('ij,jk->ik',R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))))")
s=s.replace('delta[:4,4:]=-(I-gam[0]); delta[4:,:4]=-(I+gam[0])','delta[:4,4:]=(-1+1j)*(I-gam[0])/2; delta[4:,:4]=(-1-1j)*(I+gam[0])/2')
s=s.replace('zR=zI=0','Dr,Di=zmat(2*delta,M[:8],M[8:]); Dr+=2*scale*np.eye(8,dtype=int); scale*=2\nzR=zI=0')
s=s.replace('assert F(90983,100000)<ratio-rad<ratio+rad<F(90985,100000)','assert F(95438,100000)<ratio-rad<ratio+rad<F(95440,100000)')
exec(compile(s,'actual-lift-half-angle','exec'),{})
u,v=(F(95438,100000)-1,F(95440,100000)-1),(F(90983,100000)-1,F(90985,100000)-1)
A=(4*u[0]-v[1],4*u[1]-v[0])
B=(2*v[0]-4*u[1],2*v[1]-4*u[0])
assert F(-924,10000)<A[0]<A[1]<F(-922,10000)
assert F(20,10000)<B[0]<B[1]<F(23,10000)
assert A[1]+2*B[1]<0
r=F(1,16000); v=F(693147180560,10**12)
assert 2*29*r<F(125,26244)
kl=F(918,10)*(1-64*58*v*r)
assert kl>77
R=94**4
phicap=(r**3/9)*F(90983,100000)*(1-4*r)**4*kl
good=phicap*(F(32,87)**48)*(1-48*r)
bad=(F(1,4)**3/9)*(1-F(4,5)*F(1,4))**4*F(32,87)**2
fullupper=F(9,5)**4*R/(48*6)
assert good/fullupper>F(1,2**130)
assert bad/fullupper>F(1,2**35)
print('PASS exact true half-angle lift, off-axis native cap, and full one-link positive conditional bounds')
