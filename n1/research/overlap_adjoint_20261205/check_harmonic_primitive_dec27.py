import sympy as s
z,L=s.symbols('z L', positive=True)
S={1:L**2/z}
for n in range(1,6):
 p=S[n]; S[n+1]=s.factor((4*L**2*(z*(1-z)*s.diff(p,z,2)+(1-2*z)*s.diff(p,z)/2)+4*n*n*p)/(2*n*(2*n+1)))
P=s.factor(-z**5*s.diff(S[4],z)/(4*L**8)); abar=s.factor(z**5*(S[5]-S[4])/(2*L**10)); Q=z+(1-z)*P**2
# Endpoint functions exact rational; avoid expanding full.
A=abar/Q; B=(P/2-z*(1-z)*s.diff(P,z))/Q
def ev(f,k):return s.factor(f.subs(z,k))
def H(C,k):return s.factor((1-2*k)*ev(s.diff(C,z),k)/4+ev(B,k)**2*ev(C,k))
c=(L*L-1)/(6*L*L);A0,B0,A1,B1=[ev(f,k) for f,k in [(A,0),(B,0),(A,1),(B,1)]]
assert A0==B0==s.Rational(1,2)
Ha0,Hb0,Ha1,Hb1=H(A,0),H(B,0),H(A,1),H(B,1)
N=lambda HA0,HB0,HA1,HB1:s.factor(2*HA1-4*A1*HA0-2*HB1+4*B1*HB0)
np=N(Ha0,Hb0,Ha1,Hb1)
na1=s.factor(-2*c*A1+(-3*ev(S[6],1)/8-ev(S[5],1)/4+ev(S[4],1)/2)/L**12)
nb1=s.factor(-(2*c+1/(2*L**2))*B1+ev(s.diff(S[5],z),1)/(40*L**10))
nt=N(c,c+1/(8*L**2),na1,nb1)
expected=-(7376*L**10-2594*L**8-11013*L**6-4142*L**4+1292*L**2+576)/(34020*L**10)
expected2=(174272*L**10+859210*L**8+1033131*L**6+447370*L**4+572*L**2-175680)/(935550*L**10)
assert s.simplify(np-expected)==0
assert s.simplify(np+3*nt-expected2)==0
print('PASS exact symbolic parallel, transverse, complete isotropic normalized expressions')
print('parallel L=3',np.subs(L,3),'total L=3',s.factor((np+3*nt).subs(L,3)))
print('large L',s.limit(np,L,s.oo),s.limit(np+3*nt,L,s.oo))
