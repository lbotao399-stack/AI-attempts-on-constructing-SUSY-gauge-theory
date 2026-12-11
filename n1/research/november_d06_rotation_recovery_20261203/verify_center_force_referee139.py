"""Independent finite checks only, not a continuum or signed-law proof."""
from fractions import Fraction as F
import sympy as S

# Six independent Grassmann generators (three bars/three psi). Keep the oriented
# wedge order in the bit string. Coherent exterior vectors could be multiplied on
# either side unchanged; their coefficients do not depend on the varied link.
def wedge(a,b):
    out={}
    for u,x in a.items():
        for v,y in b.items():
            if u&v: continue
            inv=sum(((v&((1<<k)-1)).bit_count()) for k in range(6) if u&(1<<k))
            w=u|v
            out[w]=out.get(w,0)+(-1)**inv*x*y
    return {k:S.expand(v) for k,v in out.items() if S.expand(v)!=0}
def accum(a,b):
    return {k:S.expand(a.get(k,0)+b.get(k,0)) for k in a.keys()|b.keys()}
t=S.symbols('t')
def bilinear(xs):
    out={}
    for i,j,x in xs:
        out=accum(out,wedge({1<<i:x},{1<<j:1}))
    return out
G=bilinear([(0,3,t-2),(1,4,2*t+3),(2,5,1),(0,1,3*t-1),(2,1,t),(4,5,2*t-3),(3,5,4),(2,4,7)])
E={0:1}; power={0:1}
for n in range(1,4):
    power=wedge(power,G); E=accum(E,{k:v/S.factorial(n) for k,v in power.items()})
lhs={k:S.diff(v,t) for k,v in E.items()}
rhs=wedge({k:S.diff(v,t) for k,v in G.items()},E)
assert all(S.expand(lhs.get(k,0)-rhs.get(k,0))==0 for k in lhs.keys()|rhs.keys())
assert 63 in rhs and rhs[63]!=0

# A genuinely charged intermediate model. P fixes first three coordinates;
# last three have sign charge. T commutes with the charge but differs by sector.
# In configuration coordinates the rare mark and both endpoint sources are
# multiplication operators; they do not commute with either transfer block.
q=S.Rational
U=S.Matrix([[q(3,5),-q(4,5),0],[q(4,5),q(3,5),0],[0,0,1]])
V=S.Matrix([[1,0,0],[0,q(5,13),-q(12,13)],[0,q(12,13),q(5,13)]])
O=V*U; Q=U*V; I=S.eye(3); zero=S.zeros(3)
def color(M):
    return zero.row_join(M).col_join(M.T.row_join(zero))
P=S.diag(1,1,1,0,0,0)
T=S.diag(O*S.diag(81,64,49)*O.T,Q*S.diag(100,36,25)*Q.T)
R=color(S.diag(0,0,2)); D=color(S.diag(3,-2,1))
M=R.T*R; D0=D-R
assert R.T==R and M==R*R.T and M*T!=T*M and D*T!=T*D
etas=[O[:,i].col_join(S.zeros(3,1)) for i in range(3)]
ds=[9,8,7]; vals=[v*v for v in ds]
assert P*R*P==S.zeros(6)
count=0
for s in [1,2,4]:
    N=4*s+5; Z=sum(v**N for v in vals)
    for A,B in [(D,R),(R,D0)]:
        for i in range(2):
            v=A.T*(T**s)*B*etas[i]
            wave=q(vals[i]**N,Z)
            left=0
            for j in range(i+1,3):
                g=(etas[j].T*v)[0]/(ds[i]*ds[j])**s
                left+=wave*g*g
            pref=wave*q(vals[i],vals[-1])**s/vals[i]**(2*s)
            assert left>0 and left<=pref*v.dot(v)
            count+=1
    # Compare the full sum in original orientation before a p_j swap.
    entry=sum(vals[i]**(N-2*s)*(R.T*T**s*D0*etas[i]).dot(R.T*T**s*D0*etas[i]) for i in range(3))
    assert entry>0
    assert entry==S.trace(P*T**(N-2*s)*D0.T*T**s*M*T**s*D0)
    # Insertion of a neutral Gauss projection on the internal arc destroys the effect.
    assert S.trace(P*T**(N-2*s)*D0.T*P*T**s*M*T**s*P*D0)==0
k=(F(15,16)+20*(F(3,10)**2/2-F(3,10)**4/24))*F(15,16)
assert k==F(109845,64000) and 4*k>2+F(17,10000)
print(f'PASS: 6-generator oriented wedge differentiation, {count} strict mixed charged Gram tests, 3 noncommuting middle-cut trace tests (charged projection falsifier), R84/physical exponent arithmetic')
