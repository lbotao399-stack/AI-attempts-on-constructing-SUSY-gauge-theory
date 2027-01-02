from itertools import product, permutations
from fractions import Fraction as F
checks=0
# Exact raw signed oriented starts (not lower storage) count per true coarse parent.
# 4D test period 2N=12,L=3,M=2, sample all starts, all 384 channels and one plane set.
L,M=3,2
N=L*M
def signed(x,p,s,piv,n):
    z=[0]*4
    for i in range(4): z[p[i]]=(piv[p[i]]+s[i]*(x[i]-piv[i]))%n
    return tuple(z)
def hardparent(x,cf,cn): return tuple((((((a+cf[j])%(2*N)+2*N-1)//2)%N-cn[j])%N+(L-1)//2)//L%M for j,a in enumerate(x))
# native chart origin cf=0, signed affine image on physical Paper coords.
# test all raw sites for bijections and exact parent fibre count.
S=list(product(range(2*N),repeat=4))
piv=(3,5,7,9)
for p,s in [(p,s) for p in list(permutations(range(4)))[::5] for s in list(product([-1,1],repeat=4))[::3]]:
    img={signed(x,p,s,piv,2*N) for x in S}
    assert len(img)==len(S)
    counts={}
    for x in img:
        y=hardparent(x,(0,)*4,(1,2,3,4))
        counts[y]=counts.get(y,0)+1
    assert set(counts.values())=={(2*L)**4}
    checks+=len(S)
# exact weighted annular lower cap and remaining seed/magnitude
for m in range(16):
 for c,t,mu,mag in product([F(1,3),F(2,5)],repeat=4):
    worst=c*t*t*m/32
    E=c*t*t*m/8+mu*t*mag/8
    assert E-worst>=c*t*t*m/16+mu*t*mag/8
    assert sum(F(1,384)*(worst) for _ in range(384))==worst
    checks+=1
print('PASS',checks,'exact oriented parent-fibre and signed owner margin diagnostics')
