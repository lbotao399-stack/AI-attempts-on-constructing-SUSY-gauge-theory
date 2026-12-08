from fractions import Fraction as Q
from itertools import permutations,product
from collections import defaultdict
n=(1,1,0,2)
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
S=lambda x:tuple(x[:3])+(-x[3],)
H=lambda x:tuple(Q(a)-Q(dot(n,x),3)*b for a,b in zip(x,n))
R=lambda x:S(H(x))
c=0
assert dot(n,n)==6; c+=1
assert 2*Q(4,6)-1==Q(1,3); c+=1
for j in (1,2):
    assert all((j*n[i])%3 for i in (0,1,3)) and (j*n[2])%3==0; c+=4
    assert all((j*S(n)[i])%3 for i in (0,1,3)); c+=3
for x in product(range(-5,6),repeat=4):
    y=H(x)
    assert all(t.denominator==1 for t in y)==(dot(x,n)%3==0); c+=1
    assert H(y)==x and dot(y,y)==dot(x,x) and y[2]==x[2]; c+=3
    if dot(x,n)%3==0:
        ry=R(x)
        assert dot(S(ry),n)%3==0 and H(S(ry))==x and ry[2]==x[2]; c+=3
# Every proper signed permutation of three transverse coordinates.
group=[]
for p in permutations(range(3)):
    parity=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    for s in product((-1,1),repeat=3):
        if parity*s[0]*s[1]*s[2]==1: group.append((p,s))
assert len(group)==24; c+=1
for m in product(range(4),repeat=3):
    d=sum(m)
    if d>3: continue
    coeff=defaultdict(Q)
    for p,s in group:
        new=[0]*3; val=1
        for i in range(3): new[p[i]]=m[i]; val*=s[i]**m[i]
        coeff[tuple(new)]+=Q(val,24)
    coeff={key:v for key,v in coeff.items() if v}
    if d==0: assert coeff=={(0,0,0):1}
    elif d==2 and max(m)==2:
        assert coeff=={(2,0,0):Q(1,3),(0,2,0):Q(1,3),(0,0,2):Q(1,3)}
    else: assert not coeff
    c+=1
# Ternary compatible tilings and N/L even; exact toy threshold, not a theorem of the margin.
for j in range(0,60):
    N=36*3**(2*j)
    for t in (1,2,3,4,5,6,7,8,9,10,15,20):
        sizes=sorted({d*3**k for d in (1,2) for k in range(0,2*j+3) if (N%(2*d*3**k))==0})
        candidates=[s for s in sizes if s>=t]
        if candidates:
            L=min(candidates)
            assert t<=L<=2*t and N%(2*L)==0; c+=2
print(f"{c} exact reflection, alias, transverse invariant and tiling controls passed")
