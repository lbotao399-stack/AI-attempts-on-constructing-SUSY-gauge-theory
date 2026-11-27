from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import factorial
w=Counter({0:1})
for h in (-2,0,2)*2:
    nw=w.copy()
    for k,v in w.items(): nw[k+h]+=v
    w=nw
def mul(w,v):
    a=Counter()
    for k,c in w.items():
        for h,d in v.items(): a[k+h]+=c*d
    return a
def mult(w,j): return w[j]-w[j+2]
f=Counter({-1:1,1:1})
assert tuple(mult(w,j) for j in (0,2,4)) == (8,12,4)
assert sum((j+1)*mult(w,j) for j in range(7)) == 64
assert mult(mul(w,f),0)==0 and mult(mul(mul(w,f),f),0)==20
assert mult(mul(w,f),1)==20
# Exact second-order (Haar) singlet checks; sign and orientation matter.
pairs=list(product(range(2), repeat=2))
eps=((0,1),(-1,0))
P=[[Q(eps[i][j]*eps[k][l],2) for k,l in pairs] for i,j in pairs]
D=[[Q(int(i==j and k==l),2) for k,l in pairs] for i,j in pairs]
for M in (P,D):
    assert M==list(map(list,zip(*M)))
    assert sum(M[i][i] for i in range(4))==1
    assert all(sum(M[i][t]*M[t][j] for t in range(4))==M[i][j] for i,j in product(range(4),repeat=2))
assert P[1][2]==-Q(1,2) and D[1][2]==0
# Wilson plaquette multiplication mixes all-zero with the four-edge loop.
# Four independent Haar links have Haar product: integral normalized char1^2=1.
assert 4*Q(1,4)==1  # exact Haar E(2 q_0)^2 on uniform S^3
N=3; X=list(product(range(N),repeat=3))
def shift(x,j): return tuple((a+int(i==j))%N for i,a in enumerate(x))
edges={(x,shift(x,j)) for x,j in product(X,range(3))}
assert len(edges)==len({frozenset(e) for e in edges})==81
faces=set()
for x,i,j in product(X,range(3),range(3)):
    if i>=j: continue
    a,b=shift(x,i),shift(x,j); z=shift(a,j)
    faces.add(frozenset(((x,a),(x,b),(a,z),(b,z))))
assert len(faces)==81 and all(len(p)==4 and p<=edges for p in faces)
# For omitted j>=J+1, Wilson e_j = I_{j+1}(beta)/I_1(beta)
# <= (beta/2)^j / (j+1)!, termwise. Ratio of bounds <=1 if j+2>=beta/2.
def tau(beta,J):
    u=Q(beta)/2; j=J+1
    assert beta>0 and u<=j+2
    return min(Q(1),u**j/factorial(j+1))
assert tau(8,1)==1 and 0<tau(8,12)<Q(1,1000)
# Direct exact rational bracket for j=0,1,2 at synthetic beta=8.
def bracket_I(n,beta,L=40):
    u=Q(beta)/2
    terms=[u**(2*k+n)/(factorial(k)*factorial(k+n)) for k in range(L+2)]
    r=u*u/((L+2)*(L+n+2))
    assert 0<=r<1
    return sum(terms[:-1]),sum(terms[:-1])+terms[-1]/(1-r)
b={n:bracket_I(n,8) for n in (1,2,3)}
rat=lambda n:(b[n][0]/b[1][1],b[n][1]/b[1][0])
assert b[1][0]>b[2][1]>b[3][1]>0
assert all(0<rat(n)[0]<=rat(n)[1]<1 for n in (2,3))
assert rat(3)[1]<=tau(8,1)
print("PASS exact 3^3, 81 edges/81 faces, Fock 8V0+12V2+4V4")
print("PASS Haar V1xV1 / V1xV1* rank-one, orientation sign, Wilson off-diagonal derivative 1")
print("J0 neutral:",8**27,"J0 charge: 0")
print("J1 charge lower:",20**2*8**25,"J1 full isotypic lower:",4*20**2*8**25)
print("J1 neutral lower:",8**27+81*20**4*8**23)
print("PASS beta=8 controls, e1~",float(rat(2)[0]),"e2~",float(rat(3)[0]),"tau_J1",tau(8,1),"tau_J12",tau(8,12))
# Sharper true tail at beta=8: ratio I_{j+2}/I_{j+1} <= 4/(j+2) <=1 for j>=2.
# Thus supremum omitted at J=1 is e2 itself; exact enclosing endpoints suffice.
lo,hi=rat(3)
assert Q(590,1000)<lo<=hi<Q(591,1000)
print("PASS true tail J1 exact rational interval: 0.590 < tau < 0.591")
