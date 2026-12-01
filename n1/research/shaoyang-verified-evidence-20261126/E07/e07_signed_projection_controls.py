"""Exact exterior/Wick/projector controls; not a gauge integral."""
import itertools as it
import sympy as s

n=6
p,q,r=s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)
G=[s.kronecker_product(p,x) for x in [p,q,r]]+[s.kronecker_product(q,s.eye(2))]
def gamma(indices):
    A=s.eye(4)
    for i in indices: A=A*G[i]
    return A
Cliff=[gamma(idx) for k in range(5) for idx in it.combinations(range(4),k)]
for i,A in enumerate(Cliff):
    for j,B in enumerate(Cliff):
        assert s.trace(A.H*B)/4 == int(i==j)
T=4*G[0]*G[1]+7*G[2]*G[3]+11*G[0]
assert s.trace((G[0]*G[1]).H*T)/4==4
# Two mechanisms collinear without any shared operator identity beyond this channel.
assert s.trace((G[0]*G[1]).H*(T+9*G[0]*G[1]))/4==13

K=s.Matrix(n,n,lambda i,j: 0 if i==j else ((i+1)*(j+3)+1 if i<j else -((j+1)*(i+3)+1)))
means=s.Matrix([[1,2],[2,3],[-2,1],[3,0],[0,2],[2,-1]])
co=s.Rational(2,3)
def wick(words, forced, coefficient=1):
    """All perfect matchings of four ordered fields flagged by inside pair."""
    out=0
    choices=[(0,1,2,3,1),(0,2,1,3,-1),(0,3,1,2,1)]
    for u,v,x,y,sign in choices:
        if u<3 and v<3: a,b,c,d=u,v,x,y
        else: a,b,c,d=x,y,u,v
        i,j,k,l=[words[pos] for pos in (a,b,c,d)]
        c_k_l=co*(means[k,0]*means[l,1]-means[k,1]*means[l,0])
        out+=coefficient*sign*K[i,j]*((0 if forced else K[k,l])+c_k_l)
    return out
for i,j,k,l in it.permutations(range(n),4):
    row=[(K[i,j],k),(-K[i,k],j),(K[j,k],i)]
    raw=sum(z*K[u,l] for z,u in row)
    lifted=sum(z*co*(means[u,0]*means[l,1]-means[u,1]*means[l,0]) for z,u in row)
    assert raw+lifted==wick((i,j,k,l),False)
    assert lifted==wick((i,j,k,l),True)
print("16×16 Clifford traces exact; 360 ordered Wick tuples pass")
# Signed Gram: if sector weights have opposite signs, norm can vanish.
w=[s.Integer(2),s.Integer(-1)]
x=[s.Integer(1),s.sqrt(2)]
assert sum(a*b*b for a,b in zip(w,x))==0
print("nonzero vector can be null in signed matching Gram")
