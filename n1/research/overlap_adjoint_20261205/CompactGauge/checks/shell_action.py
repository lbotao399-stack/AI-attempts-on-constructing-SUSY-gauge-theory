"""Signed rotations, both axial cases, sphere integrals and central equation signs."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, scale, mul, tr, parity, ident
from channels import axes, gamma, chir, c, planes


def multiplicity(*types):
    # Split the two SU(2) products, then average their monomials over the 192 matrices.
    poly = Counter({(0,0):1})
    def cheb(j):
        from math import comb
        return {j-2*r:(-1)**r*comb(j-r,r) for r in range(j//2+1)}
    for i,j in types:
        out = Counter()
        for x,y in product(cheb(i),cheb(j)):
            for (u,v),k in poly.items():
                out[u+x,v+y] += k*cheb(i)[x]*cheb(j)[y]
        poly = out
    total=0
    for (i,j),k in poly.items():
        if (i+j)%2:
            continue
        for (a,b),n in histogram.items():
            h=[2,b]
            for _ in range(2,abs(i-j)//2+1):
                h.append(b*h[-1]-a*a*h[-2])
            total += n*k*a**min(i,j)*h[abs(i-j)//2]
    assert total%384==0
    return total//384


histogram=Counter()
for p,z in product(permutations(axes),product((-1,1),repeat=4)):
    if parity(p)*(-1)**z.count(-1)<0:
        continue
    a=sum(z[i] for i in axes if p[i]==i)
    b=sum(z[i]*z[p[i]] for i in axes if p[p[i]]==i)
    histogram[a,2+(a*a-b)//2]+=1


def counts():
    assert sum(histogram.values())==192
    v,u,w,t=(1,1),(3,1),(1,3),(2,2)
    plus,minus=(1,0),(0,1)
    f=[(2,0),(0,2)]
    neutral=[(0,0)]*2+[(4,0),(0,4)]+[t]*3+f
    odd=[(2,1),(0,3),(0,1)]
    for i,j in product(odd,repeat=2):
        assert multiplicity(i,j)==(i==j)
    assert [sum(multiplicity(*r,x) for x in odd) for r in [(plus,),(plus,v),(minus,)]]==[0,2,1]
    # F' psi , F psi', and the bracket-valued cubic with minus two and plus one.
    assert [sum(multiplicity(plus,x,minus) for x in (u,w)),
            sum(multiplicity(plus,x,(1,2)) for x in f),
            multiplicity(plus,plus,(0,2)), multiplicity(plus,(3,0))]==[0,1,0,0]
    assert [multiplicity(x,y) for x,y in [(v,v),(v,u),(v,w),(u,u),(u,w)]]==[1,0,0,1,1]
    assert [multiplicity(x) for x in product((2,4),repeat=2)]==[0,0,0,1]
    assert [sum(multiplicity(t,x) for x in neutral),
            sum(multiplicity(y,x) for x in neutral for y in f),
            sum(multiplicity(x) for x in neutral)]==[6,2,2]
    assert multiplicity(t,t)==2 and sum(multiplicity(x,y) for x,y in product(f,repeat=2))==2


B=scale(c,-1)
V=[mul(g,B) for g in gamma]
def jet(axis,i):
    z=[[int(j==axis and k==i) for k in axes] for j in axes]
    z[3]=[-x[i] for x in mul(gamma[3],gamma[axis])]
    assert not any(sum(gamma[r][j][k]*z[r][k] for r,k in product(axes,repeat=2)) for j in axes)
    return z


def shells():
    assert mul(*gamma)==chir
    for i,j in planes:
        s=mul(gamma[i],gamma[j])
        for mu in axes:
            assert add(mul(s,V[mu]),mul(V[mu],tr(s)))==add(scale(V[i],2*(mu==j)),scale(V[j],-2*(mu==i)))
    for I,J in [((0,1),(2,3)),((2,3),(0,1))]:
        for a,b,m,n in product(I,I,J,J):
            assert sum(x[a][m]*x[b][n] for x in V)==-2*B[a][b]*B[m][n]
        for l,i in product(range(3),I):
            z=jet(l,i)
            for a,b,m in product(I,I,J):
                lhs=sum(mul(gamma[r],gamma[s],B)[a][b]*gamma[s][m][k]*z[r][k]
                        for r,s,k in product(axes,repeat=3))
                assert lhs==-2*sum(V[r][a][m]*z[r][b] for r in axes)
    for ell in (2,3,4,7,14,26,27,56,248):
        assert -2*2*(-2*ell)==8*ell


def extra():
    # 72 times the flux of sym(psi_c partial_{i,d} psi_j) on one minus letter.
    # pi^2 removed.  Six permutations, t inverse 1/2, spherical denominator 6.
    def flux(a,b,h,z):
        value=0
        for mu,nu,g,d in product(axes,axes,(0,1),(2,3)):
            for k,i,j in permutations((g,a,b)):
                m=sum(((mu==r)*V[nu][j][h]-2*(mu==nu)*V[r][j][h]-2*(nu==r)*V[mu][j][h])*z[r][k]
                      for r in axes)
                value+=V[mu][g][d].conjugate()*V[nu][i][d]*(m-3*V[mu][k][h]*z[nu][j])
        return value
    data=[flux(0,0,h,jet(l,i)) for l,i,h in product(range(3),(0,1),(2,3))]
    return data


def central():
    for p in product(range(-2,3),repeat=4):
        den=sum(x*x for x in p)
        # (i gamma.p) (i gamma.p B) is minus den B.
        t=add(*(scale(g,1j*x) for g,x in zip(gamma,p)))
        assert mul(t,t,B)==scale(B,-den)
        for nu,(r,s) in product(axes,planes):
            x=sum(p[mu]*(p[mu]*p[r]*(nu==s)-p[mu]*p[s]*(nu==r)
                         -p[nu]*p[r]*(mu==s)+p[nu]*p[s]*(mu==r)) for mu in axes)
            assert x==den*(p[r]*(nu==s)-p[s]*(nu==r))


if __name__=='__main__':
    counts()
    central()
    shells()
    assert extra()==[144j,0,0,-144j,144,0,0,-144,0,-288j,0,0]
    print("192 signed rotations, both chiralities, central equations, 12 extra flux entries passed")
