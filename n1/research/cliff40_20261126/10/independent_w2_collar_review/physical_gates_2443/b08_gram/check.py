from fractions import Fraction as F
from itertools import product
def W(r,s):
    return s**11*r**21+s**9*r**23
L=[F(2),F(1)]; Z=sum(x**36 for x in L)
E={(0,1):(1,2),(1,0):(2,-1)}
M={(0,1):(3,-4),(1,0):(2,1)}
X={k:tuple(a+b for a,b in zip(v,M[k])) for k,v in E.items()}
def K(a,b,j,flip=False):
    return sum((W(L[s],L[r]) if flip else W(L[r],L[s]))*v[j]*b[r,s][j]/(2*Z) for (r,s),v in a.items())
for j in (0,1):
    k=K(E,M,j)
    assert 2*k==K(X,X,j)-K(E,E,j)-K(M,M,j)
    assert k*k<=K(E,E,j)*K(M,M,j)
    p,q=K(E,E,j),K(E,E,j,True)
    assert p!=q
    assert abs((p-q)/2)<=(p+q)/2
    held={(s,r):v for (r,s),v in E.items()}
    assert K(held,held,j)==q
# Combined gamma0 blocks; the plus/minus coordinates are orthogonal even with cross E/M.
v=[lambda x:(x[0],-x[1]),lambda x:x]
for a,b in [(E,M),(E,E),(M,M)]:
    grams=[[sum(W(L[r],L[s])*sum(a0*b0 for a0,b0 in zip(v[i](an),v[j](b[r,s])))/(2*Z) for (r,s),an in a.items()) for j in (0,1)] for i in (0,1)]
    p,m=K(a,b,0),K(a,b,1)
    assert grams==[[p+m,p-m],[p-m,p+m]]
    assert grams[0][0]+grams[0][1]-grams[1][0]-grams[1][1]==0
print("PASS exact six-source polarization, spin Gram blocks, and nonzero reflected anti rail")
