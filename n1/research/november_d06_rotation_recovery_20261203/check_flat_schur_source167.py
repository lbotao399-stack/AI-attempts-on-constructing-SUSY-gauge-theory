"""Independent exact rational audit of a 4D affine Gaussian curl fixture."""
from fractions import Fraction as R
from itertools import product
from math import factorial

# Rational orthogonal frame: columns of a 4×4 Hadamard matrix.
C = [[R(x,2) for x in row] for row in
     ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))]
col = lambda a, i: [row[i] for row in a]
dot = lambda v,w: sum(x*y for x,y in zip(v,w))
d1 = col(C,0)
d2 = [[C[i][0]+C[i][1], 2*C[i][0]+C[i][2]/2, 3*C[i][0]] for i in range(4)]
J = [[d2[i][j] - d1[i]*dot(d1,col(d2,j)) for j in range(3)] for i in range(4)]
Q = [[dot(col(J,i),col(J,j)) for j in range(3)] for i in range(3)]
assert Q == [[1,0,0],[0,R(1,4),0],[0,0,0]]
assert [dot(d1,col(C,j)) for j in range(4)] == [1,0,0,0]
assert col(J,0) == col(C,1) and [2*x for x in col(J,1)] == col(C,2)

zero = (0,0,0,0)
def acc(*ps):
    q = {}
    for p in ps:
        for exp,a in p.items():
            q[exp] = q.get(exp,0)+a
    return {e:a for e,a in q.items() if a}
def scale(p,b): return {e:b*a for e,a in p.items() if b*a}
def mul(p,q):
    return acc(*[{tuple(x+y for x,y in zip(e,f)):a*b}
                 for e,a in p.items() for f,b in q.items()])
def moment(n):
    return 0 if n%2 else R(factorial(n),(2**(n//2))*factorial(n//2))
def integrate(p, inds):
    ans=[]
    for e,c in p.items():
        a=c
        for i in inds: a*=moment(e[i])
        f=tuple(0 if i in inds else x for i,x in enumerate(e))
        ans.append({f:a})
    return acc(*ans)
def norm(p): return integrate(mul(p,p),range(4)).get(zero,0)

basis = [tuple(int(i==j) for i in range(4)) for j in range(4)]
assert norm({basis[0]:1})==1
for a,b,c,d in product(range(-2,3),repeat=4):
    K=((a,b,1,c),(b,d,-1,2),(1,-1,a,b),(c,2,b,d))
    coords=[{e:x for e,x in zip(basis,row)} for row in C]
    k = [[sum(C[r][i]*K[r][s]*C[s][j] for r in range(4) for s in range(4))
          for j in range(4)] for i in range(4)]
    uncentred=acc(*[scale(mul(coords[i],coords[j]),K[i][j]) for i in range(4) for j in range(4)])
    q=acc(uncentred,{zero:-sum(K[i][i] for i in range(4))})
    innov=acc(integrate(q,[0]),scale(integrate(q,[0,1,2]),-1))
    squares=acc(*[acc({tuple(2*x for x in basis[i]):k[i][i]},{zero:-k[i][i]}) for i in [1,2]])
    cross=scale(mul({basis[1]:1},{basis[2]:1}),2*k[1][2])
    linear=acc(*[scale(mul({basis[i]:1},{basis[3]:1}),2*k[i][3]) for i in [1,2]])
    assert innov==acc(squares,cross,linear)
    assert integrate(innov,[1,2])=={}
    # At eta=1/2, the soft linear slot has rate 1/4 and the soft
    # centred square has rate 1/2; the mixed quadratic has rate 5/4.
    slow=acc({tuple(2*x for x in basis[2]):k[2][2],zero:-k[2][2]},
             scale(mul({basis[2]:1},{basis[3]:1}),2*k[2][3]))
    assert norm(slow)==2*k[2][2]**2+4*k[2][3]**2
    assert norm(innov)>=norm(slow)
print("R167 independent flat Schur Gaussian audit: 625 exact affine Wick and slow-CDF fixtures PASS")
