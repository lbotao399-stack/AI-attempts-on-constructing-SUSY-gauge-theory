"""Both centered deletion formulas by integer complementary Pfaffians."""
from functools import lru_cache
from itertools import combinations
from random import Random

rng = Random(2401)
n = 8
indices = tuple(range(n))
subsets = [I for i in range(n+1) for I in combinations(indices,i)]
C = [(-1)**(i+i//2) for i in indices]  # nonzero at i^1


def skew():
    A = [[rng.randrange(-3,4) for j in indices] for i in indices]
    return [[A[i][j]-A[j][i] for j in indices] for i in indices]


def unshuffle(I):
    return (-1)**sum(i-j for j,i in enumerate(I))


def centered(M):
    @lru_cache(None)
    def pf(I):
        if not I:
            return 1
        return sum((-1)**(j-1)*M[I[0]][I[j]]*pf(I[1:j]+I[j+1:])
                   for j in range(1,len(I)))

    Z = {I:(-1)**(len(I)//2)*unshuffle(I)*pf(tuple(i for i in indices if i not in I))
         for I in subsets}
    # Strip the elementary contact exponential.
    for i in range(0,n,2):
        for I in subsets:
            if i in I and i+1 in I:
                Z[I] += C[i]*Z[tuple(j for j in I if j not in (i,i+1))]

    def evaluate(I):
        if len(set(I)) < len(I):
            return 0
        return Z[tuple(sorted(I))]*(-1)**sum(x>y for r,x in enumerate(I) for y in I[r+1:])
    return evaluate


def remove(I):
    for r,x in enumerate(I):
        yield (-1)**r,x,I[:r]+I[r+1:]


for nullity in (0,2,4,6,8):
    M,A = skew(),skew()
    for i in range(nullity):
        for j in indices:
            M[i][j] = M[j][i] = 0
    D,F = ([[ -C[i]*U[i^1][j] for j in indices] for i in indices] for U in (M,A))
    B = [[C[j]*F[i][j^1] for j in indices] for i in indices]
    H = [[C[j]*((i==(j^1))-D[i][j^1]) for j in indices] for i in indices]
    Z = {k:centered([[M[i][j]+k*A[i][j] for j in indices] for i in indices])
         for k in (-2,-1,0,1,2)}
    z = Z[0]
    assert (z(())==0) == (nullity!=0)
    for I in subsets:
        for i in indices:
            assert sum(D[i][j]*z((j,)+I) for j in indices) == sum(
                sign*H[i][j]*z(J) for sign,j,J in remove(I))
        # Compare the marked action with the derivative divided into
        # terms on the first factor, mixed terms and terms on the second.
        lhs = 8*(Z[1](I)-Z[-1](I))-(Z[2](I)-Z[-2](I))
        core = (sum(F[i][i] for i in indices)*z(I)
                -sum(A[i][j]*z((i,j)+I) for i in indices for j in indices))
        for cut in range(len(I)+1):
            P,W = I[:cut],I[cut:]
            rhs = core
            for s,i,U in remove(P):
                rhs -= 2*s*sum(F[i][j]*z((j,)+U+W) for j in indices)
                rhs += sum(s*t*B[j][i]*z(V+W) for t,j,V in remove(U))
                rhs += 2*(-1)**cut*sum(s*t*B[i][j]*z(U+V) for t,j,V in remove(W))
            for s,i,U in remove(W):
                rhs -= 2*s*sum(F[i][j]*z(P+(j,)+U) for j in indices)
                rhs += sum(s*t*B[j][i]*z(P+V) for t,j,V in remove(U))
            assert lhs == 6*rhs
print("Centered spin and split gauge deletions exact at all five nullities on 8 slots.")
