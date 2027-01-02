"""Exact finite-degree recurrence replay, not a physical hit estimate."""
from fractions import Fraction as Q
from itertools import product


def run(L, N):
    a = Q(1,L**N)
    q = Q(1,L*L)
    p = Q(5,2)
    # Example uniform constants in the named triangular recurrence.
    C = Q(1)
    H = [Q(0),a,Q(0),Q(0)]
    U = [Q(1,1000),Q(0),Q(0),Q(0)]
    W = [Q(1),Q(0),Q(0),Q(0)]
    totals = [Q(0)]*4
    # Explicit inductions in normalized units: n_k carries H_k upper
    # constants, u_k/w_k carry U_k/W_k upper constants.
    n = [Q(0),Q(1),Q(0),Q(0)]
    n[2] = p*n[1]**2 / (L**2-C*L)
    n[3] = p*(2*n[2]*n[1]+n[1]**3) / (L**3-C*L)
    u = [Q(1,1000),Q(0),Q(0),Q(0)]
    w = [Q(1),Q(0),Q(0),Q(0)]
    for k in range(1,4):
        den = Q(L)**(k-2)-q
        u[k] = p*(sum(u[l]*n[k-l] for l in range(k))
                 + sum(u[l]*u[k-l] for l in range(1,k)))/den
        # Positive-degree proper face factors have strictly lower degree.
        w[k] = p*(sum(w[l]*n[k-l] for l in range(k))
                 +sum(w[l]*u[k-l] for l in range(1,k))
                 + w[0]*u[k])/den
    for r in range(N+1):
        for k in range(1,4):
            assert H[k] <= n[k]*a**k*L**(k*r)
            assert U[k] <= u[k]*a**k*Q(L)**((k-2)*r)
            assert W[k] <= w[k]*a**k*Q(L)**((k-2)*r)
        totals[1] += W[1]
        totals[3] += W[3]
        if r==N:
            break
        # Every term includes an H or a proper lower-degree U factor.
        HH = [Q(0), a*L**(r+1),
              C*L*H[2]+p*H[1]**2,
              C*L*H[3]+p*(2*H[2]*H[1]+H[1]**3)]
        UU = [q*U[0]] + [q*U[k]+p*(
                    sum(U[l]*H[k-l] for l in range(k))+
                    sum(U[l]*U[k-l] for l in range(1,k))) for k in range(1,4)]
        WW = [q*W[0]] + [q*W[k]+p*(
                    sum(W[l]*H[k-l] for l in range(k))+
                    sum(W[l]*U[k-l] for l in range(k))) for k in range(1,4)]
        H,U,W=HH,UU,WW
    assert totals[1] <= w[1]*a/(1-Q(1,L))
    assert totals[3] <= w[3]*a**3*(L**(N+1)-1)/(L-1)
    return N+1

print(f"PASS: {sum(run(L,N) for L,N in product((3,9,27),(1,4,9,20)))} exact stages of the fixed-degree triangular recurrence")
