"""Check of the clause `null` of IsLatticeLimit. Usage: python3 check_free_rank.py [W], W = twice the
largest dimension, 6 <= W <= 12, default 10. W = 12 takes some minutes. Needs numpy.

Ranks of the gauge invariant words of Fields.lean, evaluated literally as Smooth.value does:
nonlinear covariant derivative and nonlinear curvature at the origin, arithmetic modulo a prime.
  all  = random polynomial fields (no gauge condition, no equation): dim of the labels of weight w
  free = random polynomial fields that satisfy Smooth.Free: labels minus freeNull
"""
import itertools, sys
import numpy as np
P = 1048573
I = next(pow(g, (P-1)//4, P) for g in range(2, 50) if pow(g, (P-1)//2, P) == P-1)
rng = np.random.default_rng(1)
DEG = 3
MON = [m for d in range(DEG+1) for m in itertools.product(range(d+1), repeat=4) if sum(m) == d]
IX = {m: i for i, m in enumerate(MON)}
NM = len(MON)
MUL = [(i, j, IX[tuple(a+b for a, b in zip(m, n))]) for i, m in enumerate(MON) for j, n in enumerate(MON)
       if sum(m)+sum(n) <= DEG]
MUL_BY = {}
for i, j, k in MUL: MUL_BY.setdefault(i, []).append((j, k))
GAM = np.array([
 [[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
 [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
 [[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
 [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]], dtype=np.int64) % P

def d(mu, f):                      # f: (..., NM)
    r = np.zeros_like(f)
    for i, m in enumerate(MON):
        if m[mu]:
            n = list(m); n[mu] -= 1
            r[..., IX[tuple(n)]] = f[..., i]*m[mu] % P
    return r
def mul(f, g):
    r = np.zeros(np.broadcast(f, g).shape, dtype=np.int64)
    for i, l in MUL_BY.items():
        js = [x[0] for x in l]; ks = [x[1] for x in l]
        r[..., ks] = (r[..., ks] + f[..., i:i+1]*g[..., js]) % P
    return r
def cross(v, w):                   # (..., 3, NM)
    c = lambda a, b: (mul(v[..., a, :], w[..., b, :]) - mul(v[..., b, :], w[..., a, :])) % P
    return np.stack([c(1,2), c(2,0), c(0,1)], axis=-2)
def curvature(A, r, s, lin=False):
    x = (d(r, A[:, s]) - d(s, A[:, r])) % P
    return x if lin else (x + cross(A[:, r], A[:, s])) % P
def cov(A, mu, v, lin=False):
    x = d(mu, v)
    if lin: return x
    a = A[:, mu]
    while a.ndim < v.ndim: a = a[:, None]
    return (x + cross(np.broadcast_to(a, v.shape), v)) % P

def rref(M):
    M = M.copy() % P; r = 0; piv = []
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r+nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        M[r] = M[r]*pow(int(M[r, c]), -1, P) % P
        o = np.nonzero(M[:, c])[0]; o = o[o != r]
        M[o] = (M[o] - M[o, c][:, None]*M[r]) % P
        piv.append(c); r += 1
        if r == M.shape[0]: break
    return M[:r], piv
def rank(M):
    M = M.copy() % P; r = 0
    if M.shape[0] > M.shape[1]: M = M.T.copy()
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r+nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        M[r, c:] = M[r, c:]*pow(int(M[r, c]), -1, P) % P
        o = r+1+np.nonzero(M[r+1:, c])[0]
        M[o, c:] = (M[o, c:] - M[o, c][:, None]*M[r, c:]) % P
        r += 1
        if r == M.shape[0]: break
    return r
def null(M):
    R, piv = rref(M); n = M.shape[1]; fr = [c for c in range(n) if c not in set(piv)]
    N = np.zeros((len(fr), n), dtype=np.int64)
    for a, c in enumerate(fr):
        N[a, c] = 1; N[a, piv] = (-R[:, c]) % P
    return N
def xmul(mu, f):
    r = np.zeros_like(f)
    for i, m in enumerate(MON):
        if sum(m) < DEG:
            n = list(m); n[mu] += 1; r[..., IX[tuple(n)]] = f[..., i]
        elif True:
            pass
    return r
def solutions(comp, eqs):          # comp*NM unknowns; eqs maps (B,comp,NM) -> list of (B,NM)
    E = np.eye(comp*NM, dtype=np.int64).reshape(-1, comp, NM)
    M = np.concatenate([e.reshape(comp*NM, -1) for e in eqs(E)], axis=1) % P
    return null(M.T).reshape(-1, comp, NM)
def radial(E):                     # full x.A including top degree
    out = np.zeros((E.shape[0], 4, 1)); 
    tot = {}
    for mu in range(4):
        for i, m in enumerate(MON):
            n = list(m); n[mu] += 1; tot.setdefault(tuple(n), []).append((mu, i))
    return np.stack([sum(E[:, mu, i] for mu, i in l) for l in tot.values()], axis=1)
def maxwell(E):
    return [sum(d(m, (d(m, E[:, n]) - d(n, E[:, m])) % P) for m in range(4)) % P for n in range(4)]
def dirac(E):
    return [sum(int(GAM[m, a, b])*d(m, E[:, b]) % P for m in range(4) for b in range(4)) % P for a in range(4)]
SA = solutions(4, lambda E: [radial(E)] + maxwell(E))
SX = solutions(4, dirac)
def fields(S, k, free):
    if not free:
        return rng.integers(0, P, (S, 4, 3, NM)), rng.integers(0, P, (S, k, 4, 3, NM))
    comb = lambda B, sh: (lambda c: np.moveaxis(sum((c[..., j, None, None]*B[j]) % P for j in range(len(B))) % P, -2, -3))(rng.integers(0, P, sh+(len(B),)))
    return comb(SA, (S, 3)), comb(SX, (S, k, 3))

def letters(S, k, free, nf, nx, lin):
    A, X = fields(S, k, free)
    F = {0: {}}; 
    for r, s in itertools.combinations(range(4), 2): F[0][((), r, s)] = curvature(A, r, s, lin)
    for l in range(nf): F[l+1] = {((m,)+q[0],)+q[1:]: cov(A, m, v, lin) for q, v in F[l].items() for m in range(4)}
    G = {0: {((), a): X[:, :, a] for a in range(4)}}
    for l in range(nx): G[l+1] = {((m,)+q[0], q[1]): cov(A, m, v, lin) for q, v in G[l].items() for m in range(4)}
    # values at 0: F (S, words, 3), G (S, words, modes, 3)
    f = [np.stack([v[..., 0] for v in F[l].values()], 1) for l in F]
    g = [np.stack([v[..., 0] for v in G[l].values()], 1) for l in G]
    return f, g
def cr(a, b): return np.stack([(a[...,1]*b[...,2]-a[...,2]*b[...,1])%P, (a[...,2]*b[...,0]-a[...,0]*b[...,2])%P, (a[...,0]*b[...,1]-a[...,1]*b[...,0])%P], -1)
def dot(a, b): return sum(a[..., c]*b[..., c] % P for c in range(3)) % P
def perms(k):
    for p in itertools.permutations(range(k)):
        s = 1
        for i in range(k):
            for j in range(i): s *= (1 if p[j] < p[i] else -1)
        yield s, p
def columns(w2, k, f, g):
    """all invariant words of weight w2/2 with k gluinos, coefficient of theta_1..theta_k"""
    cols = []
    rem = w2-3*k
    for n in range(0, rem//4+1):
        e = (rem-4*n)
        if e < 0 or e % 2: continue
        e //= 2; m = n+k
        if m < 2: continue
        for fs in (x for x in itertools.combinations_with_replacement(range(e+1), n)):
            for gs in itertools.combinations_with_replacement(range(e+1), k):
                if sum(fs)+sum(gs) != e: continue
                tot = 0
                for sg, p in perms(k):
                    L = [f[r] for r in fs] + [g[l][:, :, p[j]] for j, l in enumerate(gs)]
                    if m == 2: v = [dot(L[0][:, :, None], L[1][:, None])]
                    elif m == 3: v = [dot(cr(L[0][:, :, None], L[1][:, None])[:, :, :, None], L[2][:, None, None])]
                    elif m == 4:
                        a, b, c, q = L[0][:, :, None, None, None], L[1][:, None, :, None, None], L[2][:, None, None, :, None], L[3][:, None, None, None, :]
                        v = [dot(a, b)*dot(c, q) % P, dot(a, c)*dot(b, q) % P, dot(a, q)*dot(b, c) % P]
                    else: raise ValueError
                    tot = tot + sg*np.concatenate([x.reshape(x.shape[0], -1) for x in v], 1)
                cols.append(tot % P)
    return np.concatenate(cols, 1) if cols else None
def count(w2, free, lin=False):
    res = 0; parts = []
    for k in range(w2 % 2, w2//3+1, 2):
        need = {12: {0: 700, 2: 1750, 4: 160}, 11: {1: 1100, 3: 500}}.get(w2, {}).get(k, 520)
        nf = max(0, (w2-3*k-4)//2 - (0 if k else 2)); nx = 0 if k == 0 else max(0, (w2-3*k)//2 if k > 1 else (w2-3-4)//2)
        f, g = letters(need, k, free, max(nf, 0), nx, lin)
        M = columns(w2, k, f, g)
        if M is None: continue
        r = rank(M); parts.append((k, r, M.shape)); res += r
        if r >= need: print("  too few samples", w2, k)
    return res, parts
def example():
    """The example of the first upstream review, in exact arithmetic: a commutator label at a free solution."""
    from fractions import Fraction as Q
    # polynomials: dict monomial->Q ; vectors: list of 3
    def add(a,b,s=1):
        r=dict(a)
        for m,c in b.items():
            r[m]=r.get(m,0)+s*c
            if r[m]==0: del r[m]
        return r
    def mul(a,b):
        r={}
        for m,c in a.items():
            for n,e in b.items():
                k=tuple(x+y for x,y in zip(m,n)); r[k]=r.get(k,0)+c*e
        return {k:v for k,v in r.items() if v}
    def d(mu,a):
        r={}
        for m,c in a.items():
            if m[mu]: n=list(m); n[mu]-=1; r[tuple(n)]=c*m[mu]
        return r
    def vadd(v,w,s=1): return [add(a,b,s) for a,b in zip(v,w)]
    def cross(v,w): return [add(mul(v[i],w[j]),mul(v[j],w[i]),-1) for i,j in ((1,2),(2,0),(0,1))]
    def x(mu): return {tuple(int(i==mu) for i in range(4)):Q(1)}
    def sc(c,a): return {m:c*v for m,v in a.items()}
    Z={}
    A=[[sc(Q(-1,2),x(1)),sc(Q(-1,2),x(2)),Z],[sc(Q(1,2),x(0)),Z,Z],[Z,sc(Q(1,2),x(0)),Z],[Z,Z,Z]]
    D=lambda mu,v: vadd([d(mu,a) for a in v],cross(A[mu],v))
    F=lambda r,s: vadd(vadd([d(r,a) for a in A[s]],[d(s,a) for a in A[r]],-1),cross(A[r],A[s]))
    at0=lambda v:[a.get((0,0,0,0),0) for a in v]
    rad=[Z,Z,Z]
    for m in range(4): rad=vadd(rad,[mul(x(m),a) for a in A[m]])
    print("x.A =",rad)
    for n in range(4):
        e=[Z,Z,Z]
        for m in range(4): e=vadd(e,[d(m,add(d(m,A[n][a]),d(n,A[m][a]),-1)) for a in range(3)])
        print("Maxwell",n,e)
    com=vadd(D(0,D(1,F(0,2))),D(1,D(0,F(0,2))),-1)
    b=cross(F(0,1),F(0,2))
    print("F01(0),F02(0) =",at0(F(0,1)),at0(F(0,2)))
    print("[D0,D1]F02 (0) =",at0(com),"  F01 x F02 (0) =",at0(b),"  identical as polynomials:",com==b)
    print("square of the commutator:",sum(c*c for c in at0(com)))
if __name__ == "__main__":
    example()
    print("jets of solutions:", len(SA), len(SX), "expected", sum(2*(r+1)*(r+3) for r in range(DEG)), sum(2*(l+1)*(l+2) for l in range(DEG+1)))
    T = {6: (6, 6), 7: (24, 24), 8: (85, 69), 9: (196, 156), 10: (460, 318), 11: (960, 636), 12: (2065, 1253)}
    for w2 in range(6, int(sys.argv[1])+1 if len(sys.argv) > 1 else 11):
        a, pa = count(w2, False); b, pb = count(w2, True); c, _ = count(w2, True, True)
        print(f"weight {w2/2}: labels {a}, on free solutions {b}, null {a-b}; with plain derivatives on free solutions {c}; Table 1: {T[w2]}",
              "OK" if (a, b) == T[w2] else "DIFFERENT", pa, pb, flush=True)
