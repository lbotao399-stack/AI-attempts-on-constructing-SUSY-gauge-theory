# Independent check: SU(2) adjoint overlap, antiperiodic time, random links.
# (i) multiplicities of D*D eigenvalues in (0,1) divisible by 4; (ii) Re D^{-1}=1;
# (iii) Woodbury normal form A=(1+ixY)^{-1}; (iv) x||Y|| <= x/sigma_min(D).
import numpy as np, itertools, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
s = [np.array([[0,1],[1,0]],complex), np.array([[0,-1j],[1j,0]]), np.array([[1,0],[0,-1]],complex)]
I2 = np.eye(2); Z2 = np.zeros((2,2))
g = [np.block([[Z2, -1j*sk],[1j*sk, Z2]]) for sk in s] + [np.block([[Z2, I2],[I2, Z2]])]  # g1,g2,g3,g4 hermitian chiral
g = [g[3], g[0], g[1], g[2]]  # mu=0 temporal
g5 = np.diag([1,1,-1,-1]).astype(complex)
for a in range(4):
    for b in range(4):
        assert np.allclose(g[a]@g[b]+g[b]@g[a], 2*(a==b)*np.eye(4))
    assert np.allclose(g[a]@g5+g5@g[a], 0)
def su2(eps):
    v = rng.normal(size=4); v[1:] *= eps; v /= np.linalg.norm(v)
    return v[0]*I2 + 1j*(v[1]*s[0]+v[2]*s[1]+v[3]*s[2])
def adj(U):
    return np.array([[0.5*np.trace(s[a]@U@s[b]@U.conj().T).real for b in range(3)] for a in range(3)])
L = tuple(int(t) for t in (sys.argv[2].split(",") if len(sys.argv)>2 else "4,2,2,2".split(","))); V = int(np.prod(L)); sites = list(itertools.product(*[range(n) for n in L]))
idx = {x:i for i,x in enumerate(sites)}
def run(eps):
    links = {(x,mu): adj(su2(eps)) for x in sites for mu in range(4)}
    n = 12*V; DW = np.zeros((n,n), complex)
    blk = lambda i: slice(12*i, 12*i+12)
    for x in sites:
        i = idx[x]; DW[blk(i),blk(i)] += 4*np.eye(12) - 1*np.eye(12)  # 4r - m, m=1
        for mu in range(4):
            y = list(x); y[mu] += 1; bc = 1.0
            if y[mu] == L[mu]:
                y[mu] = 0; bc = -1.0 if mu == 0 else 1.0
            j = idx[tuple(y)]; R = links[(x,mu)]
            DW[blk(i),blk(j)] += -0.5*bc*np.kron(np.eye(4)-g[mu], R)
            DW[blk(j),blk(i)] += -0.5*bc*np.kron(np.eye(4)+g[mu], R.T)
    G5 = np.kron(g5, np.eye(3)); G5 = np.kron(np.eye(V), G5)
    H = G5@DW; H = (H+H.conj().T)/2
    e, W = np.linalg.eigh(H); sg = W@np.diag(np.sign(e))@W.conj().T
    D = 0.5*(np.eye(n) + G5@sg)
    v = np.sort(np.linalg.eigvalsh(D.conj().T@D))
    # cluster
    clusters = []; k = 0
    while k < n:
        m = k
        while m+1 < n and v[m+1]-v[k] < 1e-9: m += 1
        clusters.append((v[k], m-k+1)); k = m+1
    interior = [(val,mult) for val,mult in clusters if 1e-9 < val < 1-1e-9]
    bad = [c for c in interior if c[1] % 4]
    print(f"eps={eps}: min|e(H)|={np.abs(e).min():.3e}, dim={n}, interior clusters={len(interior)}, "
          f"mult set={sorted(set(m for _,m in interior))}, non-multiple-of-4={len(bad)}, "
          f"v_min={v[0]:.4e}, dim(v=1)={sum(m for val,m in clusters if val>1-1e-9)}")
    Di = np.linalg.inv(D)
    print(f"  ||Re D^-1 - 1|| = {np.linalg.norm((Di+Di.conj().T)/2-np.eye(n)):.2e}")
    # Q: random partial isometry commuting with chirality, QQ*=1, nc rows
    nc = 24
    Pp = np.where(np.diag(G5).real > 0)[0]; Pm = np.where(np.diag(G5).real < 0)[0]
    Q = np.zeros((nc, n), complex)
    for rows, cols in ((slice(0,nc//2), Pp), (slice(nc//2,nc), Pm)):
        X = rng.normal(size=(len(cols), nc//2)) + 1j*rng.normal(size=(len(cols), nc//2))
        q, _ = np.linalg.qr(X); Q[rows][:, :] = 0; Q[rows, cols] = q.conj().T
    assert np.allclose(Q@Q.conj().T, np.eye(nc))
    for c in (3, 9):
        al = 2/(c-1); x = al/(1+al)
        Lm = D + al*Q.conj().T@Q
        A = (1+al)*(np.eye(nc) - al*Q@np.linalg.inv(Lm)@Q.conj().T)
        Y = Q@((Di-Di.conj().T)/2j)@Q.conj().T
        An = np.linalg.inv(np.eye(nc) + 1j*x*Y)
        smin = np.linalg.svd(A, compute_uv=False).min()
        print(f"  c={c}: ||A-(1+ixY)^-1||={np.linalg.norm(A-An):.2e}, "
              f"smin(A)^-2-(1+x^2||Y||^2)={smin**-2-(1+x*x*np.linalg.norm(Y,2)**2):.2e}, "
              f"x||Y||={x*np.linalg.norm(Y,2):.4e} <= x/smin(D)={x/np.sqrt(v[0]):.4e}")
for eps in (0.3, 1.0, 3.0):
    run(eps)
