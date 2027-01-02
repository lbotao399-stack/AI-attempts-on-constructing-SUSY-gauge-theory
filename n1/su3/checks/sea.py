"""Finite regression for the polarized identity and sharp cuts on the octet."""
import numpy as np
from finite import C, G, N, eye, close, operator, pfaffian, sites, su3, rng
from functools import lru_cache

I = eye(N)
Ci = -C


def test(D, singular):
    def star(X):
        return X.conj().T

    H = star(D) @ D
    eig, U = np.linalg.eigh(H)
    assert np.sum(eig < 1e-11) == (16 if singular else 0)
    # Independent complex chiral coefficients need not commute with D.
    diag = np.where(G.diagonal() > 0, .019 + .013j, .031 - .007j)
    S = np.diag(np.sqrt(1 - diag))
    DA = I - S @ (I - D) @ S
    B = D + (I - D) * diag[None, :]
    close((C @ DA).T, -C @ DA)
    close(pfaffian(C @ DA)**2 / np.linalg.eigvals(B).prod(), 1., 1e-9)
    close(np.linalg.inv(DA), I + S @ np.linalg.solve(B, I - D) @ S)

    m = .023
    Dm = D + m * (I - D)
    K = (I - D) @ np.linalg.inv(Dm)
    close((K + star(K))/2, m * K @ star(K))
    close(np.linalg.inv(Dm), I + (1-m)*K)
    d2 = m*m + (1-m*m)*eig
    close(np.log(pfaffian(C @ Dm)), np.log(d2).sum()/4, 1e-9)
    # Four ordinary pairs with repetitions of the underlying orientation.
    rows = (rng.normal(size=(10,N)) + 1j*rng.normal(size=(10,N))) / N**.5
    F = rows[:2]
    V = rows[2:]
    X = np.vstack((F @ Dm, V))
    all_pairs = X @ np.linalg.solve(C @ Dm, X.T)
    all_pairs[:2,:2] -= F @ Dm @ Ci @ F.T
    noise = np.kron(np.minimum.outer([.2,.7,.1,.5],[.2,.7,.1,.5]),
                    np.array([[0.,1.],[-1.,0.]]))
    all_pairs[2:,2:] += noise
    base = np.zeros_like(all_pairs)
    base[:2,2:] = F @ Ci @ V.T
    base[2:,:2] = -base[:2,2:].T
    base[2:,2:] = noise
    # Squared singular heights, grouped only within eigensolver tolerance.
    groups = np.split(np.arange(N), 1 + np.where(np.diff(eig) > 1e-11)[0])
    terms = []
    price = np.zeros((8,8))
    A, B = V @ U, star(U) @ K @ Ci @ V.T
    raw = star(U) @ Ci @ V.T
    for J in groups:
        price += abs(A[:,J] @ B[J,:])
        part = np.zeros_like(all_pairs)
        part[2:,2:] = A[:,J] @ ((1-m)*B[J,:] + raw[J,:])
        terms.append(part)
    close(sum(terms) + base, all_pairs, 2e-9)
    bound = np.outer(np.linalg.norm(V @ K,axis=1),np.linalg.norm(V,axis=1))
    assert np.max(price - bound) < 1e-9
    for height in [.012,.05,.9,1.01]:
        high = sum((t for J,t in zip(groups,terms) if d2[J[0]] >= height**2),
                   np.zeros_like(base))
        # Exterior high matching expansion against the full uncut complement.
        @lru_cache(None)
        def minor(idx):
            return pfaffian(all_pairs[np.ix_(idx,idx)])

        def expand(frozen, movable):
            if len(movable) < 2:
                return minor(frozen + movable)
            x, *tail = movable
            total = expand(frozen + (x,),tuple(tail))
            for j,y in enumerate(tail):
                total -= (-1)**j * high[x,y] * expand(
                    frozen,tuple(tail[:j]+tail[j+1:]))
            return total

        close(expand((0,1),tuple(range(2,10))), pfaffian(all_pairs - high), 1e-9)
    return len(groups)


flat = {(x,i): np.diag([-1,-1,1]) if x[i] else eye(3)
        for x in sites for i in range(4)}
counts = [test(operator(flat),True),
          test(operator({k:su3(.00012) for k in flat}),False)]
print(f"OK | polarized masses, 512 slots, {counts} height groups, 4 cuts, full spectator Pfaffians")
