"""Check the finite-range link update on a thermal Wilson torus over F_769."""
import numpy as np


P = 769
ROOT = pow(11, 6, P)  # order 128
I = pow(ROOT, 32, P)
HALF = (P+1)//2
assert pow(ROOT, 64, P) == P-1 and I*I % P == P-1


def eye(size):
    return np.eye(size, dtype=np.int64)


def rotation(z, axis):
    c = (z + pow(z, -1, P))*HALF % P
    s = (z - pow(z, -1, P))*pow(2*I, -1, P) % P
    r = eye(3)
    i, j = (axis+1)%3, (axis+2)%3
    r[i,i] = r[j,j] = c
    r[i,j], r[j,i] = -s, s
    return r % P


def gamma_matrices():
    # The frozen physical_period/ward.cpp permutation and phase rows.
    perm = ((0,1,2,3), (3,2,1,0), (3,2,1,0), (2,3,0,1))
    phase = ((0,0,2,2), (1,1,3,3), (0,2,2,0), (1,3,3,1))
    result = []
    for order, power in zip(perm, phase):
        g = np.zeros((4,4), dtype=np.int64)
        for j, col in enumerate(order):
            g[j,col] = pow(I, power[j], P)
        result.append(g)
    return result


def wilson(z, axis, a):
    # Spin first, then the (time, space) sites, then the three adjoint colors.
    g = gamma_matrices()
    free_sites = 9
    space_color = 3*free_sites
    unit = eye(4*space_color)
    d = pow(3, -1, P)*2*a % P
    dirac = (4-d)*unit
    spatial = 3*eye(space_color)
    for mu in range(4):
        hop = np.zeros((space_color, space_color), dtype=np.int64)
        for site in range(free_sites):
            time, x = divmod(site,3)
            dest = 3*((time+1)%3)+x if mu == 0 else 3*time+(x+1)%3 if mu == 1 else site
            base = rotation(pow(ROOT, 1+(mu+3*site)%11, P), (site+2*mu)%3)
            if site == 0 and mu == axis:
                base = base @ rotation(z,2) % P
            seam = -1 if mu == 0 and time == 2 else 1
            hop[3*site:3*site+3,3*dest:3*dest+3] = seam*base
        if mu:
            spatial = (spatial-HALF*(hop+hop.T)) % P
        dirac = (dirac-HALF*(np.kron(eye(4)-g[mu],hop)+np.kron(eye(4)+g[mu],hop.T))) % P
    return dirac, np.kron(eye(4), spatial), np.kron(g[0] @ g[2] % P, eye(space_color))


def coefficients(k):
    # For k=2 the normalized squared sine ratio is (1-x/6).
    # For k=3 the fourth power in the shift is (1-2x/9)^4.
    from math import comb
    degree, slope = (2, -pow(6,-1,P)) if k == 2 else (4, -2*pow(9,-1,P))
    a = pow(k*k, -1, P)
    return [32*a*comb(degree,j)*pow(slope,j,P) % P for j in range(degree+1)]


def shifted(dirac, spatial, coeff):
    ident = eye(len(dirac))
    poly = coeff[-1]*ident
    for c in reversed(coeff[:-1]):
        poly = (spatial @ poly+c*ident) % P
    return (dirac+poly) % P


def pfaffian(matrix):
    a = matrix.copy() % P
    assert not np.any((a + a.T) % P)
    pf = 1
    for i in range(0, len(a), 2):
        choices = np.flatnonzero(a[i,i+1:])
        if not choices.size:
            return 0
        pivot = i+1+int(choices[0])
        if pivot != i+1:
            a[[pivot,i+1]] = a[[i+1,pivot]]
            a[:,[pivot,i+1]] = a[:,[i+1,pivot]]
            pf = -pf
        value = int(a[i,i+1])
        pf = pf*value % P
        u, v = a[i,i+2:], a[i+1,i+2:]
        a[i+2:,i+2:] = (a[i+2:,i+2:] +
                            pow(value,-1,P)*(np.outer(v,u)-np.outer(u,v))) % P
    return pf


def eliminate(matrix, rhs=None):
    a = matrix.copy() % P
    b = rhs.copy() % P if rhs is not None else None
    det = 1
    for j in range(len(a)):
        available = np.flatnonzero(a[j:,j])
        if not available.size:
            if b is not None:
                raise ValueError('singular reference')
            return 0
        r = j+int(available[0])
        if r != j:
            a[[j,r]] = a[[r,j]]
            if b is not None:
                b[[j,r]] = b[[r,j]]
            det = -det
        pivot = int(a[j,j])
        det = det*pivot % P
        inv = pow(pivot,-1,P)
        a[j] = a[j]*inv % P
        if b is not None:
            b[j] = b[j]*inv % P
        column = a[:,j].copy()
        column[j] = 0
        a = (a-column[:,None]*a[j]) % P
        if b is not None:
            b = (b-column[:,None]*b[j]) % P
    return b if b is not None else det


def check(axis, k):
    coeff = coefficients(k)
    a = pow(k*k,-1,P)
    base_dirac, base_spatial, charge = wilson(1,axis,a)
    base = shifted(base_dirac,base_spatial,coeff)
    # On this three-site spatial slice the whole slice is a valid common
    # superspace for the spatial update. Temporal updates use two endpoints.
    sites = (0,1,2) if axis == 1 else (0,3)
    rows = [27*spin+3*site+color for spin in range(4) for site in sites for color in range(3)]
    embed = eye(len(base))[:,rows]
    compressed = (embed.T @ eliminate(base, embed)) % P
    pf0 = pfaffian(charge @ base % P)
    assert pf0 and eliminate(charge @ base % P) == pf0**2 % P
    values = []
    for h in range(128):
        z = pow(ROOT,h,P)
        dirac, spatial, _ = wilson(z,axis,a)
        current = shifted(dirac,spatial,coeff)
        delta = (current-base) % P
        small = delta[np.ix_(rows,rows)]
        assert np.array_equal(embed @ small @ embed.T % P,delta)
        pf = pfaffian(charge @ current % P)
        assert pf*pf % P == pf0**2*eliminate(eye(len(rows)) + small @ compressed) % P
        values.append(pf)
    assert len(set(values)) > 1
    support = []
    for j in range(-63,65):
        component = sum(v*pow(ROOT,(-j*h)%128,P) for h,v in enumerate(values)) % P
        if component:
            support.append(j)
    cutoff = 4*(len(coeff)-1) if axis == 1 else 2
    assert min(support) == -cutoff and max(support) == cutoff
    print('axis',axis,'k',k,'compressed dimension',len(rows),'observed Fourier range',min(support),max(support))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    for axis in (0,1):
        for k in (2,3):
            check(axis, k)
