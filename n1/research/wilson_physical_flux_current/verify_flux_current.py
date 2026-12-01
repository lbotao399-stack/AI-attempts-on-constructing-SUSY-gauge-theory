"""Original-time Wilson flux, holonomy kernel, and spin-summed gluino checks."""
from collections import Counter
from itertools import product

import mpmath as mp
import numpy as np
import sympy as sp


def transfer_replay():
    rng = np.random.default_rng(103)
    def matrix(n):
        return rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    def positive_power(eig, vec, p):
        return (vec*eig**p) @ vec.conj().T
    for n in (3, 4, 5, 8):
        for _ in range(4):
            b = matrix(7)
            t = b @ b.conj().T + np.eye(7)
            t /= np.linalg.norm(t, 2)
            eig, vec = np.linalg.eigh(t)
            rho = positive_power(eig, vec, n)
            rho /= np.trace(rho)
            d = matrix(7)
            d -= d.conj().T.copy()
            c = np.diag([1, 0, 1, 0, 1, 0, 0])
            # A coherent row commutes with the link derivative; use a separate factor.
            row = np.kron(np.array([[0, 1], [0, 0]]), np.eye(7))
            dg = np.kron(np.eye(2), d)
            bt = matrix(14)
            trf = bt @ bt.conj().T + np.eye(14)
            source = dg@row@trf+row@trf@dg
            assert np.allclose(source, 2*row@dg@trf-row@(dg@trf-trf@dg))
            creation = dg@trf@row.conj().T+trf@row.conj().T@dg
            assert np.allclose(creation, 2*trf@dg@row.conj().T+(dg@trf-trf@dg)@row.conj().T)
            tn1 = positive_power(eig, vec, n-1)
            a = np.trace(tn1@d.conj().T@t@d)
            delta = np.trace(tn1@t@d.conj().T@d)
            comm = d@t-t@d
            assert abs(a-delta-np.trace(tn1@(d@comm-comm@d))/2) < 2e-10
            q = np.trace(c@rho).real
            z = sum(eig**n)
            assert q**n <= np.trace(np.linalg.matrix_power(c@t@c, n)).real/z+1e-12
    print("Both coherent transfer orderings, virial double commutator and time replication")


def wilson_weights():
    mp.mp.dps = 65
    for beta in (4, 8, 12):
        weights = [2*(l+1)**2*mp.exp(-beta)*mp.besseli(l+1, beta)/beta
                   for l in range(15*beta+1)]
        assert abs(sum(weights)-1) < mp.mpf("1e-54")
        t = mp.mpf("0.19")
        induced = sum(w*mp.sinh((l+1)*t)/((l+1)*mp.sinh(t)) for l,w in enumerate(weights))
        assert abs(induced-mp.exp(beta*(mp.cosh(t)-1))) < mp.mpf("1e-48")
        for cutoff in (4, 8, 12):
            prob = sum(weights[cutoff:])
            s = mp.asinh(mp.mpf(cutoff)/(2*beta))
            assert prob <= 4*mp.exp(beta*(mp.cosh(s)-1)-cutoff*s/2)
        for angle in (mp.mpf(".31"), mp.mpf("1.9"), mp.mpf("2.81")):
            # Half-Pauli generator on a Cartan rotation acts as half the angle derivative.
            deriv = []
            for l, w in enumerate(weights):
                dchi = ((l+1)*mp.cos((l+1)*angle)/mp.sin(angle)
                        - mp.sin((l+1)*angle)*mp.cos(angle)/mp.sin(angle)**2)
                deriv.append(w*dchi/(2*(l+1)))
            actual = -beta*mp.sin(angle)*mp.exp(-beta*(1-mp.cos(angle)))/2
            assert abs(sum(deriv)-actual) < mp.mpf("1e-53")
            wbeta = mp.exp(-beta*(1-mp.cos(angle)))
            local_error = abs(2*(sum(deriv[:12*beta+1])-actual)/(beta*wbeta))
            assert local_error < mp.mpf("1e-40")
    print("Cartan weight generating function, tail bound, and local truncated clover")


def angular_matrices(label):
    j = label/2
    up = np.zeros((label+1, label+1), complex)
    for i in range(label):
        z = -j+i
        up[i+1, i] = np.sqrt((j-z)*(j+z+1))
    return [(up+up.T)/2, (up-up.T)/(2j), np.diag(np.arange(label+1)-j)]


def coupled_flux():
    for l,k in product(range(6), repeat=2):
        x, y = angular_matrices(l), angular_matrices(k)
        flux = [np.kron(xr,np.eye(k+1))-np.kron(np.eye(l+1),yr) for xr,yr in zip(x,y)]
        spectrum = np.linalg.eigvalsh(sum(a@a for a in flux))
        expected = []
        for spin2 in range(abs(l-k), l+k+1, 2):
            d = (2*l*(l+2)+2*k*(k+2)-spin2*(spin2+2))/4
            expected.extend([d]*(spin2+1))
        assert np.max(np.abs(spectrum-np.sort(expected))) < 1e-12
    print("All coupled two-link Casimirs for 36 spin pairs with exact multiplicities")


def spin_car():
    # Verify CAR symbolically after normal ordering: bilinear coefficient is
    # the uncontracted commutator, and the scalar contraction is the Pauli Gram.
    sigma = [sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-sp.I],[sp.I,0]]), sp.diag(1,-1)]
    for i,k in product(range(3), repeat=2):
        assert sp.trace(sigma[i]*sigma[k].H) == 2*int(i==k)
    # A non-Abelian finite test of all three planes with two fermion spin modes.
    # Color-triplet CAR are represented on six modes. Use a spectator spin-1/2
    # for the selected plane, leaving the other generators scalar and commuting.
    masks = np.arange(64)
    ann = []
    for mode in range(6):
        c = np.zeros((64,64))
        for j in masks[(masks & (1<<mode)) != 0]:
            c[j^(1<<mode),j] = (-1)**int(int(j & ((1<<mode)-1)).bit_count())
        ann.append(c)
    pauli = [np.array(s,complex) for s in sigma]
    for active in range(3):
        E = [[pauli[r]/2 if i==active else ((i+1)*(r+2)/7)*np.eye(2)
              for r in range(3)] for i in range(3)]
        base = 2*np.kron(np.eye(64),sum(er@er for ei in E for er in ei))
        correction = np.zeros_like(base, dtype=complex)
        lhs = np.zeros_like(correction)
        for alpha in range(2):
            op = sum(pauli[i][alpha,nu]*np.kron(ann[3*nu+r],E[i][r])
                     for i,nu,r in product(range(3),range(2),range(3)))
            lhs += op@op.conj().T+op.conj().T@op
            for r,t,nu,mu in product(range(3),range(3),range(2),range(2)):
                coef = pauli[active][alpha,mu].conjugate()*pauli[active][alpha,nu]
                er,et = E[active][r],E[active][t]
                correction += coef*np.kron(ann[3*mu+t].T@ann[3*nu+r], et@er-er@et)
        assert np.max(np.abs(lhs-base-correction)) < 3e-13
    print("Spin-summed kinetic anticommutator on all six coherent modes and three planes")


def finite_compression():
    rng = np.random.default_rng(44)
    p = np.diag([1, 1, 1, 0, 0, 0])
    q = np.eye(6)-p
    v = rng.normal(size=(6,6))
    b = np.eye(6)+v@v.T
    k = np.diag([1., .7, .3, .08, .02, .002])
    t = k@b@k
    t /= np.linalg.norm(t,2)
    low = p@t@p
    def power(a, r):
        eig, vec = np.linalg.eigh(a)
        return (vec*np.maximum(0,eig)**r)@vec.T
    def norm(a, r):
        sv = np.linalg.svd(a,compute_uv=False)
        return np.linalg.norm(sv,ord=r)
    for n in (3, 4, 9):
        tn = power(t,n)
        zn = np.trace(tn)
        ln = power(low,n)
        zl = np.trace(ln)
        eps = np.trace(q@tn)/zn
        assert (1-eps)**n <= zl/zn+2e-14 <= 1+3e-14
        assert norm(tn/zn-ln/zl,1) <= 2*np.sqrt(n*eps)+1e-12
        assert norm(q@t,n) <= (eps*zn)**(1/n)+1e-12
        assert norm(q@power(t,.5),2*n) <= (eps*zn)**(1/(2*n))+1e-12
        delta = np.linalg.norm(t-low/np.linalg.norm(low,2),2)
        def resolvent(a):
            eig, vec = np.linalg.eigh(a/np.linalg.norm(a,2))
            keep = eig > 0
            return (vec[:,keep]/(1-n*np.log(eig[keep])))@vec[:,keep].T
        assert np.linalg.norm(resolvent(t)-resolvent(low),2) <= (
            1/(n*abs(np.log(delta)))+(1+n)*np.sqrt(delta))
        for s in (.21, .6, 1., 3.7):
            diff = np.linalg.norm(power(t,s)-power(low/np.linalg.norm(low,2),s),2)
            assert diff <= (delta**s if s<=1 else np.ceil(s)*np.sqrt(delta))+1e-12
    print("Noncommuting projected thermal traces, states, Schatten bounds and vacuum-subtracted resolvents")


def haar_entries():
    # Relative Taylor loss for the Wilson scalar and normalized SU(2) Haar moments.
    beta = mp.mpf(5)
    d = 64
    def moment(exponents):
        if any(e%2 for e in exponents):
            return sp.Integer(0)
        r = [e//2 for e in exponents]
        return (sp.prod(sp.factorial(2*a)/(4**a*sp.factorial(a)) for a in r)
                / sp.factorial(1+sum(r)))
    assert moment([2,0,0,0]) == sp.Rational(1,4)
    assert moment([2,2,0,0]) == sp.Rational(1,24)
    assert moment([1,1,0,0]) == 0
    # After integrating the other three independent links a single plaquette
    # is Haar; compare the finite polynomial expectation to the Bessel multiplier.
    integrated = mp.mpf(0)
    for n in range(d+1):
        raw = sum(sp.binomial(n,j)*moment([j,0,0,0]) for j in range(n+1))
        integrated += beta**n * int(raw.p) / (mp.factorial(n)*int(raw.q))
    integrated *= mp.exp(-2*beta)
    lam0 = 2*mp.exp(-beta)*mp.besseli(1,beta)/beta
    assert 0 < (lam0-integrated)/lam0 < (2*mp.e*beta/(d+1))**(d+1)
    print("Finite polynomial Wilson plaquette from exact quaternion Haar moments")


def thermal_sandwich():
    rng = np.random.default_rng(101)
    energy = np.array([0., .1, .8, 2., 9.])
    gap = energy[:,None]-energy[None,:]
    delta = .6
    eig = np.exp(-energy)
    z = sum(eig)
    B = rng.normal(size=(5,5))+1j*rng.normal(size=(5,5))
    B /= np.linalg.norm(B,2)
    X = rng.normal(size=(5,5))+1j*rng.normal(size=(5,5))
    smoothed = np.exp(-delta**2*gap**2/2)*B
    stationary = (eig[:,None]*eig[None,:])**.5*X
    norm = np.linalg.svd(stationary,compute_uv=False).sum()
    for s in np.linspace(0,1,9):
        sandwich = eig[:,None]**(1-s)*X*eig[None,:]**s
        translated = np.exp((s-.5)*gap)*smoothed
        assert np.linalg.norm(translated,2) <= np.exp((s-.5)**2/(2*delta**2))+1e-13
        assert abs(np.trace(sandwich@smoothed)) <= norm*np.exp((s-.5)**2/(2*delta**2))+1e-13
        m = min(s,1-s)
        shorter = (eig[:,None]*eig[None,:])**(m/2)*X
        assert np.linalg.norm(eig[:,None]**(s/2)*eig[None,:]**((1-s)/2)*X)/np.sqrt(z) <= (
            np.linalg.svd(shorter,compute_uv=False).sum()/np.sqrt(z)+1e-13)
    print("Gaussian energy-transfer tests and shorter-period thermal sandwich bounds")



def rectangular_residue():
    """Compare the full four-momentum determinant with the reduced thermal product."""
    n = 8
    grid = 2*np.pi*np.indices((n, n, n))/n
    w = (1-np.cos(grid)).sum(axis=0)
    sin2 = (np.sin(grid)**2).sum(axis=0)
    eg = 2*np.arcsinh(np.sqrt(w/2))
    nonzero = w > 0
    for mass in (0., -1/3000):
        b = 1+mass+w
        ef = 2*np.arcsinh(np.sqrt(((mass+w)**2+sin2)/(4*b)))
        direct, rows = {}, {}
        for mtime in (3, 4, 6, 8, 10):
            volume = n**3*mtime
            log_det = 0.
            log_pf = 0.
            for j in range(mtime):
                boson = 2*(w+1-np.cos(2*np.pi*j/mtime))
                log_det += np.log(boson[nonzero] if j == 0 else boson).sum()
                angle = np.pi*(2*j+1)/mtime
                wilson = (b-np.cos(angle))**2+sin2+np.sin(angle)**2
                log_pf += 3*np.log(wilson).sum()
            # Remove only terms linear in the time period, common to all ratios.
            direct[mtime] = 1.5*np.log(volume)-3*log_det+log_pf-np.log(2*np.pi)/2
            rows[mtime] = (4.5*np.log(n/mtime)-np.log(2*np.pi)/2
                           +6*np.log1p(np.exp(-mtime*ef)).sum()
                           -6*np.log(-np.expm1(-mtime*eg[nonzero])).sum())
        for short in (3, 4):
            r = n/short
            assert abs(r*direct[short]-direct[n]-(r*rows[short]-rows[n])) < 2e-9
        shape = (direct[6]+direct[10])/2-direct[8]
        assert 0 < shape and abs(shape-((rows[6]+rows[10])/2-rows[8])) < 2e-9

    # A proved shell bound encloses the rest of the massless midpoint product.
    iv = mp.iv
    iv.dps = 36
    radius = 11
    multiplicities = Counter(sum(t*t for t in point)
                             for point in product(range(-radius, radius+1), repeat=3))
    value = iv.log(512*64/iv.sqrt(2*iv.pi))
    green_sum = iv.mpf(0)
    for square, count in multiplicities.items():
        if square:
            angle = iv.pi*iv.sqrt(square)
            x = iv.exp(-angle)
            value += 6*count*(iv.log(1+2*x/(1+x*x))+iv.log((1+x)/(1-x)))
            green_sum += count*4*angle*x/(1-x*x)
    first = radius+1
    tail = 38*(24*first**2+2)*iv.exp(-iv.pi*first)
    assert 1294154335 < iv.exp(value) and iv.exp(value+tail) < 1294154336
    green_tail = 28*first*(24*first**2+2)*iv.exp(-iv.pi*first)
    assert iv.mpf('68.006538588') < 1+6*((2+green_sum)/3)**2
    assert 1+6*((2+green_sum+green_tail)/3)**2 < iv.mpf('68.006538590')
    print("Rectangular determinants, unequal-period curvature and ordered midpoint coefficient in (1294154335, 1294154336)")


def local_flux_measurement():
    rng = np.random.default_rng(10317)
    v = rng.normal(size=(6, 6)) + 1j*rng.normal(size=(6, 6))
    rho = v@v.conj().T
    rho /= np.trace(rho)
    eig, vec = np.linalg.eigh(rho)
    def power(u):
        return (vec*eig**u)@vec.conj().T
    weights = np.array([0., 0., 0., 3., 5., 9.])
    phases = np.exp(1j*rng.normal(size=weights.size))
    y = np.diag(weights*phases)
    def measurement(u):
        sv = np.linalg.svd(power(u/2)*weights**u, compute_uv=False)
        return sum(sv**(2/u))
    joint = np.abs(power(.5))**2
    assert np.max(np.abs(joint.sum(axis=1)-rho.diagonal())) < 2e-14
    assert abs(weights@joint@weights-measurement(.5)) < 5e-13
    measured = [measurement(u) for u in (.2, .35, .5, .65, .8, 1.)]
    assert all(x <= z+1e-12 for x,z in zip(measured, measured[1:]))
    for s in (.2, .35, .5, .65, .8):
        lhs = np.linalg.norm(power(s/2)@y@power((1-s)/2), 'fro')**2
        rhs = measurement(s)**s*measurement(1-s)**(1-s)
        exponent = 2*abs(s-.5)
        assert lhs <= rhs+1e-12
        assert rhs <= measurement(.5)**(1-exponent)*measurement(1.)**exponent+1e-12
        def midpoint(u):
            return np.einsum('i,ij,j->', weights, np.abs(power(u))**2, weights)
        assert lhs <= np.sqrt(midpoint(s)*midpoint(1-s))+1e-12
    print("Physical midpoint marginals and Schatten interpolation at five time splits")



def joint_representation_law():
    for n in (4, 6, 8):
        momenta = 2*np.pi*np.indices((n,)*4)/n
        s = 4*np.sin(momenta/2)**2
        lap = s.sum(axis=0)
        curl = np.divide(s[0]+s[1], lap, out=np.zeros_like(lap), where=lap>0)
        volume = n**4
        assert abs(curl.mean()-(volume-1)/(2*volume)) < 1e-15
        k = s[1:,0]
        energy = 2*np.arcsinh(np.sqrt(k.sum(axis=0))/2)
        keep = energy > 0
        for d in (1, n//2):
            fourier = np.mean(np.cos(d*momenta[0])*curl)
            e = energy[keep]
            row = (n*k[1:].sum(axis=0)[keep]/(2*np.sinh(e))
                   *(np.exp(-d*e)+np.exp(-(n-d)*e))/(-np.expm1(-n*e)))
            assert abs(volume*fourier+1+sum(row)) < 2e-12
            # Integrate conditional Gaussian square moments over the uniform angular variable.
            # Two-point Gauss-Legendre integrates every polynomial here exactly.
            radii, weights = np.polynomial.legendre.leggauss(2)
            means, products = [], []
            for angle in (radii+1)/2:
                const = np.diag([angle, angle, 0])/volume
                diag = (1-curl.mean())*np.eye(3)-const
                cross = -fourier*np.eye(3)-const
                block = np.block([[diag, cross], [cross, diag]])
                assert np.linalg.eigvalsh(block).min() >= -1e-14
                means.append(np.trace(diag))
                products.append(np.trace(diag)**2+2*np.trace(cross@cross))
            mean = np.dot(weights, means)/2
            cov = np.dot(weights, products)/2-mean**2
            assert abs(mean-(1.5+.5/volume)) < 1e-15
            assert abs(cov-(6*(fourier+1/(3*volume))**2+1/volume**2)) < 2e-15

    # Compare the translated Wilson kernel before and after the central character expansion.
    with mp.workdps(55):
        beta, angle = mp.mpf(6), mp.mpf('.43')
        for rotation in (mp.mpf('.31'), mp.mpc(0,'.31')):
            multipliers = mp.fsum(
                2*mp.exp(-beta)*mp.besseli(l+1, beta)/beta
                *mp.sin((l+1)*angle)/mp.sin(angle)
                *mp.sin((l+1)*rotation)/mp.sin(rotation) for l in range(90))
            tilted = mp.exp(beta*(mp.cos(angle)*mp.cos(rotation)-1))
            x = beta*mp.sin(angle)*mp.sin(rotation)
            assert abs(multipliers-tilted*mp.sinh(x)/x) < mp.mpf('1e-53')
    print("Two-time electric Casimir covariance, rectangular time-row sum and real/imaginary class translations")


if __name__ == "__main__":
    transfer_replay()
    wilson_weights()
    coupled_flux()
    spin_car()
    thermal_sandwich()
    finite_compression()
    haar_entries()
    rectangular_residue()
    local_flux_measurement()
    joint_representation_law()
