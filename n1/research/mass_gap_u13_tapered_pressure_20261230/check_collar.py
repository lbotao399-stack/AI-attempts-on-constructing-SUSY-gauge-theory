"""Two angular integrals, curvature, star contraction and the original AP overlap.

The last experiment uses one conditional link with identity exterior.
The separate exchange experiment is a finite quadrature law, not a continuum estimate.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import runpy

src = Path(__file__).resolve().with_name("check_links.py")
if sha256(src.read_bytes()).hexdigest() != "1e11fb2ef1a7bee0a0c985b3403280ee08874c491b73dfbcb46d9205c2eedee9":
    raise RuntimeError("unexpected link test")
base = runpy.run_path(str(src))
np, b, I, logamp = base["np"], base["w"]["b"], base["I"], base["logamp"]
k = 115200.
alpha = 2*np.arcsin(1/480)
cap = 2*alpha
c = np.cos(cap)
stats, err = Counter(), Counter()


def require(name, ok):
    if not ok:
        raise AssertionError(name)
    stats[name] += 1


def same(name, x, y, tol=1.e-8):
    e = float(abs(x-y)/max(1., abs(y)))
    if not e < tol:
        raise AssertionError((name, x, y, e, tol))
    err[name] = max(err[name], e)
    stats[name] += 1


@lru_cache(None)
def rule(n):
    x, w = np.polynomial.legendre.leggauss(n)
    return (1+x)*.5, w*.5


def logsum(x):
    z = np.max(x)
    return z+np.log(np.sum(np.exp(x-z)))


def den(x):
    return 1-2*k*np.sin(x/2)**2


def radial(theta, n):
    """Haar polar formula with the angle between the two axes integrated first."""
    x, w = rule(n)
    if theta == 0:
        r = x*alpha
        return logsum(np.log(2*alpha/np.pi*w*np.sin(r)**2)-2/den(r))
    cuts = [max(0., theta-alpha), alpha]
    cuts += [y for y in (theta, alpha-theta, theta/2) if cuts[0] < y < cuts[1]]
    terms = []
    cuts = sorted(set(cuts))
    for lo, hi in zip(cuts, cuts[1:]):
        r = lo+x[:, None]*(hi-lo)
        y = abs(theta-r)
        size = np.minimum(theta+r, alpha)-y
        t = y+x*x*size
        wt = (hi-lo)*w[:, None]*w*(2*x)*size*np.sin(r)*np.sin(t)/(np.pi*np.sin(theta))
        terms.append(logsum(np.log(wt)-1/den(r)-1/den(t)))
    return logsum(np.array(terms))


def flat(theta, n=52):
    """Unwrap t and integrate over 1-R. Derivatives are under the original integral."""
    x, w = rule(n)
    cut = alpha-theta/2
    s = (cut*x)[:, None]
    sp, sm = s+theta/2, s-theta/2
    cp, cm = np.cos(sp), np.cos(sm)
    top = den(sp)/(k*cp)
    dr = x*x*top
    r = 1-dr
    dp, dm = den(sp)-k*cp*dr, den(sm)-k*cm*dr
    wt = (2*cut/np.pi)*w[:, None]*w*(2*x)*top*r
    terms = np.log(wt)-1/dp-1/dm
    value = logsum(terms)
    q = np.exp(terms-value)
    a = k*r
    g = a/2*(np.sin(sp)/dp**2-np.sin(sm)/dm**2)
    h = a/4*(cp/dp**2+cm/dm**2)+a**2/2*(np.sin(sp)**2/dp**3+np.sin(sm)**2/dm**3)
    mean = np.sum(q*g)
    return value, mean, np.sum(q*(h-(g-mean)**2))


def compare_rules():
    same("angle constant", 57600*c, 57598+1/k, 1.e-13)
    for s in np.r_[np.linspace(0., .96, 61), .98, .99, .995, .999, .9999]:
        theta = cap*s
        n = 108 if s < .99 else 220
        v, g, h = flat(theta, n)
        same("log collar", v, radial(theta, n), 2.e-8)
        require("radial", h >= 57600)
        require("tangential", (g/np.tan(theta) if theta else h) >= 57600*c)
        require("gradient", g >= 57600*theta-1.e-9)
    for s in [.01, .16, .53, .8, .97, .992]:
        theta = s*cap
        step = min(1.e-7, .0003*(cap-theta))
        v, g, h = flat(theta, 124)
        lo = flat(theta-step, 124)
        hi = flat(theta+step, 124)
        same("first derivative", g, -(hi[0]-lo[0])/(2*step), 3.e-6)
        same("second derivative", h, (hi[1]-lo[1])/(2*step), 3.e-6)


def stars():
    rng = np.random.default_rng(100141)
    for _ in range(140):
        # Six centers in three opposite pairs at possibly very different radii.
        # This symmetry fixes the mode at the north pole of the sphere.
        beta = 10**rng.uniform(-1, 10)
        radius = cap*rng.uniform(.03, .965, 3)
        dots = rng.uniform(-1., 1., 3)
        r = rng.uniform(.035, .97)*(cap-max(radius))

        def potential(y):
            ds = [2*np.arcsin(np.sqrt(np.sin((y-d)/2)**2+
                  .5*np.sin(y)*np.sin(d)*(1-t*z)))
                  for t in (1., -1.) for d, z in zip(radius, dots)]
            return sum(2*beta*np.sin(x/2)**2-flat(x)[0] for x in ds)

        v = potential(r)
        for t in [1.e-5, .2, .6, .91, .999]:
            goal = 3*(beta+57600)*c*(1-t*t)*r*r
            require("full gauge gain", v-potential(t*r)+1.e-8 >= goal)
            require("Jacobian", t*(np.sin(t*r)/np.sin(r))**2+1.e-17 >= t**3)
            require("link chord", 2*np.sin((1-t)*r*.5) <= (1-t)*r)


def kernel(theta, resonant=False):
    mat = b["rotor"](b["axes"][2], np.pi/4 if resonant else 0.)
    links = {(s, mu): mat for s in b["sites"] for mu in b["dirs"]}
    first = b["sites"][0], 0
    links[first] = b["rotor"](b["axes"][2], theta) @ mat
    zero = {e: np.zeros((2, 2), complex) for e in links}
    h, _ = b["wilson"](links, zero)
    return b["via_spectrum"](h)


def integrated(order):
    # Identity exterior, so color conjugation makes the actual vacuum radial.
    x, w = rule(order)
    theta = cap*x
    beta = 4.e5
    t = .67
    a = np.zeros(len(I))
    h = np.linspace(.012, .025, len(I)//12).repeat(12)
    kappa = (57600+beta)*c
    cost, mass, raised, full = [], [], [], []
    for y in theta:
        u, v = kernel(y), kernel(t*y)
        old = logamp(u, a)
        new = logamp(v, h)
        mass.append(old)
        raised.append(logamp(u, h))
        j = (u-v)/np.sqrt(h[None, :]*h[:, None])
        mat = j*h[None, :]
        p = (2*np.trace(mat).real+np.vdot(mat, mat).real+np.vdot(j, j).real)/4
        require("moved determinant", old <= new+p+1.e-12)
        d = 6*(flat(t*y)[0]-flat(y)[0]+2*beta*(np.sin(y/2)**2-np.sin(t*y/2)**2))
        cost.append(3*kappa*(1-t*t)*y*y-p)
        full.append(d-p)
    g = np.log(w*np.sin(theta)**2)+6*np.array([
        flat(y)[0]-2*beta*np.sin(y/2)**2 for y in theta])
    right = logsum(g+np.array(raised))-3*np.log(t)
    for name, val in [("integrated estimate", cost), ("unclipped estimate", full)]:
        require(name, logsum(g+np.array(mass)+val) <= right+1.e-9)
    q = np.exp(g-logsum(g))
    require("gauge expectation", np.dot(q, theta**2) <= 1/(2*kappa))
    return logsum(g+np.array(mass)+cost)-right


def exchange():
    # Fixed weighted quadrature, parallel ray at a flat resonance.
    # Include an atom with exactly zero old density. Never divide by that atom.
    angles = cap*np.linspace(-.29, .29, 23)
    mats = np.array([kernel(y, True) for y in angles])
    a = np.zeros(len(I))
    h = np.full(len(I), .0015)
    p, q = [np.array([logamp(m, x) for m in mats]) for x in (a,h)]
    mid = len(angles)//2
    require("singular", np.sum(np.linalg.svd(mats[mid], compute_uv=False) < 1.e-10) == 8)
    p[mid] = -np.inf
    scale = q.max()
    p, q = np.exp(p-scale), np.exp(q-scale)
    d = np.empty((len(p), len(p)))
    for i, m in enumerate(mats):
        for j, v in enumerate(mats):
            diff = (m-v)/h[0]
            d[i, j] = (np.dot(h,h)+3*np.vdot(diff,diff).real)/4
            require("kernel switch", np.exp(-d[i, j])*p[i] <= q[j]*(1+1.e-10))
    rng = np.random.default_rng(46867)
    for _ in range(65):
        gauge = np.array([6*flat(abs(y))[0] for y in angles])+rng.normal(0., 1., len(p))
        g = np.exp(gauge-logsum(gauge))
        z, zz = np.dot(g,p), np.dot(g,q)
        joint, reverse = np.outer(g*p/z, g), np.outer(g,g*q/zz)
        mean = np.sum(joint*d)
        mask = p > 0
        kl = np.dot(p[mask]*g[mask]/z, np.log(p[mask]/z))
        tv = .5*np.abs(joint-joint.T).sum()
        require("conditional entropy", -.00000001 <= kl <= mean+np.log(zz/z)+1.e-11)
        require("direct variation", tv <= mean+zz/z-1+1.e-11)
        for _ in range(35):
            f = rng.uniform(size=d.shape) < rng.uniform(.005, .95)
            if not f.any():
                f[0,0] = True
            r = rng.uniform(.005, .11)
            b = np.log(np.sum(joint*np.exp(r*d))*z/zz)
            exponent = (b+r*np.log(reverse[f].sum()))/(1+r)
            require("rarity", joint[f].sum() <= zz/z*np.exp(exponent)+1.e-12)


if __name__ == "__main__":
    compare_rules()
    stars()
    s, t = integrated(44), integrated(70)
    same("moment convergence", s, t, 1.e-6)
    exchange()
    print("PASS",sum(stats.values()),"checks",dict(stats))
    print("largest scaled differences", {k: float("%.4g" % x) for k,x in err.items()})
