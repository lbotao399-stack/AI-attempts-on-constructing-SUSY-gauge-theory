"""Direct positive-law tests with two independent draws, ties, errors and matched polynomials."""
from collections import Counter
from math import exp, fsum, isfinite, log, log1p, prod, sqrt
from random import Random

counts = Counter()
largest = 0.


def bound(label, a, b):
    if not (isfinite(a) and isfinite(b) and a <= b+2e-12*max(1., abs(a), abs(b))):
        raise ArithmeticError((label, a, b))
    counts[label] += 1


def close(label, a, b):
    global largest
    err = abs(a-b)/max(1., abs(a), abs(b))
    if not err < 2e-12:
        raise ArithmeticError((label, a, b))
    largest = max(largest, err)
    counts[label] += 1


def scale(logs):
    high = max(logs)
    return high+log(fsum(exp(x-high) for x in logs))


def law(v, h, levels, gauge, charges, noise):
    signs = [-1,0,1]
    def weight(a, w):
        return .25*fsum(log(t+w*(1-t)) for t in a)
    log_density = [[g+weight(a,v*(1+j*h)) for a,g in zip(levels,gauge)] for j in signs]
    Z = list(map(scale, log_density))
    p, m, q = [[exp(x-z) for x in r] for r,z in zip(log_density,Z)]
    for u in [p,m,q]:
        close("unit", fsum(u),1.)
    curve = exp(2*Z[1]-Z[0]-Z[2])
    H = fsum(sqrt(x*y) for x,y in zip(p,q))
    bound("affinity", H,1.)
    common = 0.
    damp = 0.
    score, adjusted, clipped = [], [0.,0.], [0.,0.]
    for a,g,k,i in zip(levels,gauge,charges,range(len(p))):
        y = [v*(1-x)/(x+v*(1-x)) for x in a]
        t = fsum(x*x for x in y)
        Y = h*fsum(y)/4
        score.append(Y)
        bound("index", abs(k),t)
        D = exp(-t*h*h/32)
        damp += m[i]*exp(-abs(k)*h*h/32)
        ratio = exp(fsum(log1p(-h*h*x*x) for x in y)/8)
        common += m[i]*ratio
        for j, side in enumerate([0,2]):
            # Divide by the central density only at this positive background.
            f = exp(log_density[side][i]-log_density[1][i]-signs[side]*Y)
            bound("gain", f,D)
            bound("interpolation", f**8,ratio)
            adjusted[j] += m[i]*f
            G = exp(Z[side]-Z[1]-signs[side]*Y)
            clipped[j] += [p,q][j][i]*min(1.,G)
        close("geometric", sqrt(p[i]*q[i]), sqrt(curve)*m[i]*ratio)
    close("common", H, sqrt(curve)*common)
    B = curve*prod(adjusted)
    bound("damped", B,curve*damp**2)
    bound("eighth", B**8, curve**7*H**2)
    for a,b in zip(adjusted,clipped):
        bound("cap", b,a)
        bound("cap reverse", curve*b**16,H*H)
        bound("single moment", a,damp)
    pairs = [(i,j,x*y) for i,x in enumerate(p) for j,y in enumerate(q)]
    close("tilted pair", fsum(w*exp(score[i]-score[j]) for i,j,w in pairs), B)

    def risk(c):
        return fsum(w for i,j,w in pairs if score[j] <= score[i]+c)

    r0 = risk(0.)
    bound("lower", H**4/4,r0)
    for c in (-.4,0.,.2,1.):
        e = risk(c)
        bound("upper", e, exp(c)*B)
        for a in clipped:
            bound("cap cover", e, a*(1+exp(c)*curve))
        bound("remove slack", e**16, 4*exp(16*c)*curve**14*r0)
        err = .08
        def bad(i,j):
            return noise[i][0] > err or noise[j][1] < -err
        obs = fsum(w for i,j,w in pairs if score[j]+noise[j][1] <= score[i]+noise[i][0]+c)
        bound("noisy order", obs, risk(c+err+err)+fsum(w for i,j,w in pairs if bad(i,j)))
    for L in [0,4,8]:
        window = fsum(x for x,j in zip(m,charges) if abs(j) <= L)
        bound("window", damp, window+exp(-L*h*h/32))
    return H, r0


def matched():
    # Z_s = (1+s/N)^(N^2) after removing the common mass-independent factor.
    # w=s/N and a=1/2. Compare a deterministic row with a binomial mixture.
    h = .5
    previous = 1.
    for N in [2,4,8,16,32,64,128,256,512,1024]:
        L = N*N
        Z = [L*log1p(s/N) for s in (1-h,1,1+h)]
        curve = exp(2*Z[1]-Z[0]-Z[2])
        H = exp(L*log1p(sqrt(1-h*h)/N)-.5*(Z[0]+Z[2]))
        bound("decreasing", H, previous)
        previous = H
        bound("curvature", curve,exp(.5))
        bound("single row", 4*L/(N+1)**2,4.)
        bound("mixed count", 2*N,4*L/(N+1))
        for s in (1-h,1,1+h):
            bound("diagonal", abs(L*log1p(s/N)-s*N),s*s/2)
        if N <= 8:
            for x,y in [(1.,.75),(.4+.3j,.25-.5j),(-.75,1.5j),(0.,2.)]:
                z = x*y/N
                # Recursive independent-unit multiplication, retaining every sector count.
                counts_by_degree = [1]
                for _ in range(L):
                    counts_by_degree = [a+b for a,b in zip([0]+counts_by_degree,counts_by_degree+[0])]
                total = sum(c*z**i for i,c in enumerate(counts_by_degree))
                close("same signed polynomial", total, (1+z)**L)
    bound("escape", previous,1e-50)


def main():
    rng = Random(3051804)
    for trial in range(380):
        n = rng.randrange(1,15)
        gauge = [rng.uniform(-30,20) for _ in range(n)]
        levels, charges = [], []
        for _ in range(n):
            j = rng.randint(-4,4)
            k = abs(j)+rng.randrange(4)
            charges.append(4*j)
            row = [0.]*k+[rng.choice([1.,10**rng.uniform(-8,0)]) for _ in range(12-k)]
            levels.append(row*4)
        noise = [(rng.uniform(-.1,.1),rng.uniform(-.1,.1)) for _ in range(n)]
        v = rng.choice([.5,1e-6,1e-3,.125])
        h = rng.choice([.5,-.25,.125,0.,-.5])
        H,e = law(v,h,levels,gauge,charges,noise)
        if h == 0.:
            close("zero step", e,1.)
            close("same law", H,1.)
    matched()
    print("PASS", sum(counts.values()), "checks", dict(counts))
    print(f"largest scaled equality error {largest:.3g}")


if __name__ == "__main__":
    main()
