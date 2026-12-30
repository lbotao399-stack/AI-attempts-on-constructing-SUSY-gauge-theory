# Exact enumeration of hierarchical (ternary, axis-changing) transport paths of Q_ell,
# their lasso decompositions against canonical increasing-coordinate paths, and the
# triangle Theta_xy for the comparison path gamma_xy of Prop 5. Random SU(2) check of
# the exact product identities. Single thread, small memory.
import numpy as np, itertools, sys, time, math
from collections import defaultdict
rng = np.random.default_rng(7)

def qmul(a, b):
    w1,x1,y1,z1 = a; w2,x2,y2,z2 = b
    return np.array([w1*w2-x1*x2-y1*y2-z1*z2, w1*x2+x1*w2+y1*z2-z1*y2,
                     w1*y2-x1*z2+y1*w2+z1*x2, w1*z2+x1*y2-y1*x2+z1*w2])
def qinv(a): return np.array([a[0],-a[1],-a[2],-a[3]])
def chord(a): return math.sqrt((1.0-a[0])**2 + a[1]**2 + a[2]**2 + a[3]**2)   # ||1-U||_op, fundamental (= sqrt(2(1-Tr U/2)))
ID = np.array([1.0,0,0,0])

def field(l, eps):
    v = rng.normal(size=(4,)+(l,)*4+(3,))*eps
    th = np.linalg.norm(v, axis=-1, keepdims=True)
    n = v/np.where(th == 0, 1, th)
    return np.concatenate([np.cos(th), np.sin(th)*n], axis=-1)

def P(U, start, word):
    pos = list(start); q = ID.copy()
    for (mu, L) in word:
        for _ in range(abs(L)):
            if L > 0:
                q = qmul(q, U[mu][tuple(pos)]); pos[mu] += 1
            else:
                pos[mu] -= 1; q = qmul(q, qinv(U[mu][tuple(pos)]))
    return q, pos

def sort_word(word):
    """insertion sort with merging; returns list of swaps (A, s, t)"""
    runs = []; swaps = []
    for (mu, L) in word:
        if L == 0: continue
        idx = len(runs); passed = []
        while idx > 0 and runs[idx-1][0] > mu:
            swaps.append(([tuple(r) for r in runs[:idx-1]], tuple(runs[idx-1]), (mu, L)))
            idx -= 1
        if idx > 0 and runs[idx-1][0] == mu:
            runs[idx-1][1] += L
            if runs[idx-1][1] == 0: runs.pop(idx-1)
        else:
            runs.insert(idx, [mu, L])
    return swaps, [tuple(r) for r in runs]

def rect_key(A, s, t):
    p = [0,0,0,0]
    for (mu, L) in A: p[mu] += L
    nu, Ln = s; mu, Lm = t
    c = list(p); c[nu] += min(0, Ln); c[mu] += min(0, Lm)
    return (mu, nu, tuple(c), abs(Lm), abs(Ln))

def digits(x, j):
    return [[(x[mu]//3**s) % 3 for mu in range(4)] for s in range(j)]

def hier_word(x, j):
    a = digits(x, j)
    return [(mu, 3**s*a[s][mu]) for s in range(j-1, -1, -1) for mu in range(4)]

def canon(x): return [(mu, x[mu]) for mu in range(4)]
def gamma(y, x): return [(mu, x[mu]-y[mu]) for mu in range(4)]

def check_identity(U, word, start=(0,0,0,0)):
    swaps, final = sort_word(word)
    Pw, e1 = P(U, start, word); Pc, e2 = P(U, start, final)
    assert e1 == e2
    prod = ID.copy(); csum = 0.0
    for (A, s, t) in swaps:
        PA, p = P(U, start, A)
        UR = qmul(P(U, p, [s, t])[0], qinv(P(U, p, [t, s])[0]))
        g = qmul(qmul(PA, UR), qinv(PA))
        prod = qmul(prod, g); csum += chord(UR)
    Om = qmul(Pw, qinv(Pc))
    return np.max(np.abs(Om - prod)), chord(Om), csum, len(swaps)

def run_checks(j, nsamp, eps):
    l = 3**j; U = field(l, eps); t0 = time.time()
    err = 0; viol = 0; nmax = 0; ratio = []
    pts = [tuple(rng.integers(0, l, 4)) for _ in range(nsamp)]
    for x in pts:
        e, c, cs, n = check_identity(U, hier_word(x, j)); err = max(err, e); nmax = max(nmax, n)
        viol += c > cs + 1e-12
    for k in range(nsamp):
        x = pts[k]; y = pts[(k+1) % nsamp]
        e, c, cs, n = check_identity(U, canon(y)+gamma(y, x)); err = max(err, e)
        viol += c > cs + 1e-12
        # full loop L_xy = pi_y^{-1} pi_x gamma^{-1}
        Px = P(U, (0,)*4, hier_word(x, j))[0]; Py = P(U, (0,)*4, hier_word(y, j))[0]
        Pg = P(U, y, gamma(y, x))[0]
        PL = qmul(qmul(qinv(Py), Px), qinv(Pg))
        Ox = qmul(Px, qinv(P(U, (0,)*4, canon(x))[0])); Oy = qmul(Py, qinv(P(U, (0,)*4, canon(y))[0]))
        Th = qmul(qmul(P(U, (0,)*4, canon(y))[0], Pg), qinv(P(U, (0,)*4, canon(x))[0]))
        viol += chord(PL) > chord(Ox)+chord(Oy)+chord(Th)+1e-12
        # adjoint chord <= 2 fundamental chord
    print(f"ell={l} eps={eps}: max|Omega-prod g| = {err:.2e}, violations of chord bounds = {viol}, "
          f"max #Omega swaps sampled = {nmax}, {time.time()-t0:.1f}s", flush=True)

def omega_counts(j):
    l = 3**j; cnt = defaultdict(int); fam = {}
    G = 0; S = 0; n = 0; Gx = None
    for x in itertools.product(range(l), repeat=4):
        swaps, final = sort_word(hier_word(x, j))
        assert final == [(mu, x[mu]) for mu in range(4) if x[mu] > 0]
        sq = 0.0; sa = 0; nn = 0
        a = digits(x, j)
        for (A, s, t) in swaps:
            k = rect_key(A, s, t); cnt[k] += 1
            # level of inserted run
            d, ll = k[3], k[4]; sq += math.sqrt(d*ll); sa += d*ll; nn += 1
        G = max(G, sq*sq); S = max(S, sa); n = max(n, nn)
    # max count per (plane,size)
    mx = defaultdict(int)
    for k, c in cnt.items():
        key = (k[0], k[1], k[3], k[4]); mx[key] = max(mx[key], c)
    M = sum(c*(1+key[2]*key[3]) for key, c in mx.items())
    M2 = sum(c*(key[2]*key[3])**2 for key, c in mx.items())
    Mh = sum(c*(key[2]*key[3])**1.5 for key, c in mx.items())
    Mq = sum(c*(key[2]*key[3])**0.5 for key, c in mx.items())
    return dict(G=G, S=S, n=n, M=M, M2=M2, Mh=Mh, Mq=Mq, nrect=len(cnt), maxc=max(cnt.values()) if cnt else 0,
                sizes=len(mx), cnt=cnt, mx=mx)

def omega_formula(j):
    """multiplicity m(s,mu,nu) = 3^{4s+4-mu+(j-1-s)(4-nu)} (axes 1..4), sizes d=3^s a, l=3^{s+1}k"""
    l = 3**j; M = 0; M2 = 0; Mh = 0; Mq = 0; out = {}
    for s in range(j-1):
        for mu in range(1, 5):
            for nu in range(mu+1, 5):
                m = 3**(4*s+4-mu+(j-1-s)*(4-nu)); out[(s, mu, nu)] = m
                for a in (1, 2):
                    for k in range(1, 3**(j-1-s)):
                        A = 3**s*a*3**(s+1)*k
                        M += m*(1+A); M2 += m*A*A; Mh += m*A**1.5; Mq += m*A**0.5
    sq = 6*sum(math.sqrt(2*3**s*(l-3**(s+1))) for s in range(j-1))
    S = 6*sum(2*3**s*(l-3**(s+1)) for s in range(j-1))
    return dict(G=sq*sq, S=S, n=6*(j-1), M=M, M2=M2, Mh=Mh, Mq=Mq, m=out)

def theta_formula(l):
    # count per rectangle (pairs (x,y)) = 2 l^{7-nu}; weight l^{-4}
    w = {nu: 2*l**(3-nu) for nu in (2, 3, 4)}
    sd = sum(1+d*e for d in range(1, l) for e in range(1, l))
    M = sum((nu-1)*w[nu]*sd for nu in (2, 3, 4))
    M2 = sum((nu-1)*w[nu]*sum((d*e)**2 for d in range(1, l) for e in range(1, l)) for nu in (2, 3, 4))
    Mh = sum((nu-1)*w[nu]*sum((d*e)**1.5 for d in range(1, l) for e in range(1, l)) for nu in (2, 3, 4))
    Mq = sum((nu-1)*w[nu]*sum((d*e)**0.5 for d in range(1, l) for e in range(1, l)) for nu in (2, 3, 4))
    return dict(G=36*(l-1)**2, S=6*(l-1)**2, n=6, M=M, M2=M2, Mh=Mh, Mq=Mq)

def theta_brute(l):
    cnt = defaultdict(int); G = 0; S = 0
    pts = list(itertools.product(range(l), repeat=4))
    for x in pts:
        for y in pts:
            swaps, final = sort_word(canon(y)+gamma(y, x))
            assert final == [(mu, x[mu]) for mu in range(4) if x[mu] != 0]
            sq = 0; sa = 0
            for (A, s, t) in swaps:
                k = rect_key(A, s, t); cnt[k] += 1; sq += math.sqrt(k[3]*k[4]); sa += k[3]*k[4]
            G = max(G, sq*sq); S = max(S, sa)
    byfam = defaultdict(set)
    for k, c in cnt.items(): byfam[(k[0], k[1], c)].add(k)
    return G, S, {f: len(v) for f, v in byfam.items()}

if __name__ == "__main__":
    for j, ns in ((1, 60), (2, 60), (3, 40)):
        run_checks(j, ns, 0.35)
    print("Theta brute force ell=3:")
    G, S, fam = theta_brute(3)
    print("  G_Theta =", G, " S_Theta =", S, " formula G,S:", theta_formula(3)['G'], theta_formula(3)['S'])
    print("  (mu,nu,count) -> #rects:", dict(sorted(fam.items())), " formula count 2*l^(7-nu) with axes 0..3 -> nu+1")
    for j in (1, 2, 3):
        t0 = time.time(); R = omega_counts(j); F = omega_formula(j)
        print(f"Omega ell={3**j}: enum G={R['G']:.4f} S={R['S']} n={R['n']} M={R['M']} M2={R['M2']} "
              f"max count={R['maxc']} #rects={R['nrect']} | formula G={F['G']:.4f} S={F['S']} n={F['n']} "
              f"M={F['M']} M2={F['M2']} ({time.time()-t0:.1f}s)", flush=True)
        if j >= 2:
            # check multiplicities per family against formula
            bad = 0
            for k, c in R['cnt'].items():
                mu, nu = k[0]+1, k[1]+1; d = k[3]; s = 0
                while d % 3 == 0: d //= 3; s += 1
                if c != F['m'][(s, mu, nu)]: bad += 1
            print(f"   multiplicity formula mismatches: {bad}")
    print("asymptotics (formula):")
    for j in range(1, 8):
        l = 3**j; F = omega_formula(j); T = theta_formula(l) if l <= 243 else None
        line = f"  ell={l}: G_Om/l^2={F['G']/l**2:.3f} S_Om/l^2={F['S']/l**2:.3f} n_Om={F['n']} M_Om/l^6={F['M']/l**6:.4f} M2_Om/l^8={F['M2']/l**8:.5f}"
        if T: line += f" | G_Th/l^2={T['G']/l**2:.3f} M_Th/l^5={T['M']/l**5:.4f} M2_Th/l^7={T['M2']/l**7:.5f}"
        if T: line += f" | K_b=(G_Th M_Th+2G_Om M_Om)/l^8={(T['G']*T['M']+2*F['G']*F['M'])/l**8:.4f}"
        if T: line += f" | K_m=(G_Th(6+S_Th)+2G_Om(n+S_Om))/l^4={(T['G']*(6+T['S'])+2*F['G']*(F['n']+F['S']))/l**4:.3f}"
        if T: line += f" | G_Th+2G_Om={(T['G']+2*F['G'])/l**2:.2f} l^2"
        print(line, flush=True)
