"""Finite checks for the U07 decision on real 4d matrices: SU(2) adjoint overlap on 4^4 sites, block factor 2.
Written from the text of tilt/concentration/angle/sources.md, not from the packet's scripts.
usage: u07_lattice.py {0|1|2} rough     number of antiperiodic axes; rough = size of the link noise.
Four antiperiodic axes leave no height below 1/sqrt 2 on 4^4 sites, so that case would test an empty low space."""
import sys, itertools, numpy as np
seam, rough = sys.argv[1], float(sys.argv[2])
rng = np.random.default_rng(7); n = 4; V = n**4; bad = []
def check(name, value, bound, tol=1e-9):
    ok = value <= bound + tol; bad.extend([] if ok else [name])
    print(f'{"ok " if ok else "BAD"} {name:58s} {value:12.4e} <= {bound:.4e}')
sig = [np.array(s, complex) for s in ([[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]])]
o2, z2 = np.eye(2), np.zeros((2,2))
g = [np.block([[z2, -1j*s],[1j*s, z2]]) for s in sig] + [np.block([[z2, o2],[o2, z2]])]
G5 = np.diag([1,1,-1,-1]).astype(complex)
C4 = next(c for c in (a@b for a in [np.eye(4), *g] for b in (g[1]@g[3], g[0]@g[2]))
          if all(np.allclose(c@x@np.linalg.inv(c), -x.T) for x in g))
sites = list(itertools.product(range(n), repeat=4)); idx = {s:i for i,s in enumerate(sites)}
def adj(q):                                       # rotation of a unit quaternion
    a, v = q[0], q[1:]; X = np.array([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
    return np.eye(3) + 2*a*X + 2*X@X
def link():
    v = rough*rng.normal(size=3); r = np.linalg.norm(v); return adj(np.r_[np.cos(r), np.sin(r)*v/r])
U = [[link() for _ in sites] for _ in range(4)]
flip = {'0': (), '1': (3,), '2': (1,3)}[seam]
def step(s, mu, d=1):
    t = list(s); t[mu] = (t[mu]+d) % n; return tuple(t)
def hop(s, mu):                                   # 3x3 transport from s+mu to s, with the seam sign
    return U[mu][idx[s]] * (-1 if mu in flip and s[mu] == n-1 else 1)
def shift(mu):
    M = np.zeros((V*3, V*3))
    for s in sites:
        i, j = idx[s], idx[step(s, mu)]; M[3*i:3*i+3, 3*j:3*j+3] = hop(s, mu)
    return M
S = [shift(m) for m in range(4)]                  # site-colour
full = lambda spin, M: np.einsum('ab,xcyd->xacybd', spin, M.reshape(V,3,V,3)).reshape(12*V, 12*V)
one = np.eye(12*V)
Ls = sum(np.eye(3*V) - (T+T.T)/2 for T in S)
L = full(np.eye(4), Ls); H0 = L - one + sum(full(g[m], (S[m]-S[m].T)/2) for m in range(4))
w, Q = np.linalg.eigh(H0.conj().T@H0); check('Wilson gap 1/2', .5, w[0]); check('Wilson top 49', w[-1], 49)
D = (one + H0@(Q/np.sqrt(w))@Q.conj().T)/2; del Q
# local curvature weight W: thirty times the largest adjoint face chord within graph distance four
chord = np.zeros((V,6))
for s in sites:
    for k,(a,b) in enumerate(itertools.combinations(range(4),2)):
        P = hop(s,a)@hop(step(s,a),b)@hop(step(s,b),a).T@hop(s,b).T
        chord[idx[s],k] = np.linalg.norm(np.eye(3)-P, 2)
print('largest adjoint face chord', chord.max())
def dist(s,t): return sum(min((x-y)%n,(y-x)%n) for x,y in zip(s,t))
W = np.array([30*max(chord[idx[c]].max() for c in sites if dist(c,s) <= 4+2) for s in sites])
Hd = D.conj().T@D
def positive(name, M):                            # M >= 0 up to 1e-9, by Cholesky
    try: np.linalg.cholesky(M + 1e-9*np.eye(len(M))); ok = True
    except np.linalg.LinAlgError: ok = False
    bad.extend([] if ok else [name]); print(f'{"ok " if ok else "BAD"} {name}')
positive('G^2 <= 28|Dv|^2 + 2 sum W|v|^2 as matrices', 28*Hd + np.diag(np.repeat(2*W,12)) - 2*L)
c2, X = np.linalg.eigh(Hd); c = np.sqrt(np.clip(c2,0,1)); print('lowest heights', np.round(c[:14:3],5))
# observer: root i=2j, two uniform digits per axis, coordinate-ordered paths averaged over two orders
R = 2; roots = [s for s in sites if all(x%2==0 for x in s)]; orders = [(0,1,2,3),(3,1,0,2)]
B = np.zeros((len(roots)*3, V*3)); mass = np.zeros((len(roots), V)); paths = [[] for _ in roots]
for i,r in enumerate(roots):
    for d in itertools.product(range(2), repeat=8):
        disp = [d[2*a]+d[2*a+1] for a in range(4)]
        for o in orders:
            s, M = r, np.eye(3)
            for a in o:
                for _ in range(disp[a]): M = M@hop(s,a); s = step(s,a)
            p = 1/(256*len(orders)); mass[i,idx[s]] += p; paths[i].append((p, idx[s], M)); B[3*i:3*i+3, 3*idx[s]:3*idx[s]+3] += p*M
check('row mass 1', abs(mass.sum(1)-1).max(), 0); check('column mass R^-4', abs(mass.sum(0)-R**-4.).max(), 0)
Bf = R**2*np.einsum('ab,xcyd->xacybd', np.eye(4), B.reshape(len(roots),3,V,3)).reshape(12*len(roots), 12*V)
check('contraction |R^2 B| <= 1', np.linalg.norm(Bf,2), 1)
v = rng.normal(size=12*V)+1j*rng.normal(size=12*V); vs = v.reshape(V,4,3); var = 0
for i in range(len(roots)):
    mean = sum(p*np.einsum('cd,ad->ac', M, vs[z]) for p,z,M in paths[i])
    var += sum(p*np.sum(abs(np.einsum('cd,ad->ac', M, vs[z])-mean)**2) for p,z,M in paths[i])
lhs = np.vdot(v,v).real - np.linalg.norm(Bf@v)**2; check('variance identity (3)', abs(lhs-R**4*var)/lhs, 0, 1e-10)
# low space, normalized uncut Gram, full kernel
h = {'0':.05,'1':.45,'2':.6}[seam]; r0 = int((c <= h).sum()); E = X[:,:r0]
print('h', h, 'rank E', r0)
q, rr = np.linalg.qr(Bf.conj().T, mode='complete'); rk = len(Bf); assert abs(np.diag(rr)).min() > 1e-10; Qt = q[:,:rk].conj().T; ker = q[:,rk:]
g1 = np.linalg.eigvalsh((Bf@E).conj().T@(Bf@E))[0]; eps = 1-g1; g2 = np.linalg.eigvalsh((Qt@E).conj().T@(Qt@E))[0]
print('epsilon', eps); check('E Q^*Q E >= E B^*B E (6)', g1, g2)
gs, gv = np.linalg.eigh((D@ker).conj().T@(D@ker)); gap = gs[0]; check('kinetic floor on the whole kernel (7)', (1-eps)*h*h, gap)
# massive readings
m = h/50; Dm = D + m*(one-D); Di = np.linalg.inv(Dm); K = (one-D)@Di
check('E <= 4h^2 K K^* on the low space', 1, 4*h*h*np.linalg.eigvalsh((K.conj().T@E).conj().T@(K.conj().T@E))[0])
Cinv = np.linalg.inv(C4)
f = np.zeros(12*V, complex); f[12*37+3+1] = 1                                  # chiral unit coordinate
CI = full(Cinv, np.eye(3*V)); fp = np.linalg.solve(CI, f.conj())
check('raw pair reading = m|f K_m|^2', abs(f@K@CI@fp - m*np.linalg.norm(f@K)**2), 0, 1e-10)
check('K_m C^-1 is skew', abs(K@CI+(K@CI).T).max(), 0, 1e-9)
# the reading rule T(f) of sources (1), heights kept original
if eps <= .5:
    A = (X*(c2/(c2+h*h)))@X.conj().T; M = ker.conj().T@A@ker
    positive('Q A Q >= Q/4', M - np.eye(len(M))/4)
    TT = ker@np.linalg.solve(M, ker.conj().T@A); T = lambda f: f - f@TT
    groups = np.split(np.arange(len(c)), np.flatnonzero(np.diff(c) > 1e-7)+1); print('distinct heights', len(groups))
    XC = X.conj().T@CI
    KX = K@X; wn = wd = wk = wp = wu = wr = 0
    for _ in range(12):
        f1, g1_ = [(lambda z: z/np.linalg.norm(z))(rng.normal(size=12*V)+1j*rng.normal(size=12*V)) for _ in range(2)]
        a, b = T(f1), T(g1_); wn = max(wn, np.linalg.norm(a)); wk = max(wk, np.linalg.norm((f1-a)@K)); wd = max(wd, np.linalg.norm((f1-a)@Di))
        pair = lambda x,y: (x@KX)*(XC@y); d = pair(f1,g1_) - pair(a,b); wp = max(wp, sum(abs(d[q].sum()) for q in groups))
        unit = lambda x,y: (x@X)*(XC@y); d = unit(f1,g1_) - unit(a,b); wu = max(wu, sum(abs(d[q].sum()) for q in groups))
        l = rng.normal(size=len(Bf))@Bf; wr = max(wr, np.linalg.norm(T(l)-l)/np.linalg.norm(l))
        # worst case direction for (3): the lowest vector of the kernel
    f1 = (ker@gv[:,0]).conj(); a = T(f1); wk = max(wk, np.linalg.norm((f1-a)@K)); wd = max(wd, np.linalg.norm((f1-a)@Di))
    check('|T f| <= 5|f|', wn, 5); check('|(f-Tf)K| <= 2/h', wk, 2/h); check('|(f-Tf)D_m^-1| <= 2/h', wd, 2/h)
    check('one line, all heights: 12/h (4)', wp, 12/h); check('marked unit, all heights: 24', wu, 24); check('retained rows are fixed', wr, 0, 1e-8)
print('FAILED '+', '.join(bad) if bad else 'PASS'); sys.exit(bool(bad))
