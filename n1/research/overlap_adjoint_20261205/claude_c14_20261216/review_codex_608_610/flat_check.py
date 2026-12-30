# (a) N*sigma_min(D_flat) >= a_h on Delta(theta0)>=h, all spatial angles (full grids N=8..24).
# (b) flat sharpness of x||Y|| < 64/a: compare x*max|u| with 64/(N sigma_min(D)) near resonance, c=3,9.
import numpy as np, math
rng = np.random.default_rng(1)
def sig2(k):  # k: (...,4)
    s2 = (np.sin(k)**2).sum(-1); w = (1-np.cos(k)).sum(-1) - 1; R = np.sqrt(w*w+s2)
    return np.where(R > 0, (R+w)/(2*np.where(R>0,R,1)), 0.0)
h = math.pi/3; ah = 2*h/(math.pi*math.sqrt(2*math.sqrt(5)*(math.sqrt(5)+1)))
print(f"a_h(pi/3) = {ah:.10f}")
worst = 1e9
for N in (8, 12, 16, 24):
    t = (2*np.arange(N)+1)*math.pi/N; sp = 2*math.pi*np.arange(N)/N
    for th0 in (0.0, math.pi/8, h/2*0+math.pi/3, 2*math.pi/3, math.pi):
        if abs(math.pi-2*th0) < h - 1e-12: continue
        for trial in range(6):
            ang = rng.uniform(0, math.pi, 3) if trial else np.zeros(3)
            m = 1e9
            for q in (-1, 0, 1):
                g = np.meshgrid(t+2*q*th0/N, *[sp+2*q*a/N for a in ang], indexing='ij')
                k = np.stack(g, -1)
                m = min(m, float(np.sqrt(sig2(k).min())))
            worst = min(worst, N*m/ah)
print(f"(a) min over scans of N*sigma_min/a_h = {worst:.6f}  (>=1 required)")
# (b)
def u_vec(K, c):
    al = 2*math.pi*np.arange(c)/c
    g = np.meshgrid(*[K[i]+al for i in range(4)], indexing='ij'); k = np.stack(g, -1)
    with np.errstate(divide='ignore', invalid='ignore'):
        B = np.prod(np.where(np.abs(np.sin(k/2))<1e-300, 1.0, (np.sin(c*k/2)/(c*np.sin(k/2)))**2), -1)
    s = np.sin(k); s2 = (s**2).sum(-1); w = (1-np.cos(k)).sum(-1)-1; R = np.sqrt(w*w+s2)
    inv = np.where(w > 0, 1/(R+w), (R-w)/s2)
    assert abs(B.sum()-1) < 1e-9
    return np.array([(B*inv*s[...,i]).sum() for i in range(4)])
for c in (3, 9):
    N = 32*c; x = 2/(c+1)
    for d in (0.5, 0.2, 0.05, 0.01):  # Delta = pi - 2 theta0 = d
        th0 = (math.pi - d)/2
        # lowest fine mode: q=-1, k0 = (pi-2th0)/N = d/N, spatial 0
        sm = math.sqrt(sig2(np.array([d/N,0,0,0])))
        # coarse K containing it: K0=(2k+1)pi/N, shift 2q th0/N; q=-1,k=0: K+shift = d/N
        u = u_vec(np.array([d/N,0,0,0]), c); xu = x*np.linalg.norm(u)
        print(f"(b) c={c} Delta={d}: N*smin(D)={N*sm:.5f}, x|u|={xu:.5f}, 64/(N smin)={64/(N*sm):.5f}, ratio={xu*N*sm/64:.5f}")
