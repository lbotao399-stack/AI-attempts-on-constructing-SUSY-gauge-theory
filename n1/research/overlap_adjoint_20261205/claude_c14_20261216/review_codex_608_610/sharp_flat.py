# sigma(D(k))^2 >= sin^2(k0/2) for all k (random + grid), and min_k N sigma on Delta>=h equals N sin(h/2N).
import numpy as np, math
rng = np.random.default_rng(3)
def sig2(k):
    s2 = (np.sin(k)**2).sum(-1); w = (1-np.cos(k)).sum(-1)-1; R = np.sqrt(w*w+s2)
    return (R+w)/(2*R)
k = rng.uniform(-math.pi, math.pi, (2_000_000, 4))
r = sig2(k) - np.sin(k[:,0]/2)**2
print(f"random: min[sigma^2 - sin^2(k0/2)] = {r.min():.3e}")
g = np.linspace(-math.pi, math.pi, 41); K = np.stack(np.meshgrid(g,g,g,g,indexing='ij'),-1).reshape(-1,4)
K = K[np.abs(K[:,0])>1e-12]
print(f"grid41^4: min = {(sig2(K)-np.sin(K[:,0]/2)**2).min():.3e}")
h = math.pi/3; ah = 2*h/(math.pi*math.sqrt(2*math.sqrt(5)*(math.sqrt(5)+1)))
for N in (96, 288):
    print(f"N={N}: N sin(h/2N)={N*math.sin(h/(2*N)):.6f}, h/pi={h/math.pi:.6f}, a_h(#609)={ah:.6f}, ratio sharp/a_h={N*math.sin(h/(2*N))/ah:.4f}")
# where it fails, and the min over |k0|>=delta
bad = k[r < -0.05][:3]; print("violating k samples:", np.round(bad,3), "sigma^2:", np.round(sig2(bad),3), "sin^2(k0/2):", np.round(np.sin(bad[:,0]/2)**2,3))
for delta in (0.5, 0.1, 0.01):
    kk = k.copy(); m = np.abs(kk[:,0]) >= delta
    val = sig2(kk[m]).min()
    # dense 1d check along temporal axis with spatial momenta zero and grid of spatial
    print(f"delta={delta}: min sigma^2 over random |k0|>=delta = {val:.4e}, sin^2(delta/2) = {math.sin(delta/2)**2:.4e}")
