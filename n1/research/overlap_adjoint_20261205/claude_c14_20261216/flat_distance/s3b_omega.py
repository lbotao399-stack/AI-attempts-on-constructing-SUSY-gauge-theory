# Within-block tree-transport phases of Q for the Landau Gaussian field (lam=1 units, charge factor 2).  Claude Opus 5.5.
# om(x) = path sum root->x (direction-ordered tree); omt = om - block mean.  rms and sup over the lattice.
import numpy as np
from lin4d import Lat
rng = np.random.default_rng(7)
print("M  c   N   rms(omt)  sup|omt|  rms(omt)/sqrt(c)  [3 samples each]")
for (M, c) in ((4, 2), (4, 3), (4, 4), (2, 6), (2, 8), (2, 12)):
    L = Lat(M, c); N = L.N
    r = []; s = []
    for k in range(3):
        a = L.landau_field(rng)
        ap = L.tree_gauge(a, 'mean')
        # recover omt from ap - a on links: easier to recompute: omt(x+mu)-omt(x) = a - ap
        # integrate along the tree is equivalent; instead recompute directly
        ar = L.tree_gauge(a, 'root')
        om_r = None
        # om(root)=0; om(x+mu) = om(x) + a - ar along any link -> integrate along direction-ordered tree
        d = [a[mu] - ar[mu] for mu in range(4)]      # = om(x+mu) - om(x)
        om = np.zeros((N, N, N, N))
        B = om.reshape(M, c, M, c, M, c, M, c)
        Dd = [x_.reshape(M, c, M, c, M, c, M, c) for x_ in d]
        for r0 in range(1, c): B[:, r0, :, 0, :, 0, :, 0] = B[:, r0-1, :, 0, :, 0, :, 0] + Dd[0][:, r0-1, :, 0, :, 0, :, 0]
        for r1 in range(1, c): B[:, :, :, r1, :, 0, :, 0] = B[:, :, :, r1-1, :, 0, :, 0] + Dd[1][:, :, :, r1-1, :, 0, :, 0]
        for r2 in range(1, c): B[:, :, :, :, :, r2, :, 0] = B[:, :, :, :, :, r2-1, :, 0] + Dd[2][:, :, :, :, :, r2-1, :, 0]
        for r3 in range(1, c): B[..., r3] = B[..., r3-1] + Dd[3][..., r3-1]
        Bt = B - B.mean(axis=(1, 3, 5, 7), keepdims=True)
        r.append(np.sqrt((Bt**2).mean())); s.append(np.abs(Bt).max())
    print("%d  %-3d %-3d %.4f    %.4f    %.4f" % (M, c, N, np.mean(r), np.mean(s), np.mean(r)/np.sqrt(c)))
