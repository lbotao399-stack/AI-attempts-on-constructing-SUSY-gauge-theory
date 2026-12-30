import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from oneloop import G_block
rng = np.random.default_rng(0)
ps = np.array([-0.01, 0, 0, 0.0])
for n in (2000, 8000):
    k = rng.uniform(-np.pi, np.pi, (n, 4))
    t = time.time(); g, rm = G_block(ps, ps, k); t1 = time.time() - t
    t = time.time(); g, rm, G = G_block(ps, ps, k, full=True); t2 = time.time() - t
    print(n, "trace-only %.2f us/k   full %.2f us/k" % (t1/n*1e6, t2/n*1e6))
