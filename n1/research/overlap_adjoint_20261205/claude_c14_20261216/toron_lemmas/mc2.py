import sys; sys.path.insert(0, "/private/tmp/claude-501/s/778581959142/scratchpad/c14/L12")
import numpy as np
from gauss_twist import run, mc
th = (np.pi/2-0.3,0,0,0)
for seed in (2,3):
    m, s, *_ = run(6, th, 0.1); mm, ss, se = mc(6, th, 0.1, 30000, seed)
    print("seed %d exact mean %.5f sd %.5f | MC mean %.5f +- %.5f sd %.5f" % (seed, m, s, mm, se, ss))
