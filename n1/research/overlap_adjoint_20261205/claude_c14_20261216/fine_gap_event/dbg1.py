import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
exec(open('val_oneloop.py').read().split("# prediction")[0].replace("t0 = time.time()",""))
which = sys.argv[1]; t0 = 0
if which == 'A': kB.clear(); bB.clear(); kA[:] = kA[:1]; aA[:] = aA[:1]
if which == 'B': kA.clear(); aA.clear(); kB[:] = kB[1:2]; bB[:] = bB[1:2]
src = open('val_oneloop.py').read()
body = "# prediction" + src.split("# prediction")[1]
body = body.replace("for eps in (0.0, 0.04, 0.02):", "for eps in (0.0, 0.02):").replace("for eps in (0.04, 0.02):", "for eps in (0.02,):")
exec(body)
