# One-loop shift of N sigma_min of the lowest charged level about flat theta = (theta_0, 0, 0, 0), theta_0 = (pi - delta_0)/2.
# usage: python3 run_scaling.py N [kappa(0/1)] [delta_0 list, comma separated; default 0.2,1.0,2.0]   -> prints one line per delta_0; lam-free numbers (multiply by 1/lam).
#   m_F, m_L : lam * E[delta(N sigma)] from the trace part (Feynman, Landau)  = N/(4 sqrt v) * lam * E delta
#   sd       : lam * sd(delta(N sigma)) of the trace part
#   s_rms    : lam * N/(4 sqrt v) * sqrt(E s'^2)   (splitting of the level: lowest = delta - s')
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from stats import quartet_stats, cubic_group
from fa_common import Nsig_flat

N = int(sys.argv[1]); dok = (len(sys.argv) < 3) or sys.argv[2] == '1'
grp = cubic_group()
d0s = [float(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else [0.2, 1.0, 2.0]
for d0 in d0s:
    t0 = time.time()
    th = np.array([(np.pi - d0)/2, 0, 0, 0])
    r = quartet_stats((N, N, N, N), th, sym=True, do_kappa=dok, group=grp)
    v = r["v"]; fac = N/(4*np.sqrt(v))
    print("N=%4d delta0=%.2f Nsig=%.8f  m_F=% .6e m_L=% .6e  sd=%.6e  s_rms=%.6e | logv-shift F %.6e L %.6e | Vdelta=%.4e cov0=%.4e Ekk=%.4e trEW0^2=%.1e minden=%.2e (%.1fs)"
          % (N, d0, Nsig_flat(th, N), fac*r["Edelta_1"], fac*r["Edelta_0"], fac*np.sqrt(r["Vdelta"]),
             fac*np.sqrt(max(r["Es2"], 0)), r["Edelta_1"]/(2*v), r["Edelta_0"]/(2*v),
             r["Vdelta"], r["cov0"], r["Ekk"], r["trEW0sq"], r["minden"], time.time() - t0))
    sys.stdout.flush()
