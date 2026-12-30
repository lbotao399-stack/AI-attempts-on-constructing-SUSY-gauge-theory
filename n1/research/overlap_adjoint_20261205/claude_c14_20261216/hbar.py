# sup_{E_RM} <h> coefficients: positivity-only (Mq, Mh) and sublattice-normalized (G + sigma*Mh)
import math, sys
sys.path.insert(0, '.')
from paths import omega_formula, theta_formula
for j in range(1, 6):
    l = 3**j; F = omega_formula(j); T = theta_formula(l)
    pos = (math.sqrt(T['G'])*T['Mq'] + 2*math.sqrt(F['G'])*F['Mq'])/l**6
    floor = (math.sqrt(T['G'])*T['Mh'] + 2*math.sqrt(F['G'])*F['Mh'])/l**8
    print(f"ell={l}: [sqrtG_Th Mq_Th + 2 sqrtG_Om Mq_Om]/l^6 = {pos:.4f}; "
          f"[sqrtG Mh]/l^8 = {floor:.4f}; (G_Th+2G_Om)/l^2 = {(T['G']+2*F['G'])/l**2:.2f}; "
          f"M_Th/l^5={T['M']/l**5:.4f} M_Om/l^6={F['M']/l**6:.4f}")
