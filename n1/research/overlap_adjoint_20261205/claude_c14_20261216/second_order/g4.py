# g_4(mu^2) = sum_z G_0(z)^2 = ((-Delta_0+mu^2)^{-2})(0,0) on Z^4 = int_0^inf s e^{-s mu^2} (e^{-2s} I_0(2s))^4 ds  (G(0) check at power 1)
import numpy as np
from scipy.special import i0e
from scipy.integrate import quad
f=lambda u,m2,k: np.exp(u)**k*np.exp(-np.exp(u)*m2)*i0e(2*np.exp(u))**4*np.exp(u)
G0=quad(lambda u: f(u,0.0,0), -30, 60, limit=500)[0]
print('G(0) = %.10f (gaussian_domination_gauge.md: 0.1549333902)'%G0)
for m2 in [1e-2,1e-4,1e-6,1e-8,1e-12,1e-16,1e-20]:
    g=quad(lambda u: f(u,m2,1), -30, np.log(60/m2), limit=2000)[0]
    print('mu^2=%.0e  g_4=%.6f  16 pi^2 g_4 - ln(1/mu^2) = %.5f'%(m2,g,16*np.pi**2*g-np.log(1/m2)))
