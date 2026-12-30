import numpy as np
from scipy.integrate import quad
g=2**-0.5; d=4
for frac in [0.5,0.25]:
    b=frac*g; alpha=np.log(1+b/d)
    J=quad(lambda t:1/(np.sqrt(g*g+t*t)-b)**2,-np.inf,np.inf)[0]
    print(f"b={frac}g={b:.5f} alpha={alpha:.6f} J(b)={J:.5f} J/pi={J/np.pi:.5f} c_F1=4J/pi={4*J/np.pi:.5f} coth^4(alpha)={1/np.tanh(alpha)**4:.1f}")
print("M_min: 4800*9pi^2/5 =",4800*9*np.pi**2/5)
print("27/5 check (9pi^2/5)*(3/pi^2)=",9*np.pi**2/5*3/np.pi**2," (9pi^2/5)*(1/pi^2)=",9/5)
print("4-27/5=",4-27/5)
print("1/28800*6 =",6/28800," =1/",28800/6)
