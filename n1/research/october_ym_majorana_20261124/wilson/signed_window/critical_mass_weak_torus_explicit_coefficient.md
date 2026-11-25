# Explicit coefficient of the signed weak-torus Ward zero

At the thermal time fraction $\theta=1/3$, the [leading displacement of the original PR 75 zero](critical_mass_weak_torus_displacement.md) has the following certified interval on its sufficiently weak tori:

$$
 -768.948026678251 < \lim_{N\to\infty} N^4m_{*,N}
                            < -768.948026678250 .                       \tag{1}
$$

To evaluate the reflected mass weight at zero continuum mass, put $q=2\pi k$ for a nonzero spatial integer Fourier mode $k\in\mathbb Z^3$ and $r=|q|$. In an orthonormal frame along $q$ the Maxwell photon has two transverse polarizations. A change of frame is permitted inside each rotationally covariant continuum spin trace. At $0<\theta<1$ the periodic and antiperiodic massless scalar Green factors are respectively

$$
 B=\frac{\cosh[(1/2-\theta)r]}{2r\sinh(r/2)},\qquad
 F=\frac{\sinh[(1/2-\theta)r]}{2r\cosh(r/2)} .                       \tag{2}
$$

Take $q$ along axis $3$ and the photon polarization along axis $1$. Its electric and magnetic blades are $\Gamma_{01}$ and $\Gamma_{31}$ with their consistent curvature signs. The $2\times2$ curvature contractions in this order are $-r^2B,-ir B',-ir B',r^2 B$ in row-major order, with the prime denoting $\partial_\theta$. Here $B''=r^2B$ at separated times, and the longitudinal electric covariance at nonzero spatial momentum has only a contact. The gluino at the opposite momentum has propagator $-\gamma_0 F'+i r\gamma_3 F$. For $\mu,\nu,\lambda\in\{0,3\}$ the barred blade and the normalized spin trace give

$$
 -\tfrac14\operatorname{tr}(\gamma_0\Gamma_{\mu1}\gamma_\lambda\Gamma_{\nu1})
       =-\tfrac14\operatorname{tr}(\gamma_0\gamma_\mu\gamma_\lambda\gamma_\nu).
$$

For the time numerator the $00,33$ entries equal $-1,+1$; for the spatial numerator the $03,30$ entries both equal $-1$. Thus one polarization contributes $-2r^2(BF)'$. Both transverse polarizations give the mass-projection summand, in common original color and clover units,

$$
                C_{2,k}(\theta,0)=2r\frac{\cosh[(1-2\theta)r]}{\sinh r}
                     \quad (k\ne0).                                  \tag{3}
$$

For $k=0$ each of the three electric planes has covariance one on nonconstant temporal modes and $1/3$ on the constant mode. At separated times this gives $-2/3$; the three magnetic planes have only their constant covariance $1/3$. The antiperiodic zero-spatial-momentum gluino is $\gamma_0/2$. The reflected spin traces give opposite signs for the electric and magnetic blades and hence

$$
              C_{2,0}(\theta,0)=3\left(\frac13+\frac16\right)=\frac32.
$$

A common field or color factor on all $C_{2,k}$ cancels from the displacement. In these units its exact value is

$$
 -\frac{\displaystyle \sum_{\substack{k\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ Fourier\ modes}}}
     \left(r^4+\sum_{\substack{i=1,2,3\\\mathrm{spatial\ directions}}}q_i^4\right)
                2r\,\cosh(r/3)/\sinh r}
      {\displaystyle 8\left[\frac32+
        \sum_{\substack{k\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ Fourier\ modes}}}
                2r\,\cosh(r/3)/\sinh r\right]} .                      \tag{4}
$$

The [outward-rounded replay](verify_weak_torus_rc_displacement.py) sums the integer cube $\max_i|k_i|\le18$ before bounding the positive omitted parts separately. On shell $j=\max_i|k_i|\ge19$ one has $2\pi j\le r<12j$, multiplicity $24j^2+2\le26j^2$, and $\cosh(r/3)/\sinh r\le3e^{-2r/3}<3\,50^{-j}$. Thus the denominator tail before the overall factor $8$ is bounded by the sum of $2000j^3 50^{-j}$, the numerator tail by that of $80000000j^7 50^{-j}$. Successive terms have ratio at most $1/25$ in both bounds. Interval evaluation of (4) gives (1). The physical logarithmic running is outside the proved coupling thresholds of the weak-torus result.
