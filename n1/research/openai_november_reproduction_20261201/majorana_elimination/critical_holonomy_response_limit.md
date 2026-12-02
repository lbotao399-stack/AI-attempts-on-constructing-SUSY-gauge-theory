# The first compact logarithmic correction on the critical mass scale

Use the original Ward ratio and the coefficient $\ell_N$ of [the fixed-period expansion](holonomy_ward_response.md). Put $h=1/N$ and $m=\mu h^4$, the mass window of the [ordered simple root][root]. For every fixed $M$ the following limit exists and is independent of $\mu$, uniformly for $|\mu|\le M$:
$$
 \lim_{\substack{N\to\infty\\3\mid N}} N^4\ell_N(\mu/N^4).
 \tag{1}
$$
In particular the first logarithmic displacement of the bare simple root is $O(N^{-4})$. At each fixed period it equals $-\ell_N(m_N^{(0)})/\partial_m\mathfrak m_N^{(0)}(m_N^{(0)})$ before multiplication by $1/\log(4/g^2)$. The ordered derivative tends to one on this window by the compact $C^1$ physical-window theorem. The cutoff-dependent remainder in the actual compact expansion still has to be controlled at $g^2=K/\log N$.

## The scalar part of the Wilson pole

Use the two-vectors $C_N,S_N,T_N$ of the [paired flat expansion][flat]. They are the original full, centered-supercurrent and centered-mixing-current rows after scaling by $N^4,N^5,N^5$ respectively, including the flat Pfaffian ratio for the noncentral rows. Their first and second components use the identity and temporal-gamma projections. Traces of an odd number of Euclidean gamma matrices vanish. Thus $C_1,S_2,T_2$ require the scalar part of the Wilson propagator. The temporal contact at the source from its scalar numerator drops out at all three separated clocks.

Write $W_s=\sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)$, $b=1+m+W_s$ and $E_f$ for the temporal gluino energy. The separated scalar pole $A_f=b-\cosh E_f$ satisfies exactly
$$
  2b A_f=2m+(m+W_s)^2+
      \sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)^2.
 \tag{2}
$$
For shifted spatial momentum $k=h x$ this gives $|A_f|\le C_M h^4(1+|x|)^4$ on the centered zone. At fixed $x$,
$$
 h^{-4} A_f\longrightarrow \mu+L_x,\qquad
 L_x=\frac{|x|^4+\sum_{i\;\mathrm{spatial\ axes}}x_i^4}{8}.
$$
In this display convergence means that the difference tends to zero uniformly in $|\mu|\le M$.

At the three separated clocks the scalar temporal Green kernel carries at most one inverse power of $h$. More precisely multiply by its possibly vanishing fermion winding factor first, as in [equation (10)][flat]. The resulting $h$ times the kernel and any fixed number of its scaled time derivatives are bounded by a polynomial in $1+|x|$ times $e^{-c|x|}$ for the nonzero integer modes; they stay bounded in the exceptional low mode. The remaining Pfaffian product, the scaled clover covariance and the corresponding centered-difference bounds are those of the same calculation. The fermion kernel stays regular after clearing even at a zero of the flat determinant. Therefore the three selected components are $O_M(h^3)$ uniformly in the twist, including the Pfaffian. In a small ball at the central twist the antiperiodic kernel is uniformly regular without clearing. A radial derivative of (2) for $x=2\pi n+\theta_s$ has the same $h^4$ bound with a polynomial in $1+|x|$. The scaled charged low clover has a regular radial continuation along every direction; the remaining modes and their derivatives have the summable exponential bounds. Thus the paired radial error for each of these three components is $O_M(h^3r(1+|\log r|))$, using the central modulus of the Pfaffian product at $r=|\theta|$.

The angular directional limit has its full compact row as spherical mean. Integrating the paired radial error against $dr/r$, and using the uniform flat density estimates outside a central ball, shows that the three logarithmic row coefficients are also $O_M(h^3)$. Their harmonic terms obey the same bound by (2) at spatial momentum zero. The other three scaled rows and their coefficients are bounded. The compact determinant $\det(C,T)$ is bounded away from zero on the stated window. Differentiating $-h\det(S,T)/\det(C,T)$ in these six increments now proves $|\ell_N(\mu h^4)|\le C_M h^4$.

## The massless winding density

For a charge-one spatial mode write $x=2\pi n+\theta_s$, $q=|x|$, where $n\in\mathbb Z^3$ is its momentum label. In the product $W_N P_N(\theta,m)/P_N(0,m)$, the non-winding exponent is the difference of shifted and unshifted spatial sums of $2N(\log b+E_f-E_g)$, with $E_g$ the gauge energy. At $m=0$ subtract the smooth periodic function $\log b$. The two positive energies have the same first order term $|k|$ near the origin; their difference has derivatives of order $j$ bounded by $C_j |k|^{3-j}$. Indeed in polar coordinates $k=\rho u$ the squared energies are $\rho^2$ times smooth even radial factors with central value one and bounded angular derivatives, by their lattice dispersion formulas. A dyadic cutoff and seven integrations by parts therefore bound the nonzero Fourier coefficients of the difference by $C(1+|l|)^{-6}$ for Fourier index $l$. The shifted sums select indices $Nl$, giving a total exponent $O(N^{-2})$ at zero mass.

For the change to $m=\mu h^4$, the derivative of $\log b+E_f$ is $(1+A_f/\sinh E_f)/b$ off its exceptional spatial point. It is bounded because $\sinh^2 E_f-A_f^2=\sum_{i\;\mathrm{spatial\ axes}}\sin^2 k_i$. Along the mass interval its spatial gradient is at most $C_M(1+|k|^{-1})$ near the origin away from $|k|\le 10h$, and uniformly bounded off a fixed small ball. This follows by differentiating the quotient, using $\sinh E_f\ge c|k|$ near zero there and bounded first derivatives of $A_f,E_f$. The exceptional $O(1)$ cells contribute a bounded amount to the difference of the derivative sums. On the other cells the shift of size at most $\sqrt3\pi h$ costs at most $C_M h(1+|k|^{-1})$ per mode after enlarging the exceptional ball by this shift. Summation costs $O_M(N^2)$. Integration in mass and multiplication by $2N$ give an $O_M(N^{-1})$ change. Hence the non-winding exponential tends to one uniformly on the cube.

The limiting density is consequently
$$
 \left[
 \frac{\displaystyle\prod_{n\in\mathbb Z^3\;\mathrm{momenta}}
    \frac{1+2\cos\theta_0\, e^{-q}+e^{-2q}}
          {1-2\cos\theta_0\, e^{-q}+e^{-2q}}}
 {\displaystyle 4\prod_{n\in\mathbb Z^3\setminus\{0\}\;\mathrm{momenta}}
      \frac{(1+e^{-|2\pi n|})^2}{(1-e^{-|2\pi n|})^2}}
 \right]^2 .
 \tag{3}
$$
The central gauge zero was omitted, and the central zero-spatial fermion winding is four. The product uses both charged Majorana colors against the charged gauge modes. Its tail converges absolutely away from the central point; the paired prescription applies at the center. At the isolated gluino resonance the cofactor formula with one winding factor removed is continuous.

## Integral for the common limit

In the spin normalization of the [finite-period rows](holonomy_ward_response.md), both massless full-spin readings per color and per shifted mode, divided by $h$, have limit
$$
 2q(e^{-2q/3}+e^{-4q/3})
 \frac{1-e^{-2q}}
 {(1-e^{-2q})^2+4e^{-2q}\sin^2\theta_0}.
 \tag{4}
$$
Indeed the leading electric and magnetic weights are both $2h^2q^2$. In the full spin contraction the two opposite-direction pairs cancel and the two equal-direction pairs give (4) after taking their real parts. The separate neutral zero-spatial-momentum reading is $3/2$ in these units. Let $\beta_\chi$ be the original ordered critical shift, the sum of $L_{2\pi n}$ times the neutral readings divided by their sum, including this zero in the denominator. This is [the coefficient in the ordered root][root].

The modewise continuum identity $S_2(z)=-z C_2(z)$ holds for scaled physical mass $z=Nm$ at each opposite pair of momenta and its twisted thermal phases. The coefficient of the unit scalar pole in $S_2$ at $z=0$ is therefore the negative massless $C_2$ mode. Equation (2) replaces that unit coefficient by $\mu+L_x$ in $S_2/h^3$. The multiplicative temporal kernels converge to the same ones, including the centered derivative, by their two images. The common conversion from the full-spin reading (4) to $C_2$ cancels in the ratio. Also $S_1$ and its logarithmic coefficient tend to zero by the same massless continuum identity and the paired estimate. Thus $T_1$ cancels from the leading differentiated ratio, as follows directly by expanding $-\det(S,T)/\det(C,T)$. The entire contribution of $\mu$ is proportional to $C_2$ at each twist and cancels from the ratio derivative. At the central spatial mode the harmonic changes to the massless electric and magnetic readings in the full spin have equal magnitude and opposite signs, and $L_0=0$. The separate universal harmonic ratio coefficient hence vanishes at this order.

To evaluate (1), sum $(L_x-\beta_\chi)$ times (4) over all shifted spatial momenta, multiply by $2/3$ for the two charged colors, and divide by the sum of all neutral readings. Multiply by (3) and integrate with $4\,d^4\theta/|S^3|$ in the paired central prescription. The neutral centered moment is exactly zero by the definition of $\beta_\chi$. At each nonexceptional twist the limits just taken are uniform for bounded $\mu$. The nonzero spatial kernels have a common summable exponential majorant. After the angular central subtraction the scaled radial error from the first section is bounded by $C_M(1+|\log r|)\,dr$. Away from the center the cleared kernels bound every term including at the antiperiodic resonance. Dominated convergence, also applied along any sequence $|\mu_N|\le M$, proves (1) and its uniformity.

At tensor orders 8 and 10, truncating the spatial integer momentum cube at coordinate bounds 12 and 13 respectively, the computed values of (1), rounded to six decimal places, were $399.980834$ and $399.980837$. [Quadrature of (3)–(4)](limiting_holonomy_ward.py). [A tensor Gauss error bound and outward node evaluation now prove that the full integral is strictly positive](limiting_ward_integral.md). Distinct internal OpenAI Codex AI reviewer `scope_review` checked the scalar projection, cleared winding, radial bounds and cancellation of $\mu$ from the full coefficient.

[flat]: ../../stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md
[root]: ../../stage45_ordered_physical_ward_20261128/ordered_ward_next_coefficient.md
