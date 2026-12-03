# Complete monotonicity across AP probe momenta is not a spectral positivity theorem

Use the exact fixed-index AP one-loop shape in [the all-probe note](one_loop_ap_all_probe_sign_and_overlap.md). Treat the time-summed formula as an interpolation in \(y=P^2>0\) **after** the periodic probe derivation. It agrees with the finite-AP shape at \(y=(2\pi j)^2\); no claim about using a nonperiodic momentum in the original loop sum is needed. Write \(F_z(y)=-\mathcal T(y,z)\) for the positive mass-induced stiffness loss, \(x_0=r^2,\ x_z=r^2+z^2,\ a_\iota=a(x_\iota),b_\iota=b(x_\iota)\).

A difference of two signed terms in the direct spin trace has the following exact decomposition:
\[
 \frac{\Delta_z\bar B}{y}
 =\frac{a_0+b_0-a_z-b_z}{y+4x_z}
  +\frac{4z^2 a_0}{(y+4x_0)(y+4x_z)}
  +\frac{4x_z(b_0-b_z)}{y(y+4x_z)} .
\]
All coefficients are nonnegative, since the previous derivative identity gives \((a+b)'<0,\ b'\le0\). This uses spatial permutation averaging, not extra averaging over the temporal clock. Normal convergence in \(y>0\) follows from the fixed-mass tails: the first coefficient is \(O_z(r^{-5})\) plus a thermal tail, the second numerator \(O_z(r^{-1})\), and the third exponential. Therefore \(F_z=2T_{\mathrm{adj}}\sum\Delta_z\bar B/y\) is the Laplace transform of a positive measure on \([0,\infty)\), every rational factor being a product of transforms of positive exponentials. For \(z\ne0\) all alternating derivatives are strict. For \(y_2>y_1>0\) the shared two-denominator form also yields
\[
 (y_1/y_2)^2 F_z(y_1)\le F_z(y_2)<F_z(y_1).
\]
This is a quantitative comparison between probes, without tuning each threshold independently.

Let \(A=4z^2,\ c=2T_{\rm adj}(1/4-a(z^2))>0\). The first summand at \(r=0\) alone contributes \(c/(y+A)\). The Hankel determinant at \(y,y+h,y+2h\) is a double integral of a nonnegative squared difference, so restricting the Laplace measure to that zero-mode component yields
\[
 F_z(y)F_z(y+2h)-F_z(y+h)^2
 \ \ge\ \frac{c^2h^2}{(y+A)(y+h+A)^2(y+2h+A)} \ >0 .
\]
This applies to actual periodic probe indices \(j=1,5,7\), whose squared values form the arithmetic progression \(1,25,49\) times \(4\pi^2\).

Do not upgrade this to Stieltjes positivity or an interacting AP transfer Gram. For \(0<|z|<2\pi\), the free partial-fraction representation for the \(r=0\) term of \(F_z/(2T_{\rm adj})\) is \(1/(4y)-a(z^2)/(y+A)\). All nonzero spatial modes are analytic near \(-A\) by the same normally convergent shell bounds. Therefore the continued \(F_z\) has strictly **negative** residue at \(y=-A\). A Stieltjes transform \(\int d\rho(s)/(y+s)\) of a nonnegative measure cannot have that isolated pole with negative residue (its residue is the atom). The Euclidean probe-shape inequalities concern the particular mass subtraction of the one-loop gauge Hessian and do not give the separated odd norm or the full signed Ward estimate.
