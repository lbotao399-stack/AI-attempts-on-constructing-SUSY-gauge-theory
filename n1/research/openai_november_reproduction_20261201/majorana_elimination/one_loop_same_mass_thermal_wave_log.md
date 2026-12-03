# Same bare-mass trajectory: the thermal one-loop wave logarithm

Use the same adjoint color \(C_A=2\), original Wilson–Majorana stencil, covariant gauge \(\xi\), periodic gauge loop grid with zero removed and external AP momentum \(p=(\pi/N,0,0,0)\) as in the [one-loop scalar calculation](one_loop_running_mass_log_correction.md). Let \(Z^{(1)}_{N}(m,\xi)\) denote the coefficient of \(g^2 i\gamma_0 p_0\) in the gamma-vector projection of the one-loop amputated inverse (subtract the tree term). For \(|m|\le1/2\),
\[
 Z^{(1)}_{N}(m,\xi)=
 \frac{C_A\xi}{8\pi^2}\log\frac1{|m|+1/N}+O_\xi(1).
\]
The same calculation at \(m=0\) gives the infrared cutoff \(N^{-1}\), not \(g_N^2\). At \(m=-b/\beta_N\) with \(b>0\) fixed and \(g_N^2=4/\beta_N\), the bare wave correction is \(C_A\xi\log\beta_N/(2\pi^2\beta_N)+O_\xi(1/\beta_N)\). This is a gauge-dependent perturbative input on the same bare trajectory as the mass logarithm, not a full Ward or interacting wavefunction normalization. In Landau gauge \(\xi=0\) the displayed logarithm is absent.

Here is the logarithmic extraction. With \(r=|k|,\ n=k/r,\ q=k+p\) in a fixed small ball, take the two linear vertices \(\gamma_\mu,\gamma_\nu\), the gluon covariance \([\delta_{\mu\nu}-(1-\xi)n_\mu n_\nu]/r^2\), and the continuum leading spinor inverse \((m-i\gamma\cdot q)/(m^2+q^2)\). The vector part of the actual order-\(g^2\) exchange carries a plus sign after the amputated inverse subtraction and adjoint generators are combined. Its continuum expression with \(C_A\) suppressed is
\[
 \frac{i\{(1+\xi)\gamma\cdot q+2(1-\xi)(n\cdot q)\gamma\cdot n\}}
      {r^2(m^2+q^2)} .
\]
Indeed \(\sum_\mu \gamma_\mu\gamma\cdot q\,\gamma_\mu=-2\gamma\cdot q\), and \((\gamma\cdot n)(\gamma\cdot q)(\gamma\cdot n)=2(n\cdot q)\gamma\cdot n-\gamma\cdot q\). The continuum scalar numerator gives no vector contribution. The actual Wilson replacement changes the first \(p\)-derivative by \(O_\xi(r^{-3})\) including the gauge covariance: the inverse difference is \(O(r^2/(m^2+r^2))\), its first derivative is \(O(r^{-1})\), and the vertex and transverse-projector corrections supply at least one power of \(r\) (or a bounded vertex derivative). This error is integrable uniformly in \(m\) on the grid. The tadpole first \(p\)-derivative is also integrable. These estimates use \(|p|\le r/2\) and \(\sigma(D_m(k+p))\ge cr\) on nonzero gauge momenta.

The vector projection at \(p=0\) vanishes in the exact grid sum by simultaneous inversion of the time and spatial momenta. Replacing the finite difference divided by \(p_0\) by the derivative at zero costs \(O_\xi(1)\): the second \(p\)-derivative of the unsummed exchange is bounded by \(C_\xi r^{-5}\), and \(|p|\sum r^{-5}/N^4=O(1)\) by four-dimensional shell counting. Spatial components vanish by spatial reflection. Cubic (four-axis) symmetry of the ball on the **gauge** grid gives the exact angular average of \(n_0^2\) equal to \(1/4\) with every radial weight. The derivative coefficient on that averaged grid is thus
\[
 \frac{\xi}{r^2(r^2+m^2)}
 +\frac{(3-\xi)m^2}{2r^2(r^2+m^2)^2}.
\]
The second term contributes \(O_\xi(1)\) (integrate \(m^2r/(m^2+r^2)^2\) or use the shell count). The first term sums to its radial integral cut off at \(c/N\) plus \(O_\xi(1)\): its gradient is \(O_\xi(r^{-5})\), so the \(1/N\) cell error beyond the origin cells costs a bounded constant. The radial logarithm has surface factor \(1/(8\pi^2)\). This keeps the allowed external momentum of the finite AP lattice and separates the mass scale from the thermal cutoff without an on-shell assumption.
