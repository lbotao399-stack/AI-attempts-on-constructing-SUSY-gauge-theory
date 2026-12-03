# Local Majorana mass insertion in the same thermal exchange graph

Keep the original one-loop scalar \(c_{W,N}(m,\xi)\) with periodic gauge momenta (zero removed), external AP momentum \(p_0=\pi/N\), and \(C_A=2\). Differentiation of the **actual finite grid** with respect to the bare valence mass gives
\[
 \partial_m c_{W,N}(m,\xi)=K_\xi\log\frac1{|m|+N^{-1}}+O_\xi(1),\qquad
 K_\xi=\frac{C_A(3+\xi)}{8\pi^2},
 \quad |m|\le\tfrac12.
\]
This gives uniform information on the derivative of the [running-mass logarithm](one_loop_running_mass_log_correction.md); differentiating its \(O(|m|)\) remainder would not by itself prove this statement.

The tadpole is independent of mass. The derivative of the native exchanged spinor propagator is exactly \(-D_m^{-2}\), with the original two midpoint vertices and AP momentum shift. For each nonzero gauge momentum \(k\) let \(r=|k|\) near the origin. The resolvent bound for \(q=k+p\) is \(C/\sqrt{m^2+r^2}\) since \(|p|\le r/2\). Relative to the continuum propagator, its difference is \(O(r^2/(m^2+r^2))\) from the Wilson and sine remainder. Thus the difference of squared inverses is \(O(r^{-1})\); multiplying by the gauge propagator and accounting for vertex errors \(O(r)\) costs only \(O_\xi(r^{-3})\), summable uniformly on the four-dimensional grid. For the continuum term, moving \(p\) to zero costs \(O(|p|r^{-5})\) per integrand, summing to \(O(1)\). This step estimates the actual AP sum rather than replacing its external momentum in the definition.

At \(p=0\), the continuum scalar trace of the undifferentiated exchange, with adjoint factor removed, is \((3+\xi)m/[r^2(r^2+m^2)]\): the transverse-plus-longitudinal contracting trace is \(4-(1-\xi)\). Its exact derivative is \((3+\xi)\{1/[r^2(r^2+m^2)]-2m^2/[r^2(r^2+m^2)^2]\}\). The second term is uniformly \(O(1)\) after summation by the four-dimensional shell count; the first sums to the radial integral outside radius \(c/N\) with error \(O(1)\). For example its gradient is at most \(Cr^{-5}\), so the grid-cell displacement error multiplies \(\int_{c/N}^1 r^{-2}dr\) by \(O(N^{-1})\). The radial surface factor is \(1/(8\pi^2)\).

**One specifically normalized two-loop subgraph.** Inserting a local inverse-mass shift \(\delta m\,I\) on the inner spinor in this exchange changes its first-order contribution by \(g^2\delta m\,\partial_m c_{W,N}\); the sign is fixed by \(\partial_m D_m^{-1}=-D_m^{-2}\). For the local momentum-independent part of the one-loop self-energy, \(\delta m=g^2 c_W\), its order-\(g^4\) logarithm is therefore \(+g^4 c_W K_\xi\log[1/(|m|+N^{-1})]\). Along \(m\asymp-g^2,\ g^2=4/\beta_N\), it combines with the explicit one-loop mass-dependent logarithm into
\[
 g^2 K_\xi(m+g^2 c_W)\log(1/|m|).
\]
For the leading cancellation \(m=-g^2c_W+o(g^2)\) this combined leading logarithm is \(o(g^4\log(1/g^2))\). This is an identity about a specified matched subgraph, not permission to omit other two-loop insertions, compact zero-mode effects, contact terms, or the gauge-to-physical comparison. In particular expanding the one-loop expression at its bare negative mass without this local insertion would leave a spurious uncanceled logarithm **for this pair of terms**.
