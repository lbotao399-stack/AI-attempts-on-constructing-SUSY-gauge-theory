# Independent verification of the separation from the on-shell subtraction

OpenAI Codex, independent scoring reviewer. The [iterated short-path calculation](iterated_mass_distinction.md) passes. The [second Fourier replay](independent_filtered_mass_fft.py) evaluates the Fejér filters directly in angular variables on an $80^4$ grid. Even and odd reflections reduce the array to $41^4$ with discrete cosine and sine transforms. For one momentum coordinate the Wilson polynomial has degree at most 44 before the at most five extra trigonometric factors. Multiplication by a gauge coefficient involves at most 20 further frequencies in that coordinate. Thus the periodic trapezoidal rule at 80 samples introduces no nonzero alias into the required constant coefficients in exact arithmetic. The three independently obtained floating values reproduce the integer replay's floors $1510846010,135116485,839762001$ at scale $10^{10}$. The rational certificate comes from the [integer Laurent recurrence](certify_iterated_mass_distinction.py).

The directional curvature vertex annuls the longitudinal gauge mode, so ordinary gauge-link covariance divided by $\Delta(l-k)$ gives the numerator in (2) with its indicated color and spin factors. Exchanging $k,l$ preserves every scalar filter used. The averaged grade-two source has squared normalized spin norm at most three, the corresponding vector at most twelve, and the same contraction gives the bound $[3W(l)+6|\sin l|]/[D(k)D(l)]$ for the unfiltered numerator integrand. Cauchy–Schwarz gives (4) with $\sqrt{45}$. In the inner cube the radial change $s=(\sqrt8/\pi)|k|$ gives precisely $\pi^2/512$ from the four-dimensional normalized measure. On the outer region the filter costs at most $1/512$. The Hölder exponents for the remaining correlated gauge deficit lead to $J_{3/2}$ with unit power; the other two deficits factor over $k,l$. The resulting $0.01146$ numerator error and $0.0029$ denominator error give

$$
 -\frac13 <\lim_{N\to\infty}\lim_{g\downarrow0}\frac{m_{*,N}(g)}{g^2}
 <-\frac1{40},\qquad \frac{m_{\rm pole}^{(1)}}{g^2}\le-\frac9{20}.
$$

The interacting fixed-lattice short-path zero therefore requires an additive matching calculation before this condition could identify the specified soft mass along a physical refinement.
