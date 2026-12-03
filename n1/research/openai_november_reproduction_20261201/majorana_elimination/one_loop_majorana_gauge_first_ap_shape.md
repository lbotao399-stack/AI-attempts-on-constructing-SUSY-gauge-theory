# Majorana transverse threshold at the first periodic probe on the AP torus

Consider the [same mass-subtracted transverse Hessian](one_loop_majorana_gauge_threshold.md), but now keep probe index \(j\ge1\) **fixed**, \(p_0=2\pi j/N\), and take \(Nm\to z\). The internal fermion mesh is AP, so the sum on the rescaled momentum region does not become the infinite-volume spatial integral. Set \(P=2\pi j\), \(\mathbf v=2\pi\mathbf n\) for \(\mathbf n\in\mathbb Z^3\), \(w=v_1\), and \(u_z=\sqrt{|\mathbf v|^2+z^2}\). In the \(-\log\operatorname{Pf}\) and \(T_{\rm adj}\) conventions of the preceding note, the limit of the mass-and-momentum double difference divided by \(p_0^2\) is
\[
 -\frac{2T_{\rm adj}}{P^2}\sum_{\mathbf n\in\mathbb Z^3}
       [B_P(u_z,w)-B_P(u_0,w)]
\]
where
\[
 B_P(u,w)=
 -\frac{P^2(u^2-w^2)\tanh(u/2)}{2u^3(P^2+4u^2)}
 -\frac{w^2\operatorname{sech}^2(u/2)}{4u^2},
 \qquad B_P(0,0)=-1/4 .
\]
This is an actual finite-AP shape of a perturbative matched difference. It does not determine the original signed stiffness when the bulk gauge field fluctuates.

To justify the scaling limit keep the same even temporal probe inversion. In the outer part \(r=|k|\ge M/N\) a mixed mass and quadratic external-momentum derivative bounds the double difference divided by \(p_0^2\) by \(C|m|r^{-5}\), giving total \(O_z(M^{-1})\). The quadratic link term is momentum-independent and cancels. In the fixed rescaled ball \(Nk\le M\), every rescaled AP mode converges term by term to the Dirac trace, with rescaled temporal momenta \(v_0=2\pi(n_0+1/2)\). There is no zero since \(P\) is periodic. Mode weights \(N^{-4}\) cancel the \(N^2\) from the two inverse kernels and \(N^2\) from \(p_0^{-2}\). Let \(M\) grow only after this convergence. The continuum double-difference modes are absolutely summable with the even continuation, so the following time contraction may be performed first.

Let \(A=v_0^2+u^2,\ A'=(v_0+P)^2+u^2\). The spin-trace numerator divided by four is \((A+A')/2-P^2/2-2w^2\). Subtraction of its zero-external-momentum value gives the time sum divided by four:
\[
 2w^2\sum A^{-2} -(P^2/2+2w^2)\sum (AA')^{-1}.
\]
At integer periodic \(j\), partial fractions and the shift \(n_0\mapsto n_0+j\) give \(\sum(AA')^{-1}=2\sum A^{-1}/(P^2+4u^2)\). The odd single-denominator terms vanish in the symmetric sum. The AP scalar sum \(\sum A^{-1}=\tanh(u/2)/(2u)\) follows by alternating continuum thermal images of the one-dimensional massive Green kernel, and \(\sum A^{-2}=-(2u)^{-1}\partial_u\sum A^{-1}\). This yields \(B_P\) above. Multiplying the spin factor four by the Majorana color contraction \(-T_{\rm adj}/2\) fixes the displayed sign and normalization.

For an explicit spatial cutoff error, at \(u\ge|\mathbf v|\ge2\pi\), differentiation in \(u^2\) gives
\[
 |\partial_{u^2}B_P(u,w)|\le (9P^2/16+5)u^{-5}.
\]
For the rational term use \(0\le w^2\le u^2\), \(P^2+4u^2\ge4u^2\) and the derivative \(\partial_{u^2}\tanh(u/2)\le e^{-u}/u\); for the thermal term use \(\operatorname{sech}^2(u/2)\le4e^{-u}\) and bounded \(u^3e^{-u},u^4e^{-u}\). Counting sup-norm shells (\(24s^2+2\) points at distance \(s\)) gives an absolute omitted shape tail at cutoff \(\|\mathbf n\|_\infty\le M\) of
\[
 \frac{2T_{\rm adj}}{P^2}(9P^2/16+5)\,\frac{13z^2}{(2\pi)^5 M^2}.
\]
A streamed double-arithmetic replay at \(j=1,T_{\rm adj}=2,M=50\) gives partial sums \(-0.001202480059,\ -0.004368358696,\ -0.012739529323,\ -0.024638781597\) for \(z=0.5,1,2,4\), respectively. Their analytic spatial tails are bounded by \(3.660\,10^{-7},\,1.464\,10^{-6},\,5.856\,10^{-6},\,2.343\,10^{-5}\); the partial-sum arithmetic is not an outward interval replay. The comparison keeps the mass and thermal scales together rather than replacing the first periodic probe by the continuum threshold with infinitely fine rescaled time.
