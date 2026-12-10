# B08.5: bounded positive patch spectral majorants without low-band overshoot

For fixed \(0<w\le1/4\) and \(0<\epsilon<1/4\), there is an explicit polynomial \(P\) in \(y\in[0,1]\) with
\[
 \deg P=O(w^{-1}\log(1/\epsilon)),\qquad
 0\le P\le(1-\epsilon)^{-1},\quad
 P\ge1\ \text{on }[0,w^2],\quad
 P\le\epsilon/(1-\epsilon)\ \text{on }[4w^2,1].
\]
This replaces [the first positive patch majorant](b085_positive_patch_spectral_majorant_1812.md) when the latter's low-band amplification would mask a candidate phase margin.

Here is a constructive proof. Put \(t=2\arcsin\sqrt y\in[0,\pi]\), \(t_1=2\arcsin w\), \(t_2=2\arcsin(2w)\), and \(\theta_0=(t_1+t_2)/2\). On the \(2\pi\)-circle smooth the even indicator of \([-\theta_0,\theta_0]\) with the normalized nonnegative Fejér kernel
\[
 K_n(t)=\frac1n\left(\frac{\sin(nt/2)}{\sin(t/2)}\right)^2,
 \qquad \int_{-\pi}^{\pi}K_n(t)\frac{dt}{2\pi}=1 .
\]
For \(0<d\le\pi\) its circular tail is at most \(C/(nd)\) by the elementary sine lower bound. Both relevant portions of the circle are at distance at least \((t_2-t_1)/2\ge w\) from the step boundary. For \(n\ge C/w\) the convolution \(F\) is at least \(3/4\) for \(|t|\le t_1\) and at most \(1/4\) for \(|t|\ge t_2\), and \(F\in[0,1]\) everywhere. It is a real even trigonometric polynomial of degree at most \(n-1\), thus an ordinary real polynomial in \(\cos t=1-2y\).

For odd \(m\), use the binomial majority polynomial \(B_m(z)=\sum_{j>m/2}\binom mj z^j(1-z)^{m-j}\). It lies in \([0,1]\) on the whole interval; for \(z\le1/4\) it is at most \((\sqrt3/2)^m\) by the one-line exponential Markov bound at the optimizing Bernoulli tilt. The complementary bound for \(z\ge3/4\) follows from \(1-B_m(z)=B_m(1-z)\). Choose odd \(m=O(\log(1/\epsilon))\) giving error at most \(\epsilon\), and set \(P(y)=B_m(F(t))/(1-\epsilon)\). The monomial coefficient sum is \(e^{O(nm)}\): \(|\widehat F_k|\le1\), the shifted Chebyshev coefficient norm is exponential in degree, and the displayed binomial sum preserves the resulting exponential bound on composition.

On the actual Hermitian adjoint overlap this gives the Loewner inequalities
\[
 1_{[0,w]}(|A|)\preceq P(A^2)
 \preceq (1-\epsilon)^{-1}1_{[0,2w)}(|A|)
             +\epsilon(1-\epsilon)^{-1}I.
\]
They remain valid after compressing by the unmodified selected trial source \(Y_0\). For a strictly local computable upper bound use the same Wilson sign polynomial of depth \(J=O(\deg P+\log(1/\delta))\) as before and add at most \(\delta Y_0^*Y_0\) to the Gram. A Dirichlet patch buffer \(O(J\deg P)\) suffices without supposing a patch Wilson gap. This removes false certificate inflation on the deep soft band while retaining the physically real transition band \([w,2w)\). Compatibility of trial and full sources, the actual local sign margin, and native occurrence remain separate open checks. No score or gate change.
