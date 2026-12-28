# A quantitative negative sector in the original N=432 Wilson measure

Human operator: Guo Shaoyang. Derivation: ChatGPT, GPT-6 Astra Pro, /root.
Input: main e071c72aa4c73ff5faa50a160e38365ca1f70cc9 and its
stage45_wilson_homogeneous_sign_20261128 certificate. This is a finite-regulator
lower bound on the negative sector, not an upper bound and not a limit theorem.

## Fixed original field and a whole mass interval

Use exactly the rational homogeneous links, charge convention, original adjoint
Wilson stencil and antiperiodic temporal seam of
[the inherited certificate](../../../stage45_wilson_homogeneous_sign_20261128/homogeneous_negative_pfaffian.md).
Set
\[
 N=432,\quad V=N^4,\quad
 t_0=9820671690445/10^{17},\quad
 \gamma=9/10^{14},\quad \varepsilon=\gamma/32,\quad h=\gamma/4.
\]
The certificate tests the 34 remaining Hermitian Fourier symbols at shifts
\(\pm10^{-13}\), with rational phase error smaller than \(12\,10^{-24}\).
All other blocks are excluded by positive Hermitian-part lower bounds.
The new replay computes the smallest such discarded-block margin, including
the outside-of-index-box bound; each is larger than \(10^{-13}\). Hence
\[
 \sigma_{\min}D_W(-t_0,U^0)
 \ge 10^{-13}-12\,10^{-24}>\gamma .
 \tag{1}
\]
This uses all momenta. It does not diagonalize the full \(12N^4\) matrix.

For every fundamental link, take the same operator-norm ball
\(\|U_e-U_e^0\|<\varepsilon\). A change of fundamental link by at most
\(\varepsilon\) changes its adjoint transport by at most \(2\varepsilon\).
In each Wilson direction the two spin projectors are orthogonal, so the
corresponding combined forward/backward transport changes in norm by at most
\(2\varepsilon\), not twice that. Thus
\[
 \|D_W(-t,U)-D_W(-t_0,U^0)\|
 \le 8\varepsilon+|t-t_0|\le\gamma/2
 \quad (|t-t_0|\le h).                                      \tag{2}
\]
The product of these small group balls and this mass interval is connected.
The calibrated real Pfaffian stays strictly negative throughout, and
\[
 |p(-t,U)|\ge(\gamma/2)^{6V}.                                \tag{3}
\]
The interval remains within \(0<t<1/5184\). This is an explicit interval in
the allowed bare-mass window; it is not an identification with any tuned root.

## Actual interacting gauge mass

Use normalized Haar measure on every link and the unchanged Wilson action
\[
 S_g(U)=\sum_p(1-\tfrac12\operatorname{Tr}U_p),\qquad
 w_\beta(U)=e^{-\beta S_g(U)},\quad \beta=4/g^2.
\]
Let \(\eta=3/20000\). The inherited exact plaquette bound is
\(\|I-U_p^0\|<\eta\). The product telescoping estimate and (2)'s link balls give
\[
 S_g(U)\le3V(\eta+4\varepsilon)^2 .                          \tag{4}
\]
For an SU(2) Haar link, the ball above has mass at least
\(\varepsilon^3/12\). Indeed the radial density is
\(2\sin^2\theta/\pi\); the angular interval \(0\le\theta\le\varepsilon\)
lies inside the operator ball, and
\(\sin\theta\ge2\theta/\pi\), \(\pi^3<32\).
There are exactly \(4V\) links. Therefore the original negative Pfaffian
integral, for every \(t\in[t_0-h,t_0+h]\), satisfies the explicit bound
\[
 I_-(t,\beta):=\int(-p(-t,U))_+w_\beta(U)dU
 \ge e^{-3\beta V(\eta+4\varepsilon)^2}
       (\gamma/2)^{6V}(\varepsilon^3/12)^{4V}
 =:\mathcal L(\beta)>0 .                                   \tag{5}
\]
No gauge probability is inferred from an action value alone: (5) includes
the product Haar volume, Pfaffian amplitude, and gauge action.

For \(t<4\), the literal Wilson sum gives
\(\|D_W(-t,U)\|\le8-t\). Since \(w_\beta\le1\),
\(Z_{\rm abs}(-t)\le(8-t)^{6V}\). Writing \(t_{\min}=t_0-h\),
the true absolute-Pfaffian probability obeys, uniformly on the interval,
\[
 q_-:=\frac{I_-(t,\beta)}{Z_{\rm abs}(-t)}
 \ge e^{-3\beta V(\eta+4\varepsilon)^2}
    \left(\frac{\gamma}{2(8-t_{\min})}\right)^{6V}
    (\varepsilon^3/12)^{4V}
 =:\ell(\beta)>0 .                                         \tag{6}
\]
The inherited positive thermal trace at \(m>-1\) gives \(Z(-t)>0\), so
\(q_-<1/2\) and
\[
 Z_{\rm abs}(-t)/Z(-t)=(1-2q_-)^{-1}
 \ge(1-2\ell(\beta))^{-1}>1.                                \tag{7}
\]

This is a quantitative obstruction to an *exact* positivity or TV=1 claim
at this finite regulator. The bound is extremely small. It gives no useful
upper bound on \(q_-\), no lower bound on the true average sign uniform in
volume, and no statement that total variation diverges. No independent-copy,
tiling, or thermodynamic inference is made. Zeros and saturated coefficients
outside the displayed open set stay in the original integral and in the
companion source theorem; this calculation removes none of them.

## Executed certificate

Run from any directory:
\[
 \texttt{python3 -I -B verify\_negative\_neighborhood.py}.
\]
The verifier reruns the original 34 inertia checks and the rational
discarded-block margins, then checks all new constants, link/mass perturbation
budgets and exact exponents. Decimal logarithms are reported only to show the
size of (6); all claims rely on the rational/analytic inequalities above.
