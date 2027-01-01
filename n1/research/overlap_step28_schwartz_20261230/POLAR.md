# The actual massless determinant at second order

At any period and any choice of the four antiperiodic cuts, set
\(U(t)=\texttt{Tree.lift}\ A\ t\), \(D(t)=\texttt{Paper.overlap}\ \text{cut}\ U(t)\).
Write \(D_0,F,G\) for its coefficients of orders \(0,1,2\), respectively.
In particular \(G=D''(0)/2\). Write \(\ell(t)\) for the real logarithm of
the real part of `Paper.gluinoIntegral cut (U t) 0 0`.
`Screening.curvature` in [ScreenPf](ChargeLimit/ScreenPf.lean) gives

\[
 [t^2]\ell(t)=
 \tfrac12\operatorname{tr}(D_0^{-1}G)
 -\tfrac14\operatorname{tr}(D_0^{-1}F D_0^{-1}F).
\]

The trace includes spin, site and all three colors. The equality holds
in \(\mathbb C\). It leaves no implicit real-part operation on the right.
The proof uses the real orientation, the exact squared Pfaffian identity
and the slit-plane logarithm near the free determinant. The differential
of the complex determinant is proved by column replacement along a real
parameter. No cutoff, auxiliary mass or supplied formula for \(F,G\)
is needed. See also [uniform positivity](MASSPOSITIVE.md) and
[the disk remainder](MASSLESSJET.md).

## Recovering the operator derivatives

Put \(H=\gamma_5 W\) for the literal hermitian Wilson kernel,
\(V=2D-1\) and \(R=\gamma_5 V H\).
`Screening.polar` proves \(R^2=H^2,\;VR=W\) on regular fields.
With \(B,C\) the linear and quadratic Wilson coefficients,
\(E=\gamma_5 B,\ J=\gamma_5 C\), `Screening.equations` produces
\(X,Y\) satisfying all four equations

\[
\begin{aligned}
 XR_0+R_0X &= E H_0+H_0 E,\\
 YR_0+X^2+R_0Y &= J H_0+E^2+H_0 J,\\
 2F R_0+V_0X &= B,\\
 2G R_0+2FX+V_0Y &= C.
\end{aligned}
\]

The witnesses are built by differentiating the same \(R(t)\).
These identities retain the second-order Wilson vertex as well as
the terms with two first-order vertices. They concern the initial
MID determinant. A stationary increment after further blocking
also involves the eliminated fields and the changed stationary action.
