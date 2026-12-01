# Three ordinary lags give a physical Wronskian bound and an all-marks Ward tail

Use the original \(3\mid N\), \(N\ge36\), \(t=N/3\), \(\beta_N=4\log N\), and same actual bare Wilson mass within the signed cap, in particular each near-pole mass that lies there. All traces are the canonical physical AP transfer with \(Z_N\), not an absolute Pfaffian integral. Retain the complete electric and magnetic marks, opposite shift and spin signs, and all independent-history products. The folded Wronskian input is the original spinor formula pinned at [9942eea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1), also verified in the audit packet x2_physical_wronskian_disintegration.md.

## A real orientation-independent W floor

Put \(h=N/2-t=N/6\). Fold the original ordinary current norm with both arc weights, then divide by \(c_2(t)>0\) to obtain its positive probability \(\mu\) on the nonnegative transfer gap \(e\), including actual equal-gap source weight. Set \(f(e)=\sinh e\), \(s(e)=\tanh(he)\), \(y(e)=\operatorname{sech}(he)\). The inherited two-history spin disintegration is
\[
 W/c_2(t)^2=\operatorname{Cov}_\mu(f,s)+
 \langle f\rangle\langle s\rangle(1-u_fu_s)\ge\operatorname{Cov}_\mu(f,s).
\]
Here the signed spin means \(u_f,u_s\) lie in \([-1,1]\); no minority spin floor is imposed.

There is a global divided-difference comparison without imposing a gap band:
\[
 (y(e)-y(e'))^2\le h\,(f(e)-f(e'))(s(e)-s(e')).
\]
Indeed \((y')^2/(f's')=h\tanh^2(he)/\cosh e\le h\), and integration followed by Cauchy–Schwarz gives the result for any two ordered gaps. Averaging two independent copies gives \(\operatorname{Cov}(f,s)\ge\operatorname{Var}(y)/h\). The equal-gap contribution is harmless, with \(y(0)=1\) and \(f(0)=s(0)=0\).

Let
\[
 a=\frac{c_2(N/2)}{c_2(t)},\qquad b=\frac{c_2((N/2+t)/2)}{c_2(t)},
 \qquad g(y)=\sqrt{(y^2+y)/2},\qquad J=g(a)-b\ge0 .
\]
The ordinary spectral cosine weights give precisely \(a=\mathbb E_\mu y\), \(b=\mathbb E_\mu g(y)\); if a lag is not integer, this notation denotes the original positive transfer's fractional spectral power, not a change of the physical Ward time. On \(12\mid N\) both readouts are actual integer separations. For \(a>0\), factor the tangent difference exactly:
\[
 g(a)+g'(a)(y-a)-g(y)
 =\frac{(y-a)^2}{16g(a)^2[g(a)+g'(a)(y-a)+g(y)]}
 \le \frac{(y-a)^2}{4 a g(a)}.
\]
The denominator bound uses \(g(a)-ag'(a)=a/[4g(a)]\), and \(y\ge0\). Integrating also proves the concavity statement and
\[
 \boxed{\quad W \ge \frac{4a g(a)J}{h}\,c_2(t)^2.\quad}
\]
This is an exact original physical lower bound from three positive ordinary traces. It loses no hidden exponential cutoff from a minimal derivative over a wide gap band. It gives a nonzero bound whenever the gap distribution is not a point mass: \(g''<0\) on \((0,1]\). It may be arbitrarily weak for a nearly atomic band or small midpoint ratio. For a nonzero polynomial current \(c_2(t)\gtrsim N^{-4}\), if the *physical* \(a,J\) both have constant lower bounds it yields \(W\gtrsim N^{-9}\). Neither comparison nor the near-pole ordinary-current lower is assumed established here.

## Same-mass cutoff on all Ward rows, independently integrated

Use two earlier normalizations \(u\), \(N-u\) at \(u=\lfloor N/6\rfloor\), with \(L=t-u\), and abbreviate
\[
 A=\max_{v=u,N-u}\mathcal G_{X,X}(v),\qquad
 B=\max_{v=u,N-u}\mathcal G_{E,E}(v),\qquad X=E+B_{\rm mag}.
\]
The \(\mathcal G\) are full ordinary positive coherent trace squares (\(N^3Z_N\) normalization), with all leaves. \(B\) here is the bound on the **electric** square, not the magnetic mark. These are true signed-Wilson transfer normalizations. At a fixed mass use the common ordered spectral restriction \(|\log(\lambda_r/\lambda_s)|\le\Lambda\) in each of \(c,d,\tau\), denoting the restrictions by a subscript \(\le\). The two signs of energy must not be merged before their comparison: for \(\xi>0\) the weight at \(t\) relative to \(u\) is \(e^{-L\xi}\), and for \(\xi<0\) relative to \(N-u\) is \(e^{-(N-u-t)|\xi|}\le e^{-L|\xi|}\). For either kind, a centered time difference inserts \(\sinh\xi\), bounded in absolute value by \(e^{|\xi|}/2\). Gamma signs and original coherent projections have norm at most one. Cauchy–Schwarz at each earlier lag, separately in each history, gives componentwise with \(z=e^{-(L-1)\Lambda}\)
\[
 |c-c_\le|\le2Az,\qquad |d-d_\le|\le Az,\qquad
 |\tau-\tau_\le|\le\sqrt{AB}z .
\]
The full and restricted row bounds are the same with \(z=1\). These estimates use \(c\) as the two readers of the full pair with \(X,X\), \(d\) their swapped centered difference, and \(\tau\) the centered full \(T_0=\Gamma E\) versus \(X\) pair. This does not truncate the original Ward identity or assume an identity on truncated sources. Equal-gap rows belong to the low band; no \(\coth\) near zero is needed.

Write normalized \(p=\det(\tau,d)\), \(\delta=\det(c,\tau)\), \(W=\det(c,d)\). A difference in a product of independent history scalars is expanded before bounding, giving
\[
 |p-p_\le|\le4 A\sqrt{AB}\,z,\qquad
 |\delta-\delta_\le|\le8 A\sqrt{AB}\,z,\qquad
 |W-W_\le|\le8 A^2 z.
\]
The low quantities are full products of the low readouts, not an instruction to discard mixed high/low history terms; their contribution is included in the error. Since \(L-1\ge N/7\) for sufficiently large \(N\), choosing \(\Lambda=M\log N/N\) bounds all these errors by \(8\max(A,B)^2 N^{-M/7}\). The actual local Casimir bounds of the dressed thermal packet give polynomial \(\max(A,B)\) at these macroscopic early lags uniformly on the real signed cap (all relevant Schatten exponents are bounded). Thus the physical high-gap error can be made smaller than any prescribed inverse power by a fixed choice of \(M\), without deciding the sign in that band.

For example, with a verified polynomial-scale three-lag floor, a strict signed bracket for \(p_\le\) surviving the first error and a real guard on \(\delta_\le\) at all masses where \(|p_\le|\) is below that error would directly give an original regular physical root. Low labels at varying mass can be used for bounding at each mass; no continuity of a moving spectral restriction is invoked. Continuity of original uncut \(p\), \(\delta\) comes directly from the signed finite mass polynomials and \(Z_N>0\). The genuinely unpaid supplier is the low-band signed current, not the high tail. In particular neither the denominator floor alone nor a broad band count implies a near-pole sign, mixing, or score change.

## What the time-discretization costs inside the actual band

Keep the full low-band ordered weights at t, but define the generator readouts d_lin and τ_lin by replacing only the centered-shift multiplier sinh(ξ) by ξ, with the same ordered orientation. Do not expand hξ; the two thermal image weights remain exact. Define
```
J_X = Σ_low w_t |ξ| ||X_rs||²,   J_E = Σ_low w_t |ξ| ||E_rs||²,
C_X = Σ_low w_t ||X_rs||² .
```
The equal-gap weight remains in C_X. The sharp enough uniform estimate is
`|sinh(ξ)−ξ| ≤ qΛ |ξ|, qΛ = Λ² cosh(Λ)/6`, by integration twice or Taylor's integral remainder. Therefore, in each scalar component,
```
|d_low−d_lin| ≤ qΛ J_X,           |d_lin| ≤ J_X,
|τ_low−τ_lin| ≤ qΛ √(J_X J_E),   |τ_lin| ≤ √(J_X J_E).
```
Apply the product differences to both independent histories at the same mass. With p_lin=det(τ_lin,d_lin) and δ_lin=det(c_low,τ_lin),
```
|p_low−p_lin| ≤ 2 qΛ(2+qΛ) J_X √(J_X J_E),
|δ_low−δ_lin| ≤ 2 qΛ C_X √(J_X J_E).
```
There is no replacement of the full current or partition by free spectral data. On any original mass sequence with C_X,J_X inverse-polynomial below, if J_E≤L₀ J_X and |δ_lin|≥κ C_X J_X at the same mass for fixed L₀ and κ>0, the proved high-band cutoff and these estimates ensure |δ|≥κ C_X J_X/2 for large N. The time-discretization contribution to N|p/δ| is O(N qΛ Λ), since J_X≤Λ C_X. At Λ=M log N/N this goes to zero as O(log³N/N²). In particular the original B08 residual target would follow from N|p_lin|/(C_X J_X)→0 under this same-mass linear determinant guard. The signed numerator and guard must still be proved for the actual generator spectrum. A naive replacement of the thermal exponential weights by their Taylor series is not justified in this band, where hΛ is of order log N.
