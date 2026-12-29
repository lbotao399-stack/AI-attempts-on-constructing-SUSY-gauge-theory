# BS ordinary qP: hard sequential Dirac heat inverse variation in type I

Use the same ordinary qP local-current split, selected three-spin scalar component, and raw canonical spin, charge and common prefactor \(-g^2/(256\pi^2)\) as the previous sequential yu,uv and auxiliary independent scalar-heat notes. This is one explicitly identified regulator contribution of the hard spin inverse, not an actual lattice high marked receiver or a complete ordinary source.

## 1. Exact Dirac numerator / heat derivative

Let the background covariant Euclidean Dirac operator \(D\) be skew-adjoint, \(K=-D^2\), and \(a=\epsilon^2/4\). In the nonsingular infrared-regular setting define
\[
 S_a(D)=-D\int_a^\infty e^{-tK}dt .
\]
For ordinary variation \(V=\delta D\) (ordered source coefficients retained), \(\delta K=-(DV+VD)\) and \(D\) commutes with the heat function of \(K\). Direct differentiation gives three terms
\[
 -V R_a+\int_{r+s\ge a}K e^{-rK}V e^{-sK}\,drds
      -D\int_{r+s\ge a}e^{-rK}V D e^{-sK}\,drds.
\]
Integrate the middle term in \(r\). For \(s\ge a\) it is \(V e^{-sK}\) and cancels the first term exactly. For \(0\le s<a\) only a heat boundary remains:
\[
 \delta S_a=
 -D\int_{r+s\ge a}e^{-rK}V D e^{-sK}\,drds
 +\int_0^a e^{-(a-s)K}V e^{-sK}\,ds .
\]
At \(a=0\) the formula is \(-S V S\). At \(a>0\) the independently smoothed \(-S_a V S_a\) includes neither the newly admitted summed-time domain nor the boundary term. Both are genuine same-order responses. For finite upper proper-time cutoff there is another upper boundary, not claimed absent by this UV computation.

For the yu,uv sequential graph, the local current background insertion B is between the two hard spin segments. It is therefore a genuine Dirac inverse derivative, with same odd current ordering/graded color factors as earlier. The yv,uv graph instead has B acting adjacent to an external spin leaf; its soft endpoint variation must be treated according to its actual source, not inferred from the two-hard inverse calculation.

## 2. Summed spin-time domain

For outer hard spin proper time \(s_1\), inner spin proper time \((1-\theta)\tau\), inner gauge time \(\theta\tau\), use exactly the prior definitions \(\lambda_1=R/(4s_1),\lambda_2=R/(4\tau),w=\lambda_1/\lambda_2,u=R/\epsilon^2\). The independent cutoff is \(u\ge\lambda_2 u_s\) with \(u_s=\max(w,1/\theta,1/(1-\theta))\). The summed-spin cutoff is
\[
 u\ge\lambda_2 u_c,\qquad
 u_c=\max(w/(1+(1-\theta)w),1/\theta).
\]
This differs from the previous summed-gauge domain by \(\theta\leftrightarrow1-\theta\). Use the actual sequential yu,uv angular table from the scalar heat primitive enumeration, whose independent-strip finite term was \(-11/162\). Integrating the common radial scale and setting \(t=\lambda_1/(\lambda_1+\lambda_2)\) produces the same signed domain formula \(-\tfrac12\int W\log(u_s/u_c)\). After \(\theta\) is reflected in the angular polynomial, it is exactly
\[
 W=-\tfrac83t(10t^3\theta^2+10t^3\theta-9t^2\theta^2-24t^2\theta-t^2+13t\theta+2t-1).
\]
The same three elementary integration intervals and primitive formula as the summed-gauge note give
\[
 \Delta_{\rm seq,spin}=-29/324.
\]
This value is calculated independently of the sum of other graphs.

## 3. Boundary with two removed Dirac numerators

The exact numerator term has the same source/color ordering but removes one free Dirac derivative at each side of the inserted V. In the gamma enumeration this changes the intermediate spin index to the opposite chirality, not a scalar removal in the same spin block. The two remaining matrices are the B vertex gamma and the curvature-linked spin-gauge vertex gamma; retain both. With literal ordered selected source derivatives the exact new angular heat coefficients are
\[
\begin{array}{c|l}
(p,j)& B_{pj}(\theta)\\\hline
(0,3)&\theta^2/36-\theta/12+1/18\\
(0,2)&-2\theta^2/9+\theta/3-1/9\\
(0,1)&\theta^2/3\\
(1,2)&-\theta^2/36+\theta/12-1/18\\
(1,1)&\theta^2/9-2\theta/9 .
\end{array}
\]
The fixed spin total time is \(s_1+(1-\theta)\tau=a\). Express the boundary measure with \(\delta(s_1+(1-\theta)\tau-a)\). This gives \((4/R)\delta(1/\lambda_1+(1-\theta)/\lambda_2-1/u)\); the two removed derivatives restore a factor \(R\). The radial \(du/(2u)\) integration supplies the reciprocal \(1/[1/\lambda_1+(1-\theta)/\lambda_2]\) and hence one extra summed momentum-scale factorial, with the relative factor4. The still independent gauge cutoff requires \(\theta\ge1/2,t\ge1/(2\theta)\). Up to the common sign convention of the removed numerator and inner convolution, the boundary integral is
\[
 \int_{1/2}^1d\theta\int_{1/(2\theta)}^1dt\,
 {2 t(1-t)\over1-\theta t}\sum_{p,j}(p+j+1)!\,B_{pj}(\theta)t^p(1-t)^{j-1}.
\]
The sum polynomial simplifies to \((2/3)(2t^2\theta^2-6t^2\theta+4t^2+4t\theta-5t+1)\). The integral is exactly zero, by direct elementary integration, so the overall sign convention of this removed-numerator contribution is immaterial to the zero. No punctured omission or Ward assertion is used.

The accompanying checker re-enumerates that opposite-chirality boundary table, integrates it exactly, independently integrates the summed spin UV domain and checks both values.

## 4. Scope

The preceding summed-gauge domain canceled the auxiliary independent scalar-heat primitive bracket exactly, before the separate \(+7/162\) background gauge-fixing strip. Adding now only the genuine sequential hard-spin UV domain leaves \(7/162-29/324=-5/108\) in that expanded primitive ledger. The numerator boundary calculated here does not change it. This is not a complete ordinary regulated source. The actual spin soft leaf source, upper domains, regulated Maxwell contact/longitudinal endpoints and local finite proper restoration remain to be derived, and the original lattice high marker/Gram normalization is entirely separate. Do not assign the opposite residual to them based on formal Q1 P=0. No physical conclusion follows from this intermediate coefficient.
