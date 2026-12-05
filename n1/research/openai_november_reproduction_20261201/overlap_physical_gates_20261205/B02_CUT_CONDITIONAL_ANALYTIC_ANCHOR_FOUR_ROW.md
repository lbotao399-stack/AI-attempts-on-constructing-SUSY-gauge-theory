# Local conditional analytic anchor for the true bare and rooted Pfaffian

Fix a finite cut patch \(S_R\) and its exterior on the same original AP history. Suppose a product Haar chart of its \(|S_R|\) SU(2) links is centered at a real admitted configuration \(U_*\) with strict uniform collar slack on the changing plaquettes; untouched plaquettes and original AP seam are not changed. The patch, slack and chart radius are independent of the total cutoff. The selected original positive-half chiral source projection \(P\) is independent of the cut variables because its actual paths stay inside the positive half. This packet is a conditional comparison, not a claim of a source or vacuum anchor on typical rough exteriors.

## Fixed complex chart has cutoff-independent normalization

Write each actual mutable link in exponential coordinates \(U_l(z)=U_l(0)\exp(\sum_{a=1}^3 z_{la}X_a)\) in fixed exterior-dependent local frames. Let \(d=3|S_R|\) and take a polydisk of sufficiently small fixed radius \(r\) in these \(d\) coordinates. For complex coordinates, the backward link uses the holomorphic group inverse and the forward color action is its holomorphic adjoint representation. Thus the finite Wilson matrix \(H(z)\) is holomorphic and \(H(z)-H(0)\) is supported on endpoints of the actual changed links, with uniformly small operator norm. The latter follows from the fixed number of incident hopping terms per site, the bounded matrix exponential and the fixed-coordinate radius; it does not use \(N\). On the two contours isolating the real positive/negative Wilson bands of \(H(0)\), resolvents persist by a uniform norm Neumann series. The finite spectral calculus, equivalently the difference of the two Riesz projections, defines the original sign holomorphically in the whole polydisk. The resulting \(D(z)\) equals the original overlap on the real subchart. The skew identity for \(CD(z)\) extends holomorphically from the real chart (apply one-variable uniqueness repeatedly to entries). The original site signs and adjoint transports are unchanged outside the finite update.

The common contour and the actual changed Wilson stencil give, with fixed \(\kappa>0\),
\[
 D(z)-D(0)=J K(z)J,\qquad
 J(x)=e^{-\kappa d(x,\mathrm{endpoints}(S_R))},\qquad
 \sup_{z}\|K(z)\|_{\rm HS}\le C_R .
\]
Weighted resolvent decay follows also for these non-Hermitian \(H(z)\): conjugation by a graph-distance exponential changes a finite hopping stencil by \(O(\kappa)\) in norm, which is a permissible resolvent perturbation on the same fixed contour. Inserting the finite marked support then gives a double exponential bound. This is a fixed **local** price, not a generic bound of the full holomorphic Pfaffian by \(e^{CV}\).

The rectangular determinant Gram comparison from the preceding packet is valid also for complex \(K(z)\): the reference is the real accretive \(D(0)+tP\), and its sandwich \(X=J[D(0)+tP]^{-1}J\) is the same accretive matrix as there. Therefore, with \(p(z)=\operatorname{Pf}(CD(z))\) and \(M=\operatorname{Pf}(C[D(0)+J^2])>0\),
\[
 \sup_{|z_a|<r}|p(z)|\le C_R M .
\]
For \(\delta>0\) regularize both matrices by \(\delta I\) if necessary, apply the same determinant inequality, and take \(\delta\to0\) as a polynomial identity. The complex target does not require a signed branch because only its absolute Pfaffian, equal to the absolute determinant half-root, is bounded.

Similarly the exact positive rooted incoming coefficient
\[
 G(z)=[t^2]\operatorname{Pf}(C[D(z)+J^2+tP])
\]
obeys
\[
 \sup_{|z_a|<r}|G(z)|\le C_R\,G_{2J}(0),\qquad
 G_{2J}(0)=[t^2]\operatorname{Pf}(C[D(0)+2J^2+tP]).
\]
Indeed split \(P\) into quaternionic pairs as before. For each complex-rank-four pair of lines, apply Gram for real \(t>0\) with the positive real reference \(D(0)+J^2+t(P_i+P_j)\). Divide by \(t^2\) and send \(t\to+\infty\), then sum over pairs by multiaffinity and triangle inequality. The right terms are nonnegative. No complex analytic bounds on a growing-rank source were needed. The estimating comparison has the actual same \(P\), not a finite row surrogate or gauge-averaged detector.

## A conditional chart formula if a genuine vacuum anchor is available

Suppose the central real history itself has \(p_*=p(0)>0\); put \(a=p_*/M\in(0,1]\). The upper bound follows from positive contact monotonicity along this actual accretive matrix. Multivariate Cauchy estimates on a fixed smaller polydisk bound all first coordinate derivatives of \(p\) there by \(C_R M/r\). Since \(p\) is nonnegative on the admitted real chart, on a real \(d\)-dimensional subcube about zero of side \(c_R r a\) it is at least \(p_*/2\). Haar density in these coordinates is comparable to Lebesgue measure on the fixed chart. Untouched plaquette factors are fixed in the conditional integration and cancel; for the touched Wilson factors \(|E(z)-E(0)|\le\delta_R\) on the chart, where \(\delta_R\to0\) with fixed radius \(r\downarrow0\) at fixed patch. The touched collar factors are bounded above and below by positive constants on the chart. Thus the true conditional bare partition restricted to the real chart, in the shared exterior, has a lower bound proportional to
\[
 c_R\,r^d e^{-\beta E_{\rm touch}(0)-\delta_R\beta}\,M a^{d+1}.
\]
The actual \(G\) integral over the same chart is at most
\(C_R\,r^d e^{-\beta E_{\rm touch}(0)+\delta_R\beta}G_{2J}(0)\).
In particular the true conditional normalized ratio is at most
\[
 C_R e^{2\delta_R\beta}
   a^{-(d+1)}\,\frac{G_{2J}(0)}{M}.
\]
This holds as well when the larger conditional bare integration retains other admitted local completions, since the original bare Pfaffian is nonnegative. It is a sufficient analytic-anchor route with a **fixed-dimensional** loss \(d+1\), not a volume-dimensional Jensen cost. For example, on genuine exteriors where \(a\ge(\log N)^{-C}\) and \(G_{2J}(0)/M\le N^q\), the chart has power \(N^{8\delta_R+q+o(1)}\) under \(\beta=4\log N\); the fixed \(\delta_R\) can be made arbitrarily small after choosing the winding template. To exploit this in an actual global relative integration one must establish these anchor quantities for the **required conditional exteriors** and use the true common exterior weighting. This packet does not assert those bounds.

If the bare Pfaffian vanishes on the entire real chart (possible on a charged topology chart), the analytic argument supplies no denominator; its raw source need not vanish. Neither the uniform complex numerator estimate nor a small gauge-only cost makes a missing neutral anchor appear. This limitation is separate from exact-zero Feshbach expansions for the true raw measure. No B02 gate or score is closed.