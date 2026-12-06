# B08.5: square-root native heatbath pressure without a pointwise soft inverse

The unresolved Polyakov bridge needs normalized one-link Hellinger energy of the genuine residual, not its total \(L^2\) likelihood. This lemma controls it by **centered variation** on a local donor collar, with exact original weighted exterior and an explicit tail. It is a sufficient supplier, not a proof that the soft or anchor variation is small.

## Nonnegative analytic segment: oscillation can replace amplitude

Let \(f\ge0\) along a real unit-speed trajectory, and suppose each center \(s\) in a real comparison arc has a holomorphic continuation of \(f\) on \(|z-s|\le r\) obeying
\[
 |f(z)-f(s)|\le M .
\]
Assume the actual nonnegative real continuation also holds for the line interval \([s-r,s+r]\). The estimate uses a line inside the nonnegative region, not merely an analytic function agreeing on the endpoints of a hard support. Cauchy gives \(|f'(s)|\le M/r\) and, on \(|t-s|\le r/2\), \(|f''(t)|\le 8M/r^2\) by disks of radius \(r/2\) and the same centered bound. For \(M>0\), take \(h=\operatorname{sgn}(f'(s))|f'(s)|r^2/(8M)\), so that \(|h|\le r/8\). The real nonnegativity and Taylor's upper bound at \(s-h\) give
\[
 |f'(s)|^2\le 16M f(s)/r^2.
\]
For \(f+\epsilon\) the same oscillation holds and the same estimate applies. Integrating the derivative of \(\sqrt{f+\epsilon}\), then taking \(\epsilon\downarrow0\), bounds the square-root Lipschitz constant on the arc by \(2\sqrt M/r\), including all true zeros of \(f\) and without division by \(f\). For \(M=0\) the comparison is constant. This relies on centered complex oscillation; the absolute complex envelope is only a sufficient upper bound for it. An analogous purely real version uses a local bound for \(|f'|\) and \(|f''|\) in place of Cauchy.

## Exact conditional physical normalization, with the bad part kept

Freeze the actual exterior \(E\) of one temporal link in the auxiliary positive hard reference. Let \(Q_E\) be the conditional probability for that link, and let \(w=1_{\mathcal E}f\ge0\) be the exact true residual likelihood, including the original body, anchor and the reciprocal of any absorbed positive hard proxy. All other factors independent of this link are part of the reference/exterior. Put \(Z_E=Q_E w\), and \(\pi_E=w Q_E/Z_E\) if \(Z_E>0\). For the normalized conditional Hellinger energy,
\[
 d_E=\frac{1}{2Z_E}\int[\sqrt{w(u)}-\sqrt{w(v)}]^2\,Q_E(du)Q_E(dv),
\]
take a good link ball \(B_E\) about the genuine Wilson staple center \(c_E\), contained in the true hard shell. Suppose the **literal** \(f\) on radial arcs joining good points to \(c_E\) is nonnegative and has a uniform local continuation as above with radius \(r_E\) and centered oscillation \(M_E\). If the seam or a hard-shell cut obstructs these arcs, that part must be counted outside the good ball. For a trivial staple choose any center and use the same estimate with the \(O(1)\) angular scale.

For \(u,v\in B_E\), take two such arcs; the square-root difference is bounded by \(2\sqrt{M_E}[d(u,c_E)+d(v,c_E)]/r_E\). On the remaining pairs use the pointwise inequality \((\sqrt a-\sqrt b)^2\le a+b\) for \(a,b\ge0\) and the union bound. Consequently
\[
 d_E\le
 \frac{8M_E}{r_E^2 Z_E}Q_E\bigl[d(u,c_E)^2\bigr]
     +\pi_E(B_E^c)+Q_E(B_E^c).
\]
The first term does not read any operator or Pfaffian outside the true good arcs. The second is **the actual original conditional mass**, not reference plausibility. The third accounts for a reference endpoint outside, even if its original body is zero. If the reference density has uniformly bounded ratio to the one-link Wilson vMF heatbath of strength \(\kappa_E\), the elementary \(\sin^2\theta\) radial bound gives \(Q_E d^2=O(1/(1+\kappa_E))\) and \(Q_E(\theta>a)\le C(1+\kappa_E)^{3/2}e^{-c\kappa_E a^2}\) for a fixed good radius \(a\). These moment estimates remain valid with noncentral unary factors satisfying the bounded ratio. Integrate the displayed bound against the genuine \(Z_E dG(E)/G(w)\) and average over active links. This is precisely the native Hellinger pressure, not a new gauge history.

At the log physical Polyakov width one sufficient estimate is:
- a uniform fixed radius \(r_E\) and conditional staple strength \(\kappa_E\gtrsim\beta\) on good exteriors, with the remaining exteriors paid under the literal physical law (one may always use \(0\le d_E\le1\));
- original exterior average \(M_E/Z_E=O(\beta^{-2})\) on this set and original averaged good-ball failure \(O(\beta^{-3})\).

This would give the required \(O(\beta^{-3})\) per-link energy without an inverse ghost near small eigenvalues. It is not enough to know an \(O(1)\) donor envelope or pointwise positivity. In particular, the previous rho-attached Pfaffian determinant bound controls absolute amplitudes but does not by itself control the needed \(O(\beta^{-2})\) **centered** oscillation after removing the hard factor, nor does it justify holomorphic continuation of a nonanalytic projected anchor. Keep a nonanalytic anchor in the bad/variation budget or prove the required real estimates on the literal anchor first. No original boundary, pressure, or score assertion follows without these independent estimates.
