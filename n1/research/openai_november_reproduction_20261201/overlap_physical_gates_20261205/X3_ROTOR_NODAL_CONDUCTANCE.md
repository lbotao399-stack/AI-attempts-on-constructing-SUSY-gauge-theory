# X3: true accepted phase conductance has a nodal, second-order rotor bound
2026-12-06 01:12 UTC; no score claim.

Use a staple-axis rotor on an active link. Its one-parameter action \(\Phi_s\) is periodic, preserves Haar and pure Wilson W_W, and has invariant active mask \(E_e\le d\). Pick d below the strict donor gap cap so every active orbit remains gapped wherever untouched collar faces are nonzero. Extend the weighted marked density by zero on exterior-collar orbits; smooth C times the raw marked n is C² along all active orbits. Set \(f(s)=C(\Phi_sU)n(\Phi_sU)\), real, and use the literal full AP massive operator and moving rows. Original absolute partition is \(Z_{\rm abs}=\int W_W C|n|\). Direct absolute MH conductance of this shift is precisely
\[
 \mathcal F_r=Z_{\rm abs}^{-1}\int W_W\,1_{f(0)f(r)<0}\min(|f(0)|,|f(r)|).
\]
The displayed total crossing weight also applies to a symmetric choice of ±r (orientation labels included). For collar-first then absolute MH the accepted density is instead \(\min(C,C')\min(|n|,|n'|)\), pointwise no greater than the direct expression. Do not use renormalized sign-positive toy density.

## Orbital lemma and sharp coefficient
For periodic real C² f with period P and \(0<r<P\), put \(M(r)=\int_0^P1_{f(s)f(s+r)<0}\min(|f(s)|,|f(s+r)|)\,ds\). Given a crossing segment choose any root z. Taylor gives
\[
 \min(|f(s)|,|f(s+r)|)\le \min(z-s,s+r-z)|f'(z)|+r\int_{s}^{s+r}|f''(t)|dt .
\]
If the selected root is non-simple its first term vanishes. Otherwise sum over all simple roots (isolated, hence countable). A single simple root contributes at most \(\int_0^r\min(u,r-u)du=r^2/4\) times its slope. For every finite cyclic subset of roots Rolle inserts a zero of f' between consecutive roots, hence \(2\sum|f'(z)|\le\int_0^P|f''|\) by total variation, and monotone passage gives the same for the countable set. Integrate the remainder by Fubini. Therefore
\[
 M(r)\le \frac98 r^2 \int_0^P|f''|.
\]
The absolute integrands are all finite under the original compact finite-volume gapped support and finite m. Note that this is a bound on accepted sign crossing, not on ordinary absolute MH rejection.

In fact \(r^{-2}M(r)\to\frac14\sum_{z\ {\rm simple}}|f'(z)|\). For a fixed finite subset of simple roots the disjoint intervals ending just at each root give the lower limit by uniform Taylor and dominated convergence of scaled triangle profiles. For the upper limit use the preceding proof but keep the remainder restricted to crossing segments. Its scaled contribution is bounded by \(\int_{\operatorname{dist}(t,\{f=0\})\le r}|f''(t)|dt\), tending to zero. Indeed f''=0 Lebesgue-a.e. on the zero set, since an accumulation point of zeros has f'=0 and a non-isolated point of that accumulation set has f''=0; the two deleted isolated sets are countable. Compact-volume dominated convergence applies using the 9/8 bound. Collar-first and direct limits agree: at a simple root of f, C>0 (C≥0 smooth implies C'=0 wherever C=0), so in that orbit segment both min-contact conventions differ by o(r) uniformly after scaling and have the same triangle. The two directed flows are equal for a reversible symmetric rotor: the coefficient does not identify the prevalence difference.

## Native bound with all contacts
Average over s after applying invariant Haar and Wilson, and over rotor axis/mask. Then
\[
 \mathcal F_r\le (9/8)r^2 Z_{\rm abs}^{-1}\int W_W\,|\partial_s^2(Cn)|_{s=0}
\]
with active mask implicit. This is gauge invariant under simultaneous transformation of the axis at its endpoint. The three terms are C n'', 2 C'n', C''n. With fixed source rows use actual raw \(q_\sigma-q\) first-contact estimates:
\[
 |n'|\lesssim a\,\sigma^{-2}\sqrt{E_e}(q_\sigma-q),\quad
 |n''|\lesssim a(\sigma^{-2}\sqrt{E_e}+\sigma^{-3}E_e)(q_\sigma-q).
\]
If rows move, supplement n' and n'' by the already established exact row two/four-pin contacts before applying the bound. No inverse of C necessary; on a fixed strictly positive active-face collar interval, the relative orbit estimates for C'/C and C''/C can also be used, but at the actual smooth support boundary the raw product derivative formula is the safe bound. Applied to a random-pivot selection this bound averages over pivots; it is not a statement of uniform conditional sign in the exterior. A collective commuting pivot orbit with fixed frequencies has the same bound if rational ratios give a period (or long orbit windows via O(1)/window boundary and cyclic Rolle replaced by ordinary Rolle). Then f'' contains the mixed derivative \(2\sum_{i<j}\partial_i\partial_j(Cn)\), not a diagonal replacement; weight masks must stay invariant. Using one-link selection completely avoids those mixed terms.

## Exact orbital verification
For \(f(s)=\sin s\), \(0<r\le\pi\), each of the two crossing windows contributes \(2(1-\cos(r/2))\), so total \(4(1-\cos(r/2))=r^2/2+O(r^4)\), matching \((1/4)(1+1)=1/2\). Smoothly changing amplitude and sign prevalence does not restore a direction: for \(f(s)=a+\sin s\), \(|a|<1\), signed mean is \(2\pi a\) and both directed flows have the same r² leading coefficient \(\sqrt{1-a^2}/4\). At \(a=\pm1\) the degenerate node contributes zero. This is a finite analytic verifier, not a simulation of X3.

## Limitation
The gain is angular r² rather than first-order rejection, with no assumption that the source is uniformly away from zero. A lower bound or a classifier needs integrated original nodal slopes or a distinct true one-sided moment. Relative signed utility still needs comparison against \(|I|=|\int W_W C n|\), not merely \(Z_{\rm abs}\). At thermal angle r~β^-1/2 this gives a β^-1 prefactor on the original marked contact integral; it is not β^-1 absolute flow unless that moment divided by \(Z_{\rm abs}\) is controlled. A reversible rotor does not itself sign the ambient current.