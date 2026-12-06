# Native Hellinger shell crossing reduces to original near-boundary pressure

Write \(\omega=1_{\mathcal E}g\) on the unrestricted Wilson gauge law G, where \(g=p_W\operatorname{Tr}W_-\) is nonnegative on the actual shell \(\mathcal E\); \(g\) need not be used outside, and \(\omega\) is zero there. Let \(U'\) be a single exact Wilson heat-bath resampling at link \(\ell\), all other links held fixed. For original law P with density \(\omega/G(\omega)\), positivity and reversibility give the following exact shell-crossing contribution to the native Hellinger energy:
\[
 \frac{\mathbb E_G[(\sqrt{\omega(U')}-\sqrt{\omega(U)})^2
               1_{\{1_{\mathcal E}(U)\ne1_{\mathcal E}(U')\}}]}
      {2G(\omega)}
 =
 \mathbb E_{U\sim P}\Pr_\ell(U'\notin\mathcal E\mid U).
\]
On one orientation only the exact inside weight \(\omega(U)\) remains; the reverse orientation contributes an identical term by detailed balance. This requires no positive orientation or inverse outside the shell. The same identity applies fiberwise to any of the absorbed-factor product references that use reversible link heat baths, with P exterior unchanged.

## Local strict plaquette collar exit

In SU(2) write one elementary plaquette's condition at the active link as \(d(U_\ell,s_q)<a\), where \(d\) is the unit-quaternion geodesic distance on S³, \(s_q\) is the appropriately oriented staple target, and a is the strict collar radius. In a four-dimensional Wilson lattice q runs over at most six plaquettes touching \(\ell\); all other plaquettes are unchanged. If for the actual inside field all affected angles are ≤a/4, then, with \(S=\sum_q s_q\) in \(\mathbb R^4\), \(U_\ell\cdot S\ge(\#q)\cos(a/4)\), so \(|S|\ge(\#q)\cos(a/4)\) and its staple direction \(c=S/|S|\) is at distance ≤a/4 from old \(U_\ell\). Thus every target is at distance ≤a/2 from c. A new plaquette can hit or exceed the strict cap only if the resampled link is at least a/2 from c. This does not require independence among neighboring plaquettes. The Wilson heat-bath strength is \(\kappa=\beta|S|\) in the standard \(e^{(\beta/2)\operatorname{Tr}(U^\dagger S)}\) convention, and its geodesic radial law has density proportional to \(e^{\kappa\cos\theta}\sin^2\theta\). The same elementary normalization bound controls
\[
 \Pr_\ell(\text{local cap exit}\mid U)
 \le 1_{\{\max_{q\ni\ell}d(U_\ell,s_q)>a/4\}}
     +C(1+\beta)^{3/2}e^{-c\beta a^2}
\]
for fixed \(0<a\le1\) and nonempty affected set, with overlap between the two terms harmless. A uniformly bounded-oscillation absorbed factor changes only the constants by its one-link likelihood ratio. Averaging all temporal links with the **actual** inside law gives the same exponential term plus at most a fixed multiple of the original normalized sum of probabilities that a temporal plaquette has angle ≥a/4. The threshold a/4 here concerns native anchored moments, not a gauge-only measure.

## Global linear action caps and other conditions

For \(S_g(U)=\sum_\square(1-\operatorname{Tr}P_\square(U)/2)\le K\), the exact raw action changes by at most 12 in one link resampling (six affected terms, each in [0,2]). Exit from a closed action-cap domain therefore occurs only from the actual inward layer \(K-12<S_g(U)\le K\). A threshold written in action density instead gives layer thickness \(12/V\). Under intersections, sum the actual probability bounds for conditions; do not replace an unrelated spectral/topological/gauge-anchor region by a Wilson cap. Any such shell components contribute their own original exit pressure. Smooth collars not expressed as indicators remain part of the inside Hellinger likelihood variation.

At a fixed strict cap a>0 on the prescribed \(\beta=4\log N\), the uniform heat-bath tail is \(o((\log N)^{-3})\); the unresolved shell-crossing suppliers are precisely the actual anchor-weighted local rough pressure and the global threshold-layer pressure (as applicable), along with any other shell boundaries. Even when vanishing shell-crossing cost is proved, the inside-to-inside Pfaffian/anchor variation must still be bounded. No score or whole Hellinger Dirichlet bound follows from this note.
