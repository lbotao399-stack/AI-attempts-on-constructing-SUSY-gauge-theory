# Root stability from a same-mass marked contrast

Normalize both complete two-history observables by the same positive factor, obtaining continuous \(p_N(m),d_N(m)\) on a common interval \(I\). All physical arcs, contacts and couplings remain in these observables. Choose an anchor ratio \(r_*(m)\) on the same \(I\). Suppose the native determinant obeys \(d_N\ge d_{\min}>0\), and actual marked transport bounds the contrast
\[
 |p_N(m)-r_*(m)d_N(m)|\le\varepsilon_N\,d_N(m).
\]
Here the multiplier \(r_*(m)\) is evaluated at the same bare mass and is a fixed coefficient inside the paired expectation. Separate normalized numerator and denominator bounds are not needed. If \(r_*(m_-)<-\varepsilon_N\) and \(r_*(m_+)>\varepsilon_N\), continuity gives an actual zero between the same endpoints and a nonzero determinant there. If \(r_*\) has a unique root \(m_*\) and \(|r_*(m)|\ge c|m-m_*|^\kappa\), every such root satisfies \(|m_N-m_*|\le(\varepsilon_N/c)^{1/\kappa}\). For uniqueness at each cutoff one may independently control \(p_N'd_N-p_Nd_N'\ge c_N d_N^2\), including the differentiated source/contact marks. Endpoint signs alone do not imply uniqueness.

At the fixed anchor root, \(N|p_N/d_N|\le N\varepsilon_N\); this needs \(\varepsilon_N=o(N^{-1})\). Selecting an actual zero produces exact vanishing of the ratio without this rate, provided the masses satisfy the other prescribed bare and RG compatibility conditions. A gapless covariance convergence statement alone supplies neither the contrasts nor their determinant floor. No native bracket is claimed.

For a nested same-mass history write \(r_j=p_j/d_j\). If \(|d_{j+1}-d_j|\le a_jd_j\) with \(a_j<1\), positivity propagates and \(d_n\ge d_0\prod_{j<n}(1-a_j)\). The exact projective increment is
\[
 r_{j+1}-r_j=\frac{(p_{j+1}-p_j)-r_j(d_{j+1}-d_j)}{d_{j+1}} .
\]
If the numerator contrast has size at most \(b_jd_j\), the increments sum in absolute value with costs \(b_j/(1-a_j)\). This needs no cutoff-independent absolute determinant floor. Cross-depth comparison still requires actual shared-shell and boundary transport.

Strict brackets also need not provide a continuous root selector: \(m^3-m-t\) has opposite endpoint signs at \(m=\pm2\) for \(t\in[-1,1]\), but a selector from the unique negative to the unique positive root must cross zero at \(t=0\) and first pass \(m=-1/2\), which requires \(t=3/8>0\). A uniform strictly positive ratio slope on the bracket makes the root unique and gives a Lipschitz bound in the uniform difference between ratios. Finally \(d_N=a_N,\ p_N=a_N(m-(-1)^Na)\), \(0<a<1,\ a_N\downarrow0\), shows that arbitrary absolute convergence with positive determinant and an exact bracket can still leave alternating roots and a nonvanishing fixed-mass ratio.
