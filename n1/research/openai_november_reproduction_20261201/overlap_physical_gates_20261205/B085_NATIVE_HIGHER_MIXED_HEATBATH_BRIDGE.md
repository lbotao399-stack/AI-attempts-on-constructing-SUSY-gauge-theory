# B08.5: higher mixed heatbath differences as native Hellinger tail suppliers

The low-degree Polyakov bridge controls the endpoint law of the actual conditional square-root likelihood projected to temporal degree at most \(m\) in each of the selected columns. A separate calculation with second differences led to this general fixed-order criterion; no small native mixed energy is assumed.

Fix the actual exterior \(E\) of \(k\) separated columns, and use the product conditional Wilson reference \(G_E\). Write \(h=\sqrt{\omega/Z(E)}\), \(Z(E)=G_E\omega>0\), with the original shell, Pfaffian and anchor all in \(\omega\). Let \(Q_i=I-\mathbb E_i\) for each link coordinate. Distinct \(Q_i\) are commuting orthogonal projections. For an integer \(1\le r\le m+1\) and each column \(x\), form
\[
 B_{x,r}=\sum_{\substack{S\subset x\\|S|=r}}\Big\|\prod_{i\in S}Q_i h\Big\|_{L^2(G_E)}^2 .
\]
An orthogonal tensor component using \(s_x\) active coordinates on column \(x\) contributes with multiplicity \(\binom{s_x}{r}\) to this sum; different active sets do not cross. Thus
\[
 \|h-\mathcal P_m h\|_2^2\le
 \frac{\sum_x B_{x,r}}{\binom{m+1}{r}} .
\]
The error can be bounded by the best of several \(r\)'s on the same fiber. Every component involving fewer than \(r\) links per column is invisible to the higher supplier, including first-order drift for \(r=2\). This is about the square-root likelihood, not a Taylor expansion of the action.

For \(S\) of size \(r\), share one independent reference heatbath draw per link across its \(2^r\) replacement corners \(U^T\), \(T\subset S\). Repeated variance with independent pairs, or successive conditioning using \(Q_i^2=Q_i\), gives the exact noncentral formula
\[
 \Big\|\prod_{i\in S}Q_i h\Big\|_2^2
 =2^{-r}\mathbb E\left[\left|\sum_{T\subset S}(-1)^{|T|} h(U^T)\right|^2\right].
\]
The original exterior law is \(Z(E)dG(E)/G(\omega)\). Substitution cancels the fiber normalization: the right side becomes the same Wilson-replica formula for \(\sqrt{\omega}\), divided by \(G(\omega)\). Each link of a selected column is resampled from its genuine conditional Wilson law; other selected links do not enter its Wilson staples. This argument works fiberwise for the thinned product reference as well, with the genuine residual likelihood relative to that reference and the correct retained-link counts.

For uniformly selected \(k\) separated columns (translation-invariant sampling), the integrated sum averages to \(k\binom{N_t}{r}\mathcal D_{r,\mathrm{time}}\), with \(\mathcal D_{r,\mathrm{time}}\) defined as the original normalized mean over a uniformly selected column and an unordered \(r\)-tuple of links in it, including the \(2^{-r}\) factor. For fixed \(r\), \(m\asymp N_t/(1+\beta)\), \(\beta\asymp\log N\), this gives high-degree error at most \(C_{k,r}(1+\beta)^r \mathcal D_{r,\mathrm{time}}\). For \(k=4\), the same bridge and dark-majority counting therefore give actual slab upper \(C d^4+C_r(1+\beta)^r\mathcal D_{r,\mathrm{time}}\). At physical angular width \(d\asymp(\log N)^{-1/2}\), a native \(O((\log N)^{-r-2})\) mixed energy is enough. Higher order may be advantageous only when local terms genuinely cancel; no all-scales bound or \(r\)-uniform constants are claimed.

## No discarded corners at the hard boundary

Consider only replacement cubes containing both inside and outside corners. Cauchy--Schwarz bounds the squared contrast by \(2^r\sum_T |h(U^T)|^2\). Swapping either member of any shared independent link pair preserves the reference law and moves any specified corner to the base, while the crossing event is invariant. Multiplying by the \(2^{-r}\) normalizing factor and then integrating the true exterior gives the upper bound
\[
 2^r \Pr_{U\sim P,\ \rm replicas}(\text{some nonempty replacement corner exits }{\cal E})
\]
for this part of the native mixed energy, where \(P\) is the actual original body. From an inside base it is possible for all single-link changes to stay inside while a simultaneous replacement exits; accounting only for single exits would be incorrect. No outside Pfaffian is used. At \(r=2\) the four-corner identity and factor four recover the originally independently derived second-difference bound. The real mixed energy including all simultaneous shell failure and true anchor variation is unproved.
