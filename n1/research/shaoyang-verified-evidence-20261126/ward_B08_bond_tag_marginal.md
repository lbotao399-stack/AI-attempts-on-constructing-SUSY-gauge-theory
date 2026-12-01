# B08 opposite face: exact conditional bond-tag elimination on the native stripe

Use the original positive N48 first-body from #173, the native stripe of side 16 and its actual otherwise unchanged StepData. Let s denote **all** site tags, t_b a bond tag, w_b(U,s,t_b) its original normalized predictorMass, and q_b the actual prediction. For the original single-bond noise parameter k, define
\[
 L_b(U,s;v)=\sum_{t_b}w_b(U,s,t_b)\,
 \exp[k\tau(vq_b(U,s,t_b)^{-1})].
\]
Suppressing only the *common* Haar noise normalizers, the marginal of the true normalized law at identity is
\[
 d\nu_I(U,s)=Z_I^{-1}g(U)\,w_s(U,s)\prod_{b\in E}L_b(U,s;1)\,dH(U).
\]
Here g is the actual positive oriented first Pfaffian times Wilson weight, w_s the original product of site masses, and Z_I its same normalization. From the original [Block.lean lines 49–51 and 68–72](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean#L49-L72) the bond tags are conditionally independent under this **tilted** joint law, with posterior mass w_b exp[k τ(q_b⁻¹)]/L_b(1), not prior w_b. It follows exactly for the deformed set J and shared stripe quaternion u that
\[
 K=\log H(V)-\log H(I)=\log E_{\nu_I}\exp F,\qquad
 F(U,s)=\sum_{b\in J}\log \frac{L_b(U,s;u)}{L_b(U,s;1)}.
\]
Every off-stripe factor cancels in the conditional ratio, but remains in the outer marginal. Original best branch has one certified, tag-independent q_b; fallback is the exact weighted finite connector sum. This is a conditional sum of logarithms, not a product of unconditionally independent links. It is an alternative exact same-law scalar supplier to integrating the #173 rotation-averaged joint X,R. It avoids expensive sampling of stripe bond-tag vector or approximating it by a canonical law; actual U and s still must be supplied under the original contour.

## Local reference, support-aware charge and opposite-face test

Choose any references c_b(U) measurable in the corresponding original endpoint+travel patch stencil (the centered ordered transport is one). For every b use the original admissible connector/fallback or actual best atom, not a surrogate predictor. Set
\[
 f^0_b=k\tau((u-I)c_b^{-1}),\quad d_b(t)=\|q_b(t)-c_b\|_{op},\quad
 a_b=\log E_{t_b\mid U,s,I} e^{k h d_b(t)} .
\]
Since \(|\tau((u-I)(q_b^{-1}-c_b^{-1}))|\le h d_b\), the actual F obeys
\[
 F\le T_0+\sum_{b\in J}a_b,\qquad T_0=\sum_{b\in J}f_b^0.
\]
Each a_b is a **local conditional** finite sum. It can retain original fallback tail probabilities rather than worst-case d_b: if posterior Pr(d_b>δ_b)≤p_b and d_b≤2, then a_b≤log[(1−p_b)e^{khδ_b}+p_b e^{2kh}]. A reference-chord atom can be supplied separately as τ((u−I)c⁻¹) = −h² τ(c⁻¹)/2 + h√(1−h²/4)τ(Ac⁻¹); plaquette flatness alone cannot remove its relative phase. The prior fallback bond-tag distance tail p⁰ changes to at most e^{k Δx_b}p⁰/[1−p⁰+e^{kΔx_b}p⁰], where Δx_b is the actual span of τ(q_b⁻¹) over posterior supported candidates. This follows by charging the full tilt span only across bad/good among that **one original bond**, not the entire lattice.

More directly, if each exact log-ratio row is bounded by f_* except for a geometry-aware bad-set count m(U,s), charge only the affected **deformed** bonds. E.g., if at most m exact ratio rows are uncontrolled, each controlled row upper f_* and all rows upper kh, then F≤M f_*+(kh−f_*)m (require f_*≤kh). Consequently K≤M f_*+log E_{ν_I}exp[(kh−f_*)m]. Overlapping site/connector windows do not imply independence, so m is the count of changed-bond stencil failures, not all fine bad links and not a binomial. If certified ν_I tails u_j≥Pr(m≥j) are supplied,
\[
 E_{\nu_I}e^{cm}\le 1+(e^c-1)\sum_{j=1}^{M}e^{c(j-1)}u_j.
\]
This displays exactly how the local count tails must control rare large failures. No global good probability alone or near-I Haar atom is substituted. For a general data supplier, compute the exact F instead and certify its outer exponential moment by deterministic verified integration, or quantitative concentration with an independently justified error. To certify an adverse face require an outward upper of (T ℓ + background + add) + K strictly negative over the same admitted interval. This does not prove numerically that either summand has the requisite size.

Restored Clip, path and noise constants determine the trial stripe/amplitude and crude per-bond upper kh. They do not currently furnish a site/transport prediction moment or a bound on the actual ν_I bad-stencil count. A different positive first-body certificate, a Haar-local probability, canonical non-tagged prediction, or a pure Wilson concentration estimate cannot furnish the required original ν_I moment without explicit new transfer. Nor does this apply to signed later lifts. The missing input is now an outward enclosure of one scalar on the already tilted physical **fine+site** law, or a face-uniform list of its exact local tail certificates and restored negative reserve.

For a concrete stencil incidence bound, the direction-0 predictor reads within the merged site rectangle with lengths M_0=2r+L+1 along 0 and m_0=2r+1 along the other axes; for the historical frame and bond travel windows. Any fine site obstacle (or a bad link anchored at its tail) can touch at most
\[
\min(16,\lceil M_0/L\rceil)\,
\min(8,\lceil m_0/(2L)\rceil)\,
\min(16,\lceil m_0/L\rceil)^2
\]
different changed-bond stencils. The second factor is 2L rather than L because only even x1 anchors are in the native stripe. Each coordinate interval has exactly the stated site-length upper cover, and periodic wrapping can only deduplicate; a finite set of witnesses should be union-counted, with upper cap 32768. For L=3, r=9 (J_patch=0 illustration, not an assertion of actual P), this gives 8·4·7²=1568 affected changed bonds per point witness. This large bound explains why a gross witness count is insufficient unless the actual support damage is smaller or the tilted tail is correspondingly strong. It applies only when the underlying local certificate truly witnesses every failed controlled row by a site/link in its stencil; relative reference transport error cannot simply be attributed to a bad plaquette from plaquette-only data.
