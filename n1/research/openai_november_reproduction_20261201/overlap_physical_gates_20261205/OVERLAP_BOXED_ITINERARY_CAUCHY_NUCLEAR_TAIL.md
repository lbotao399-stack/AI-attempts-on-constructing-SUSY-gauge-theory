# Factorial-free along distinct links: native overlap boxed walk Cauchy and nuclear tails

Continuation of the literal mixed sign-contact packet on the actual adjoint-overlap regulator. The source of numerical hypotheses and the common donor series is n1/research/overlap_adjoint_20261205/marked_locality.md: admitted \(H^2\succeq \frac12 I\), \(\|H\|\le13\), complex link exponential neighborhood, \(c_n=\binom{2n}{n}/4^n\), \(q=1023/1024\). The AP geometry, donor \((1+\mathrm{chir}\,\mathrm{sgn}H)/2\), and original massive factor \(1-m\) remain. This is not a Wilson inverse replacement.

## Local rather than global multiplicity in the complex box

Let the ordered marks be independent derivative labels \(a=1,\ldots,r\) attached to physical links \(e(a)\), with normalized adjoint Lie-generator norms at most one. Let \(k_e=\#\{a:e(a)=e\}\). On link \(e\) exponentiate its variables in the order defining the invariant derivatives, keeping the inverse in the backwards hop. Give each variable on that link radius \(\rho_e=(2048 k_e)^{-1}\). Thus the **sum on each one link**, not the sum over the entire lattice or all marks, is at most \(1/2048\). The original common complex estimates apply simultaneously: \(\|H(z)\|<16\), \(\|V(z)\|\le q\), \(V(z)=1-H(z)^2/256\), and
\[
 D(z)=\tfrac12 I+\mathrm{chir}\,H(z)\sum_{n\ge0} c_n V(z)^n/32 .
\]
For \(D_m\) multiply every marked term by \(1-m\). Each distinguished complex variable is differentiated once, so Cauchy costs \({\cal C}_{\mathbf k}=\prod_e(2048k_e)^{k_e}\le6144^r\prod_e k_e!\). In particular distinct links cost **only \(2048^r\)**; the previous convenient \(r!6144^r\) is not paid. General tangent lengths multiply the bound by their product. This ordering allows noncommuting marked directions sharing one link.

## True route, not maximal endpoint distance

Expand each \(H V^n\) hopping polynomial in original Wilson monomials. A matrix element from \(Y\) to \(X\) is a sum of actual lattice walks with at most \(2n+1\) hops, including its possible AP phases. The coefficient containing every mark must use **every distinct physical marked edge** somewhere along the walk; otherwise its dependence on that edge's variables is absent. Multiple variables on the same link can arise in one traversal, so require that link only once. Let \(L(X,Y;\mathcal E)\) be the shortest such walk length in the periodic graph, with \(\mathcal E\) the actual edge set. Set \(n_0=\max(0,\lceil(L-1)/2\rceil)\). Every term \(n<n_0\) has zero marked endpoint block. The donor series tail and Cauchy therefore give
\[
 \|P_X\partial_{\mathbf a}D_m P_Y\|
 \le512 |1-m|\,{\cal C}_{\mathbf k}\,q^{n_0}.
\]
There is no site-count factor in this operator norm for support projections \(X,Y\). Allowing direction choices on both endpoints and graph wrapping gives the honest \(L\). This can exceed a radius-to-one-mark bound by the entire connecting path. It also implies a boxed-completion comparison: if two **full admitted** backgrounds agree on the interior links and ordered marks of a box, every term in the difference of the marked blocks must visit a changed link outside the box as well as traverse every mark. Insert the resulting longer \(L_{\rm exit}\) and double 512. Do not apply this to an isolated box's Wilson kernel unless that kernel has its own certified gap.

## Volume-independent trace norm for the mixed kernel

Choose any anchor marked link \(e_0\). Replace all its variables by zero, leaving every other complex marked link and the exterior unchanged (call the operator \(H_0(z)\)). A full mixed coefficient equals the same coefficient of \(D(z)-D(z|_{e_0=0})\). The local difference \(E=H-H_0\) consists of just the original forward and reverse endpoint hops, each of rank at most six and operator norm at most \(1/2047\). Hence \(\|E\|_1\le12/2047\), including at complex points. The actual donor \(V-V_0=-(HE+E H_0)/256\) has trace norm at most \(\|E\|_1/8\). In particular
\[
 \|H V^n-H_0 V_0^n\|_1
 \le \|E\|_1\big(q^n+2n q^{n-1}\big)
\]
by telescoping \(V^n-V_0^n\) with the true ordering; interpret the \(n=0\) extra term as zero. The mixed coefficient of each low-degree difference vanishes even as a *whole operator* if no walk can traverse every marked edge. Take \(L_*(\mathcal E)\) the minimum walk length now with free endpoints, or take \(L(X,Y;\mathcal E)\) for a compressed block. Applying Cauchy in trace norm gives
\[
 \|P_X\partial_{\mathbf a} D_m P_Y\|_1
 \le \frac{|1-m|}{32}\frac{12}{2047}
 {\cal C}_{\mathbf k}\sum_{n\ge n_0}(q^n+2n q^{n-1}).
\]
For a full derivative omit the projections and use \(L_*\). For a difference of two assumed admitted full completions, the mixed route additionally meets a changed link and the front trace constant doubles: the anchor subtraction is taken separately on each background, each with a one-link difference, so no large-volume \(H-H'\) trace cost appears. This is a bound on the actual overlap's nonadditive mixed directions, not a shell measure or physical normalized Ward estimate. At \(r=2\), the fast literal sign-resolvent contact packet gives a stronger explicit decay constant and more detailed placement; no conflict.

## Use the actual raw sources at zeros

For fixed ordered \(2p\) fine pin rows, the physical Berezin coefficient is the usual plus-exponent raw complementary Pfaffian polynomial. Insert derivatives of \(CD_m\) by differentiating this polynomial, not by using \(D_0^{-1}\). Each set partition \(\mathcal P\) of the derivative labels, with one genuine bilinear \(\partial_B(CD_m)\) for each block \(B\), gives an undivided cofactor bound
\[
 {\rm Vol}_{\wedge}(\text{pins})\ F_{p+|\mathcal P|}
      \prod_{B\in\mathcal P}\tfrac12\|\partial_B(CD_m)\|_1 .
\]
This follows from skew Takagi expansion of each bilinear and the original ordered complementary exterior bound; overfull insertions vanish. Each linked block gets its own marked-edge itinerary. A disconnected partition need not visit edges in another block and is not assigned spurious joint decay. For the actual blocked polynomial, include the independent derivatives of each \(Q_b\) pin and the prescribed same- or cross-depth contact from axial_block_contacts.md; the literal fine–coarse contact can have block-scale \(b^{-5/2}\) at separation \(O(b)\). Apply the preceding estimate after these coefficient factors have been differentiated and their actual supports chosen. Neither continuation through physical zero modes nor the improved combinatorics is a lower bound on the signed terminal source normalization.

Exact geometry control: on a straight fine ray, with distinct consecutive marked edges \(e_1,\ldots,e_s\), the free-endpoint required itinerary has \(L_*=s\), not a farthest-marker radius from the ray midpoint. For a return block rooted at the start of that ray before half the periodic circumference, \(L\ge2s\) if the entire trajectory remains in that axis ring; in higher dimensions the same lower bound follows from projecting each hop to its longitudinal coordinate, provided the marked ray lies before half the period. A single link repeated \(r\) times still requires a single traversal, and the radius budget gives the appropriate \(k_e!\) cost. The exponentially fast literal D12 check remains independent of these polynomial vanishing controls.
