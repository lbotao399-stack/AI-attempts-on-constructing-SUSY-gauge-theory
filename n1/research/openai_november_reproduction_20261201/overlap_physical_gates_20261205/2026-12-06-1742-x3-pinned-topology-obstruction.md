# X3: localized exact topology obstructs a uniform microscopic pinned-mark comparison

Use the earlier fixed finite-action native interface defect with \(|\mathrm{ind}\,D_U|=4\), placed in a fixed-radius patch of the even AP \(N^4\) lattices for all sufficiently large \(N\). In a common AP frame the fundamental links differ from identity only on a fixed finite set. Let \(D_0\) be the free AP overlap on that same lattice and \(\Delta D=D_U-D_0\). Let \(S\) be the endpoint sites of the altered links, and \(d(x,S)\) the periodic distance. The statement compares actual admitted histories, not a matrix model.

The two nearest-neighbor gapped Hermitian Wilson kernels \(G_U,G_0\) have difference supported on \(S\) in both arguments and uniform admitted gaps. Their sign difference is the integrated resolvent difference with \((G_U-it)^{-1}(G_U-G_0)(G_0-it)^{-1}\) up to sign. Exponential conjugation by \(e^{\pm a d(\cdot,S)}\), at common sufficiently small \(a>0\), changes each finite-range kernel by less than half its uniform gap. This gives uniform off-support resolvent blocks bounded by \(C e^{-a d(\cdot,S)}(g^2+t^2)^{-1/2}\) on both sides. Integrate in \(t\), using the overlap sign formula and uniform bounded Hermitian link difference, to obtain
\[
\|\Delta D(x,y)\|\le C e^{-a[d(x,S)+d(y,S)]}.
\]
The constants depend on the fixed defect size, not ambient \(N\). With \(w(x)=e^{-a d(x,S)/2}\) this yields \(\|\Delta D\,v\|_{\ell^1}\le C\|w v\|_{\ell^2}\) by Cauchy–Schwarz and finite-dimensional spin/color bounds.

The free AP inverse has a cutoff-uniform \(\ell^1\to\ell^2\) norm, although its \(\ell^2\to\ell^2\) norm grows as \(N\). By AP Fourier translation a column squared norm is bounded by \(C V^{-1}\sum_p h(p)^{-1}\); \(h(p)\gtrsim |p|^2\) near its isolated zero and has a positive lower bound away from it. AP shifts exclude exact zero. Dyadic shells of counts \(O(V r^4)\) beginning at \(r\asymp N^{-1}\) give a uniform bound in four dimensions. The triangle inequality for the convolution columns therefore proves the claimed \(\ell^1\to\ell^2\) bound.

For every unit vector \(\psi\) in the actual exact zero space, \(\psi=-D_0^{-1}\Delta D\psi\), hence \(\|w\psi\|_2\ge c>0\). Choose one cutoff-independent radius \(R_*\) so that the squared weight outside the patch \(B=\{d(x,S)\le R_*\}\) is less than \(c^2/2\). Then \(\|1_B\psi\|^2\ge c^2/2\) for all such normalized zero vectors. The index forces at least four complex exact zero vectors of one net chirality; the fixed embedded defect has fixed index sign. Thus the literal projector \(E_0\) obeys \(\operatorname{Tr}(1_B\Pi_\sigma E_0)\ge c'>0\) with that chirality. In particular a site in the bounded patch has the same kind of lower bound divided by \(|B|\); using the entire fixed patch avoids any \(N\)-dependent choice of the marked site.

For the genuine nonnegative linear activity mark
\[
b_B(U)=\operatorname{Tr}\!\left(1_B\Pi_\sigma\Re(D_\eta^{-1}-I)\right),\qquad
D_\eta=\eta+(1-\eta)D,\quad 0<\eta\le\tfrac12,
\]
this geometric zero-mode contribution implies \(b_B(U)\ge c''/\eta\) on the defect background (nonzero modes have a nonnegative contribution and the exact zero eigenvalue contributes \(\eta^{-1}-1\)). On the free AP identity background, the same mark is \(b_B(0)\le C_B\eta\): the spectral formula \(\Re(D_\eta^{-1}-I)=\eta(1-\eta)(1-H)/[\eta^2+(1-\eta^2)H]\) is bounded above by \(C\eta H^{-1}\), and the preceding free Fourier integral bounds its local diagonal. Consequently even for microscopic \(\eta=N^{-1}\) the ratio between these two literal histories is at least \(c_B\eta^{-2}\). The estimate applies to an allowed fixed finite sum of positive single activity marks at sites in the predetermined patch.

This rules out a uniform pointwise near-free transfer of the pinned mark by improving the older crude RN oscillation bound with algebra alone. No claim is made on the actual normalization or probability of the topological defect neighborhood under the marked Pfaffian law. An integrated pinned estimate could still exploit action cost, Pfaffian suppression, or spectral probability. The floated-reader theorem is unchanged.
