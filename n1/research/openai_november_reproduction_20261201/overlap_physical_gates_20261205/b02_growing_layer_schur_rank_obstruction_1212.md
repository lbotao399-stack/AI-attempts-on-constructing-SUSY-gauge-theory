# B02: how many low modes a growing stack of live slices forces into the Schur block

Consider the actual free AP adjoint overlap on the canonical \(N^3\times N\) lattice, a genuine frozen background in the common-holonomy construction. Take \(M\) distinct active time layers. Write \(W\) for the anchor weight, equal to one on each of those layers, and \(E_A\) for the orthogonal projection onto them. A high block formed by deleting rank \(q\) means an orthogonal projection \(R\) of codimension \(q\) and the embedded inverse \(S_R=R(RDR|_{\mathrm{ran}R})^{-1}R\), when it exists. No momentum-diagonal assumption on \(R\) is needed. Fix a finite anchor budget \(C>1\).

**Result.** If \(\|W S_R W\|\le C\), then \(q=\Omega_C(M)\) for all placements. For equally spaced layers with \(M\mid N\), and more generally quasi-uniformly spaced layers, \(q=\Omega_C(M^4)\). In particular the fixed-rank low Schur mechanism used for finitely many live layers cannot be made uniform simply by increasing their number, even at vanishing time density. This is an obstruction to that method under its required anchor bound, not to physical reflection positivity itself.

## A rank principle before special geometry

The massless free AP \(D\) is invertible. Since \(R(I-D S_R)=0\), \(D^{-1}-S_R=D^{-1}(I-D S_R)\) has rank at most \(q\). The same rank bound holds for its compression to any physical test space. If \(E\) is a projection onto a subspace of \(\mathrm{ran}E_A\), then \(EW=WE=E\) and \(\|E S_R E\|\le C\). By the singular-value min–max principle \(q\ge n_{>C}(E D^{-1}E)\), counting complex multiplicities. One can see this directly by intersecting the span of the right singular vectors with singular values exceeding \(C\) with the kernel of the rank-\(q\) correction.

## Any time placements: exact zero-spatial-momentum anchor

At spatial momentum zero and on each eigenspace of \(\gamma_4\), the free normalized donor is \(D=(I-T^{\pm1})/2\), with \(T^N=-I\) the actual AP shift. Its inverse is \(\sum_{s=0}^{N-1}T^{\pm s}\), since multiplication by \(I-T^{\pm1}\) gives \(2I\). Restrict to the selected times in cyclic order. For each distinct ordered pair of times, there is exactly one path among these \(N\) signed shifts, and its sign is whether that path wraps the fixed AP seam. Diagonal entries are 1. Thus this principal submatrix is exactly the AP sign-step matrix \(\sum_{j=0}^{M-1}T_M^{\pm j}\) on the ordered selected times, regardless of their spacings. Its two signs have the same singular values,
\[
\left|\sin\frac{\pi(j+1/2)}{M}\right|^{-1},\qquad 0\le j<M.
\]
Spin and adjoint color supply total multiplicity 12 for every \(j\). Consequently
\[
q\ \ge\ 12\,\#\{j:\sin(\pi(j+1/2)/M)<1/C\}
   \ =\ \frac{24}{\pi}\arcsin(1/C)\,M+O(1).
\]
At the earlier \(C=21\) anchor threshold this is asymptotically \(0.364M+O(1)\). Arbitrary off-momentum changes to the low projection cannot remove this obstruction.

## Equal spacing: no cancellation in the spatial Clifford component

Let \(\Delta=N/M\), use layer times \(0,\Delta,\ldots,(M-1)\Delta\), and diagonalize their restriction in spatial momentum \(p\) and coarse AP temporal label \(j\). Set \(\omega_j=2\pi(j+1/2)/N\). The exact projected inverse block is the alias average
\[
A(p,j)=\frac1\Delta\sum_{\ell=0}^{\Delta-1}
  D_{\rm free}^{-1}\bigl(p,\omega_j+2\pi \ell/\Delta\bigr).
\]
This follows by restricting the fine normalized temporal AP Fourier vectors to the selected times; each alias becomes the same coarse AP vector, with the normalization loss \(1/\Delta\). The formula sees the original AP seam, not a periodic replacement.

For a fine four-momentum \(k\), let \(s_\mu=\sin k_\mu\), \(a=\sum_\mu (1-\cos k_\mu)-1\) and \(h=\sqrt{a^2+|s|^2}\). Direct donor algebra gives
\[
D_{\rm free}^{-1}(k)=I-i\gamma\cdot s/(h+a)
\]
whenever the inverse is used here. Thus \(A=I-i\gamma\cdot b\) with real \(b\), and each singular value is \(\sqrt{1+|b|^2}\), including the three adjoint colors. In the spatial component the sine does not vary through the temporal aliases, and every denominator \(h+a\) is positive. A **single low alias** gives a lower bound on the spatial coefficient of the full sum; there is no temporal cancellation assumption.

For small fixed \(\eta>0\), take lattice momenta \(p_i=2\pi n_i/N\) with
\[
 \eta M\le n_1\le2\eta M,\quad
 |n_2|,|n_3|\le \eta M,\quad |j+1/2|\le\eta M ,
\]
using centered coarse AP representatives. Then \( \sin p_1\ge c\eta/\Delta\), and the principal alias has \(h+a=|s|^2/(h-a)\le C_0\eta^2/\Delta^2\) because \(h-a\) stays away from zero there. Therefore \(|b_1|\ge c_0/\eta\). Choosing \(\eta\le c_0/(2C)\) fixed gives at least \(c_C M^4\) fine spin/color singular directions above the anchor budget for all sufficiently large \(M\). Together with the rank principle this proves the quartic obstruction. It applies even when \(M/N\to0\), on any sequence admitting these equal spacings.


## Quasi-uniform placements: the same quartic lower bound

The two-sided gap condition \(c\Delta\le d_i\le C_1\Delta\) for consecutive layers also suffices. For a fixed small nonzero spatial \(p\), compress the spins further to the \(+1\) space of \(\gamma_{\rm sp}\cdot\sin p/|\sin p|\). Anticommutation kills the temporal Clifford term in that compression exactly. The resulting fine-time inverse is \(I-i|\sin p|B_p\), with \(B_p\) the positive scalar AP Fourier multiplier \((h+a)^{-1}\). At small \(|p|\), uniformly over the whole time Brillouin zone,
\[
 B_p\ \ge c\big(|p|^2+L_{\rm AP,N}\big)^{-1},\quad
 L_{\rm AP,N}=2-T-T^\dagger .
\]
Indeed \(h+a\lesssim |p|^2+4\sin^2(k_4/2)\) near the sole free low corner by the exact symbol, and elsewhere both the symbol and reciprocal comparison are bounded.

For the layer restriction \(J\), the inverse of \(J(|p|^2+L_{\rm AP,N})^{-1}J^\dagger\) is the minimum mass-plus-gradient energy of an extension of its input values on the selected layers. This follows by eliminating the complementary variables from the positive quadratic form. Take the actual AP piecewise linear interpolant of the \(M\) coarse values along the gaps, extending the first value with a minus sign after one wrap. Its gradient energy is exactly \(\sum_i |v_{i+1}-v_i|^2/d_i\), and its square mass is at most \(C\sum_i(d_{i-1}+d_i)|v_i|^2\), with the coarse AP convention also in the gradient sum. Hence
\[
 J B_p J^\dagger\ \ge\ c'\Delta
 (L_{\rm AP,M}+\Delta^2 |p|^2)^{-1}.
\]
For \(|p|\Delta\asymp\eta\) and coarse AP phase bounded by \(\eta\), it has at least \(c\eta M\) eigenvalues whose products with \(|\sin p|\) exceed \(c'/\eta\). The hermitian scalar compressed operator \(JB_pJ^\dagger\) makes these singular values of \(I-i|\sin p|JB_pJ^\dagger\) explicit. Count the \(c\eta^3M^3\) such spatial values and the six spin/color multiplicities (one half-spin subspace) to recover the quartic lower bound. This proof also works when the maximum gap alone is at most a fixed multiple of \(N/M\): greedily subsample a fixed fraction of the layers with comparable lower and upper gaps, merging a possible short final gap, and apply the rank bound on that subspace. Constants may depend on the gap comparison but not \(N\) or \(M\).

The arbitrary-placement AP reduction and the quasi-uniform variational reduction were found in the B02 lane. The equally spaced result above uses spatial component sign coherence, which gives a one-alias lower bound independently of any estimate on the discarded temporal aliases. A proof of ambient reflection positivity would need a different control of the growing Schur block or a replacement for the uniform high-anchor budget. Neither the regulator nor the assessment has changed.
