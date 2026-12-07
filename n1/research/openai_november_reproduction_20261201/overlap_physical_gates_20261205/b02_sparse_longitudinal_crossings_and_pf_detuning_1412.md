# Native coherent sparse longitudinal crossings and actual Pfaffian detuning

The earlier alternating-layer note exhibits a folded exact native high zero. Here we record the signed orientation argument for arbitrary nontrivial coherent binary masks, its sparse raw-band escape, and the strictly positive massless Pfaffian detuning for the alternating family. Physical AP and the original fundamental collar remain fixed. The estimates are pointwise and do not give an unconditioned gauge probability.

The signed-resolvent lemma excludes true zeros when the longitudinal sine has a fixed sign and is nonzero on at least one layer. In the semidefinite case its null space reduces the time Wilson kernel and is supported where the sine is zero. The restricted field agrees there with a constant-angle time-only kernel, at angle zero or π. A zero of the first has constant temporal modulus and cannot have this proper support; the second has no overlap zero. A nonzero transverse sine gives signed coercivity. A transverse doubler angle π or longitudinal sign change near π instead gives an accretive Wilson polar unitary and no zero. Thus the remaining blocks are the longitudinal sign-changing windows near zero.

At the alternating midpoint \(k_1=-t/2\), the folded \(p,p+\pi\) kernel is \(B(p)+r\gamma_5+aJ\tau_1\), where \(H_0(p)=\gamma_5(-\cos p+i\gamma_4\sin p)\), \(B(p)=\tau_3H_0(p)\), \(r=1-\cos(t/2)\) and \(a=\sin(t/2)\) up to orientation. The commuting corrections \(aJ\tau_1-r\cos(p)H_0(p)\) have norm sum less than one, so the sign of the kernel with these corrections is \(B(p)\). The remaining correction \(r[\gamma_5+\cos(p)H_0(p)]\) has norm \(r|\sin p|\). The gapped sign-resolvent identity bounds the change in true overlap from \((I+\gamma_5 B(p))/2\) by \(C r|\sin p|\). In particular the four soft singular values at the true charged AP detuning \(\eta\) are comparable to \(|\sin(\eta/(2N))|\) when \(p=\eta/N\). This also supplies the midpoint input to the full alternating-family estimate below.

## Robust crossing for arbitrary nontrivial coherent binary layer mask

Fix a finite even cutoff and any binary mask of occupied layers with \(0<\rho=M/N<1\). At the same charged-periodic temporal resonance and \(k=(k_1,0,0)\), work in one irreducible two-spin block, in the real basis where \(\gamma_5,\gamma_4,J\) and the periodic time shifts are real. Here \(k_1\) can provisionally range continuously, interpreted physically as allowing a frozen Cartan toron as well as a raw spatial momentum. For all \(0\le t\le t_{\max}\ll1\), \(-t\le k_1\le0\), \(H\) differs in norm by \(O(t_{\max})\) from the free time-only involution. Its negative eigenspace is thus a real rank-\(N\) vector bundle over this parameter triangle, with a smooth orientation (for instance transport the free negative frame along each radial line). Fix a real orientation on the \(\gamma_5=-1\) subspace. Let \(F(k_1,t)\) be the determinant of the orthogonal projection from this oriented negative \(H\) eigenspace onto the \(\gamma_5=-1\) subspace. The equality
\[
 F=0 \quad\Longleftrightarrow\quad
 \operatorname{ker}D\text{ contains a nonzero }\gamma_5=+1\text{ vector}
\]
is exact: projection failure is precisely a negative-\(H\) vector in pure plus chirality, on which \(\gamma_5\operatorname{sgn}H=-I\). In contrast, the determinant of the off-diagonal block of \(\operatorname{sgn}H\) would incorrectly also count overlap-one modes.

At \((k_1,t)=(0,0)\) the free kernel in this chirality is precisely the constant temporal vector (real dimension one in this irreducible block). In restriction to its complementary time Fourier modes the projected map has rank \(N-1\), and the left null vector is the constant \(\gamma_5=-1\) spinor. The derivative of \(\operatorname{sgn}H\) at the free involution is \((\dot H-H_0\dot H H_0)/2\). Between those two constant modes \(\dot H=J(\dot k_1+\rho\dot t)\), because the derivative of the spatial Wilson cosine correction is zero there. This matrix element survives the sign derivative, since \(H_0=-\gamma_5\) on constant modes and \(J\) anticommutes with \(\gamma_5\). Differentiating the negative spectral projection \((1-\operatorname{sgn}H)/2\) then proves the real determinant has linear part \(c(\dot k_1+\rho\dot t)\) with \(c\ne0\): the other \(N-1\) projection pivots are nonzero. Thus \(F(0,t)\) and \(F(-t,t)\) have opposite signs for all sufficiently small \(t>0\) at this fixed cutoff.

At the two exact endpoints, the signed resolvent lemma proves invertibility for **every** \(t\in(0,t_{\max}]\): the sine profile has one sign, is zero on one of the two types of layers, and is strictly nonzero on the other type. Therefore neither endpoint determinant crosses zero as \(t\) increases, and their opposite signs persist throughout the interval. By continuity at least one \(k_*\in(-t,0)\) is a **true native zero** at each fixed \(t\) and mask. This argument asserts existence and chirality in each real two-spin block, not uniqueness of the zero or smooth dependence on parameters.

## Sparse genuine high zeros beyond any fixed deletion

Suppose in addition that the layers are isolated at distance at least two and write \(d_{\max}\) for the largest circular gap between successive active layers. The exact \(k_1=0\) local dimer calculation applies: after the same spin diagonalization each layer transmits the two scalar channels with factors \(e^{\mp\mu(t)}\) and all free steps have factor one. The stable forward/backward solutions have kernels attenuated by \(e^{-|\mu|\ell}\) on any arc crossing \(\ell\) active layers. There are at most \(C d_{\max}\) possible temporal endpoints per such \(\ell\) from a given point, and conversely for the column estimate. The true phase denominator is bounded below by \(1-e^{-|\mu|}\) uniformly since at least one defect is present. Summing this geometric series and using the same bounded local forcing and reconstruction as in the transfer proof gives the improved native bound
\[
 \|D(k_1=0)^{-1}\|\ \le\ C_t d_{\max} .
\]
It is uniform in \(N,M\) and the actual combined charged twist, for each fixed common coherent \(t>0\). (The constants are not uniform as \(t\downarrow0\).) The native Wilson sign resolvent also gives \(\|D(k_1)-D(0)\|\le C |k_1|\) uniformly. Hence every actual crossing above satisfies \(|k_*|\ge c_t/d_{\max}\).

For instance take regularly spaced \(M\to\infty\) isolated layers with stride \(d=N/M\to\infty\) on the original canonical cutoff sequence. Select the nearest raw spatial momentum \(2\pi n_1/N\) to the exact root \(k_*\). Set the common frozen direction-one charged Cartan link phase to \(k_*-2\pi n_1/N\), of magnitude at most \(\pi/N\), and add the same active layer angle \(t\) relative to it. This is precisely within the existing bounded principal spatial toron range. The unchanged common H commutes with it; all true plaquette and collar bounds are the same. The actual raw spatial block then realizes \(k_*\) exactly and \(|n_1|\ge c_tN/d_{\max}-1\gtrsim c_t M-1\), outside any fixed raw spatial deletion for large \(M\). Its deletion complement contains this complete spatial block, so \(RDR\) genuinely has a kernel. Thus there are true high Schur poles even in a regularly spaced **zero-density growing** layer sequence. Directions two and three, as well as all temporal AP/color rules, have not been modified.

A generic arbitrary orthogonal deletion that anticipates the null space can of course remove these particular vectors; this is a failure of the standard fixed **raw low band** mechanism, not a lower bound for every adapted deletion. These are selected coherent Pf-null configurations. No normalized Gibbs-measure shock, sign of the full physical reflected square, score change or replacement of the original regulator follows.


## All longitudinal channels in the alternating family, and positive-Pf detuned fields

The alternating mask permits a two-parameter estimate near the explicit crossing with no fictitious sign change. Set \(\delta=k_1+t/2\) and use any actual folded pair \(p,p+\pi\), \(|p|\le\pi/2\). Let \(D_t(\delta,p)\) be the literal folded block and \(D_{\rm free}(\delta,p)\) the block at \(t=0\), with longitudinal momentum \(\delta\). On the whole small-\(t\) parameter box the finite Hermitian Wilson symbols have a uniform gap. All \(\delta,t\) derivatives of their stencil matrices are bounded there. Differentiating the sign difference using the gapped resolvent, or integrating its second mixed \(\delta,t\) derivative, gives
\[
 \|\partial_\delta[D_t(\delta,p)-D_{\rm free}(\delta,p)]\|\le C|t|.
\]
At \(\delta=0\) the exact midpoint calculation above gives the stronger \(C t^2|\sin p|\). Hence
\[
 \|D_t(\delta,p)-D_{\rm free}(\delta,p)\|
 \le C\big(|t|\,|\delta|+t^2|\sin p|\big).
\]
The exact free folded singular floor is comparable to \(\sqrt{\delta^2+\sin^2(p/2)}\) on this box by the free overlap symbol at its unique origin zero and its compact gapped complement. (The \(\pi\) folded partner is uniformly gapped for \(|p|\le\pi/2\) here.) Taking \(t\) sufficiently small gives the same two-sided order for the **actual** least singular value. In particular the entire sign-changing window \(|\delta|<t/2\) in this alternating family is nonsingular except for \(\delta=p=0\). The previous signed argument covers all the other spatial sectors.

For fixed small commensurate \(t\), real \(\eta\ne0\) arbitrarily close to zero therefore gives an actually invertible full overlap with positive original massless Pfaffian. On these histories the standard high inverse on the escaping spatial blocks nonetheless diverges at scale \(N/|\eta|\) as \(\eta\to0\); its range is not limited to Pf-null histories. At \(\eta=0\) there are exactly eight complex zero slots: all four spin slots at temporal constant in the tuned longitudinal block of each conjugate charged line, with opposite \(k_1\). Each of those singular values, rather than only their minimum, has order \(|\eta|/N\) nearby. For the upper bounds on the four low singulars per charged line, compare to the folded free block by the midpoint norm error \(O(t^2|\sin p|)\) and use the four unperturbed soft singulars; the lower bound above applies to every singular. All other singular values remain positive at each fixed \(N\). Thus in this one-dimensional coherent angular family,
\[
 \operatorname{Pf}(C D_\eta)\asymp_N p_{\rm red}(D_{\eta=0})\,|\eta/N|^4 .
\]
The fixed-\(N\) two-sided estimate describes actual massless Pfaffian suppression of this pole along its coherent detuning line, not the transverse codimension or conditional Hubbard/Haar volume of those fields under the unconditioned physical law.

## Appendix: exact \(k=0\) transfer, inverse \(O_t(N)\) for isolated layers

Here take active layer mutual circular distance at least two, as in the true separated-layer families. At zero spatial momentum \(H_0=\gamma_5(-C_4+\gamma_4 S_4)\) is an exact dimer involution. In each two-spin irreducible block choose \(\gamma_4=\sigma_3,\ \gamma_5=\sigma_1,\ J=-\sigma_3\), reversing \(t\) for the other Clifford orientation if needed. Then \((H_0u)_+(n)=-u_-(n+1)\), \((H_0u)_-(n)=-u_+(n-1)\) in the lifted temporal frame with the true charged twist. An active layer couples exactly its two incident dimers and no others. Different active layers at distance two may share a physical free site, but use its two orthogonal spin halves in separate dimers. On one affected block choose the partner basis determined by its unitary dimer pairing. The exact Wilson matrix and sign are
\[
 H_{\rm layer}=\begin{pmatrix}A&I\\I&0\end{pmatrix},\quad
 A=r\sigma_1-a\sigma_3,\quad r=1-\cos t,\quad a=\sin t,\qquad
 \operatorname{sgn}H_{\rm layer}
 =\frac1s\begin{pmatrix}A&2I\\2I&-A\end{pmatrix},\quad s=(4+2r)^{1/2}.
\]
This formula follows by diagonalizing \(A\), since \(A^2=2rI\); each corresponding scalar two-by-two block has one positive and one negative eigenvalue. No tails outside the two incident dimers occur in this special zero-spatial-momentum block.

Write \((x,y)\) for center spin values, \((b,d)\) for left neighbor \((+,-)\) and \((e,c)\) for right neighbor. In the above block basis the partner vector is \((-c,-b)\). The homogeneous equation \((\epsilon+\gamma_5)u=0\) is exactly
\[
 2c=-ax+(r+s)y,\quad 2b=(r+s)x+ay,\quad
 sd=2y+rc+ab,\quad se=2x-ac+rb .
\]
Set \(v=r+s,\ B=(v^2+a^2)/(2v),\ \Delta=2+rB\). Solving gives \((e,c)^T=T(b,d)^T\) with
\[
 T=\begin{pmatrix}\alpha&-\nu\\-\nu&\alpha\end{pmatrix},\qquad
 \alpha=sB/\Delta,\qquad \nu=a(2/v+B)/\Delta .
\]
Equality of its two diagonals follows from \(r^2+a^2=2r\) and \(s^2=4+2r\); the offdiagonals are directly equal on substitution. Unitarity of the exact sign on the affected dimers, and its equality there to \(-\gamma_5 u\) on a solution, gives \(|d|^2+|e|^2=|b|^2+|c|^2\), namely \(T^*\sigma_3T=\sigma_3\). Consequently \(\alpha^2-\nu^2=1\), \(\alpha>0\), and \(T=\exp(-\mu\sigma_1)\), \(\sinh\mu=\nu\) with the sign of \(\mu\) matching \(a\). Identical coherent positive defects therefore commute, and the free transfers between unaffected consecutive sites are the identity. This argument includes their real signs and does not apply an absolute-value inverse to fake attenuation.

For the inhomogeneous equation with RHS \(2\gamma_5 f\), the same four local linear equations supply an additive source on each transfer and a bounded local reconstruction of the central spinor. The eliminated denominators \(v,\Delta,s\) are all uniformly bounded away from zero for the fixed small angle. Each original forcing spin component occurs a bounded number of times (at most one incident transfer equation before reconstruction); hence the \(\ell^2\) norm of fused sources is bounded by \(C_t\|f\|_2\). Diagonalize the common \(\sigma_1\) once. Each scalar transfer is now either \(1\) or \(e^{-\mu}\) in one channel and \(1\) or \(e^{\mu}\) in the other. Solve the former forward and the latter backward; in both directions every partial propagation factor is at most one. The exact original twist produces denominator \(1-z^{\pm1}e^{-|\mu|M}\), \(|z|=1\). For \(H_{\rm hol}=I\) the AP sign is \(z=-1\), so its modulus is at least one. For arbitrary common \(H_{\rm hol}\) it is at least \(1-e^{-|\mu|}\) because there is at least one active layer. Thus scalar inverse kernel entries are bounded by a fixed \(C_t\) and their row/column sums by \(C_tN\). The free-to-center reconstructions preserve this estimate. The charged block satisfies
\[
 \|D(k=0)^{-1}\|\le C_t N
\]
uniformly in the count and spacing of all such separated coherent layers and in the actual holonomy phase. The neutral color is the free AP block with the same \(O(N)\) scale. In a high orthogonal compression within \(k=0\), (2) gives at worst \(O_t(N^2)\) for its inverse; a sharper \(O(N)\) bound for arbitrary compressions is not claimed.

This deterministic resolvent behavior can coexist with a growing-rank obstruction for the sufficient Neumann method. It does not establish a massless Pfaffian probability estimate or the physical reflection-positivity gate.
