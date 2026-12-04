# Arbitrary-strength buffered Wilson link clusters preserve the AP mass contact

Use the native fine Wilson–Majorana charge orientation and independent onsite bare-mass probes from RG_NATIVE_WEAK_NONFLAT_WILSON_CONTACT. Take even \(N\), physical real \(m=\mu/N,\ |\mu|\le1\), flat reference AP temporal seam, and equal spatial probe positions \(x,y\) with temporal separation \(t/N\in[\delta,1/2]\). Let the only nonidentity background links be in a uniformly bounded number of clusters. Each cluster has bounded graph diameter in the 4D torus, with all changed links and their endpoints inside it. The clusters' pairwise cyclic graph distances and their distances from both probes are at least \(\delta' N\). Each link can have **arbitrary strength in \(SU(2)\)**, no commutativity or reflection assumptions. Then for all sufficiently large \(N\), uniformly in these backgrounds,
\[
 D_U\ \text{is invertible},\qquad
 |H_U(x,y)-H_0(x,y)|\le C_{\delta,\delta'}N^{-9}.
\]
Constants may depend on fixed diameter and cluster count. Hence the exact spin-resolved original AP mass coefficient and its negative sign survive such clusters, including the antipode, despite neither global \(\eta=O(N^{-1})\) nor total-strength smallness.

## Uniform inverse for the infinite-volume finite cofactor interface

Use the actual infinite massless flat Wilson matrix \(D_{0,\infty}\) on \(\mathbb Z^4\), with the same real gamma convention after translation away from the finite AP seam. Its Green function \(G_\infty\) acting on finitely supported columns is in \(\ell^2\): the actual Wilson symbol inverse is \(O(1/|p|)\) near the sole zero and smooth away, and the squared pole is locally integrable in four dimensions. In that domain \(D_{0,\infty}G_\infty f=f\). For a fixed cluster let \(E\) embed all its endpoint spin/color coordinates and write the true hopping perturbation \(V_\infty=E B E^\dagger\). Define
\[
 T_\infty=I+E^\dagger G_\infty E B.
\]
If \(T_\infty w=0\) for \(w\ne0\), set \(\psi=-G_\infty EBw\in\ell^2\). Then \(E^\dagger\psi=w\) and \((D_{0,\infty}+V_\infty)\psi=0\). For **actual** gauge links and zero bare mass, however,
\[
 \operatorname{Re}(D_{0,\infty}+V_\infty)
 =\frac12\sum_\rho (I-T^U_\rho)^\dagger(I-T^U_\rho)\succeq0,
\]
with \(T^U_\rho\) the genuine unitary covariant shift. Thus \(\psi\) is invariant under every shift. The pointwise norm of \(\psi\) is constant on connected \(\mathbb Z^4\) because color transport is unitary; an \(\ell^2\) such field is zero. This contradiction proves invertibility for every physical link pattern, with no smallness assumptions. The actual finite family of translated endpoint/link shapes of bounded diameter and compact products of \(SU(2)\), continuity of the matrices and absence of zeros give a uniform bound on \(\|T_\infty^{-1}\|\). This is specific to true Wilson geometry: arbitrary signed matrix perturbations need not have this property.

## Return to the original AP clocks

At bounded relative displacement the finite AP flat source blocks for \(m=\mu/N\) converge to the infinite massless Green blocks uniformly for \(|\mu|\le1\). Away from a fixed small ball around \(p=0\), this is uniform ordinary Riemann convergence (including the shifted temporal grid). Inside the ball one bounds the continuous and finite discarded contributions by \(C\epsilon^3\) using the actual uniform inverse estimate \(C/|p|\); the closest sampled AP point satisfies \(|p|\ge\pi/N\) and the usual translated dyadic box counts bound the finite sum. Bounded relative phases do not change these estimates. If a bounded cluster crosses a finite AP seam, choose one local lift of its sites to the lattice cover and absorb the corresponding signs into \(E\), separately in each cluster; in that basis both the finite free blocks and the physical perturbation use the same local seam-free convention. All trace readouts are unchanged.

Thus each diagonal cluster block of \(T_N=I+E^\dagger G_0EB\) converges uniformly to its \(T_\infty\) analogue with bounded inverse. Here \(E\) embeds the union and \(B\) is block-diagonal by cluster. Every off-diagonal cluster block is \(O_{\delta'}(N^{-3})\) by the actual AP kernel bound in the weak nonflat theorem and uniform finite dimension. Inverting about the diagonal yields \(\|T_N^{-1}\|\le C\) uniformly, and exact Woodbury gives
\[
 G_U-G_0=-G_0 E B T_N^{-1}E^\dagger G_0.
\]
The finite link perturbations have uniformly bounded \(B\); both outside free factors connecting \(x\) or \(y\) to a cluster are \(O_{\delta'}(N^{-3})\). Hence the actual macroscopic cross-propagator perturbation is \(O(N^{-6})\) in both directions. The Majorana factor \(\frac12\) and spin-color trace in the original Hessian then give the stated \(O(N^{-9})\) perturbation. Since the actual flat margin is at least \(6N^{-6}/32^2\), the strict negative native cross contact holds uniformly at both ordinary separated clocks and the antipode for sufficiently large \(N\).

No averages over arbitrary histories, extensive defect families or actual signed gauge typicality are claimed. A compactness theorem does not give an explicit small \(N\) threshold for the strongest arbitrary-strength case. This is the physical *bare mass cross coefficient*, not the full electric/magnetic Ward source or a scoring closure.
