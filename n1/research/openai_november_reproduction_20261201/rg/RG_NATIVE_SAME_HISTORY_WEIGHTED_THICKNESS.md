# Native same-history thickness for separated AP mass probes

Keep the original Wilson–Majorana AP seam and two original on-site mass probes \(x,y\) at the same spatial point with cyclic time distance comparable to \(N\). Work in the existing light comparison regime \(m=\mu/N,\ |\mu|\le1\), where the free pointwise estimate \(\|G_0(z,w)\|\le C_0(1+d(z,w))^{-3}\) and the inherited signed free mass contact \(-H_0\ge c_\delta N^{-6}\) hold (with the same probe time fractions). No heavy endpoint or actual tuned history claim is made. All distances are periodic spacetime maximum distances.

A history changes genuine adjoint Wilson links in bounded-diameter clusters with disjoint bounded endpoint spaces \(E_j\), centered at \(z_j\). Put \(D_U=D_0+\sum_j E_j V_j E_j^*\) with \(\|V_j\|\le C\epsilon_j\); \(\epsilon_j\) is a maximum link matrix change up to fixed cluster size. As in the prior interface work assume that each single-cluster inverse \(I+G_{0,jj}V_j\) has uniformly bounded inverse. For sufficiently weak clusters this follows directly from the bounded local \(G_{0,jj}\). No original mass source is evaluated on a flattened connection. Allow a second history \(V\) in the same class with its own cluster packing.

Let \(k(a,b)=(1+d(a,b))^{-3}\), and assume in each history
\[
 M=\sup_i\sum_{j\ne i}\epsilon_j k(z_i,z_j)\le \kappa/C_*,\qquad
 B=\sup_{a\in\Lambda}\sum_j\epsilon_j k(a,z_j)\le B_*,
\]
where \(\kappa<1\) is fixed and \(C_*,B_*\) do not depend on \(N\). Fixed offsets within a cluster have been absorbed in \(C_*\). For the difference between these two actual histories, let \(\delta_\ell\) bound each changed oriented bond matrix of \(D_U-D_V\), including seam fields, with representative \(u_\ell\). No geometric packing of the difference support beyond the individual hypotheses is needed. Define the physical two-mark thickness
\[
 \mathcal T_{x,y}(U,V)=\sum_\ell \delta_\ell
       \{k(x,u_\ell)+k(y,u_\ell)\}.
\]
Then for the original same-history separated native mass Hessian \(H_U=\tfrac12\operatorname{tr}[G_U(x,y)G_U(y,x)]\),
\[
 |H_U-H_V|\le C_\delta N^{-6}\mathcal T_{x,y}(U,V).\tag{1}
\]
The AP signs and transport phases remain in the actual expressions; absolute kernels are used only for bounds. In particular \(\mathcal T_{x,y}(U,0)<c_\delta/(2C_\delta)\) implies the inherited signed margin \(-H_U\ge c_\delta N^{-6}/2\). At the same coupling and bare history, the two mass insertions and the actual separated time fraction have not changed.

## Weighted interface and dressed pointwise estimates

Set \(T_j=V_j(I+G_{0,jj}V_j)^{-1}\) and let \(G_{\mathrm{off}}\) be the free interface with zero diagonal blocks. Woodbury with the diagonal resummed gives
\[
 G_U=G_0-G_0 E T(I+G_{\mathrm{off}}T)^{-1}E^*G_0.
\]
Here \(T=\operatorname{diag}T_j\), \(E\) embeds all endpoints, and no inverses of \(V_j\) are needed. It follows from \((I+G_0^{\rm int}V)=(I+G_{\rm off}T)(I+G_{\rm diag} V)\), with \(T=V(I+G_{\rm diag}V)^{-1}\). The block \(\ell^\infty\) row sum of \(G_{\mathrm{off}}T\) is at most \(\kappa\). Thus its Neumann expansion converges and contains the actual ordered native paths. Each path with \(r\) visits, including repeated nonconsecutive visits, is bounded up to constant endpoint factors by
\[
 C^{r}\left(\prod_{\nu=1}^{r}\epsilon_{j_\nu}\right)
 k(a,z_{j_1})\prod_{\nu=1}^{r-1} k(z_{j_\nu},z_{j_{\nu+1}})\,k(z_{j_r},b),
 \qquad j_\nu\ne j_{\nu+1}.
\]

The improvement over a source-to-interface \(\ell^2\) estimate is to reserve one long edge of a path. At least one edge has length \(\ge d(a,b)/(r+1)\), and replacing its kernel by \((r+1)^3k(a,b)\) leaves either one chain rooted at \(a\) or \(b\), or two chains with these roots. Sum from the roots toward the removed edge, assigning the weight of each visited vertex exactly once. A root-to-first-cluster step costs at most \(CB_*\), while all internal transitions cost at most \(\kappa\), regardless of summation direction; the scalar bound is symmetric and weights are always charged to the new vertex. Consequently the one- and two-chain absolute sums are bounded by \(CB_*\kappa^{r-1}\) and \(C B_*^2\kappa^{r-2}\), respectively, with the second used only for \(r\ge2\). Summing the at most \(r+1\) eligible edges and summing in \(r\) proves \(\|G_U(a,b)\|\le C k(a,b)\) for all physical endpoints, including probes adjoining weak link clusters. No presumption of a sign for the dressed inverse is needed.

## Exact difference on the original two histories

Resolvent differencing is exact:
\[
 G_U-G_V=-G_U(D_U-D_V)G_V.
\]
Each changed bond is charged once, making the original \(x\to y\) difference bounded by \(C\sum_\ell\delta_\ell k(x,u_\ell)k(u_\ell,y)\), and likewise for \(y\to x\). By the triangle inequality at least one of the two edge distances from \(u_\ell\) is macroscopic; hence the bound is \(\le C_\delta N^{-3}\mathcal T_{x,y}\). Telescoping the physical product in \(H_U-H_V\), the other factor has the just-proved bound \(CN^{-3}\). This gives (1) without an integral interpolation through possibly singular histories. It is a two-history stability estimate for the same physical insertions, not a subtraction of unmarked source contacts or a statement about continuum mass tuning.

## Thick native configurations and a conditional probabilistic criterion

For illustration, choose an arbitrary-strength \(L\)-separated strong core, \(L^4\ge\Lambda N\), with \(\Theta(N^3)\) available bulk sites. Keep weak centers a fixed large distance \(R\) from strong centers and from each other by only the fixed endpoint-disjointness spacing, not scale \(L\). There remain \(\Theta(N^4)\) weak sites. Weak strengths are bounded by \(e/N\) uniformly and may be near or incident upon a mass probe. The four-dimensional ball counts \(\#B(a,s)\lesssim (1+s/L)^4\) for the strong core give off-diagonal weighted row bound \(C(R^{-3}+N/L^4)\) (using \(L\) in place of \(R\) for rows at other strong centers). The corresponding bound at arbitrary points is \(C(1+N/L^4)\), and at a probe separated by \(b\) from the strong core it is \(C((1+b)^{-3}+N/L^4)\). To see this split at radius \(L\): only \(O(1)\) points inside that ball require their nearest-distance bound; dyadic shells above \(L\) sum \(O(N/L^4)\). Weak centers cost \(Ce\), using the ordinary four-dimensional count and \(\sum_z k(a,z)\lesssim N\). Thus \(R,\Lambda,b\) sufficiently large constants and \(e\) sufficiently small give the original signed native margin with strong points only a fixed large distance from the probes, no macroscopic buffer. Uniform single-cluster inverse remains required for admissible strong cores. A coarse \(L\)-net can have these near strong sites added by removing only \(O(1)\) neighboring net points. This differs from the earlier arbitrary-strength affine-sheet cancellation: a generic strong three-dimensional sheet does not meet this absolute weighted row hypothesis at fixed spacing.

A correlated random update supported on such certified charts yields \(E|H_U-H_V|\le C_\delta N^{-6}\sum_\ell E[\delta_\ell]\{k(x,u_\ell)+k(y,u_\ell)\}\) for fixed candidate locations, or its conditional version on a good chart. Thus actual shell-by-shell expected thickness and chart probability would suffice for a probabilistic continuity bound, without independent link assumptions or replacing the absolute law. Without actual estimates of these quantities one must not infer ambient typicality; an annealed sign would additionally need control on the complement. The certified finite-thickness result is independent of any stochastic statement, and does not increase the reviewed score.

The verifier uses actual AP Wilson matrices with exact finite-field arithmetic to check both original probe directions, resummed single-cluster Woodbury with distinct admissibility charts, contact product telescoping, and sparse periodic weighted path controls. Finite-field arithmetic checks identities and signs of algebraic terms; the uniform norm estimates are analytic.

Replay output: **144,540** exact comparisons, including two 144-dimensional native AP systems, prime 1009, native contact residues 565 and 270, 5,981 seam-crossing periodic-long-edge controls and 11,659 interior long-edge controls.
