# R167: actual retained one-link gap on a coherent held cone

D06 Issue #300 / PR #303, operator Renko6626, native Dot lane coherent_second167. Input 757581676bcc9c82f6413dee0b21aa0df3a0dc09, frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Original Wilson–Majorana, positive smooth representative \(\mu_*\) of R163, equal even all-AP with \(\beta=4\log N\) and its homogeneous strict-inner mass; the pointwise bound also permits the admitted real mass profiles where the R165 Hess bound holds. Exact inputs: R165 retained_fermion_hessian165.md 8cee5ac717ed2d3facd0214323414b976f412643 and retained_gauge_schur165.md 46278eb57ea0f650b9123cbc93c4525967306aef; first F4 color from mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507, R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c, R84 center_quotient_covariant_transport.md cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1; retain the R166 first-strong-only counterexample actual_retained_schur166.md f2c44d6be251f727b4b92f90b00108c3b0d4601b. No signed conditional law is used.

## Exact local retained cone

Integrate one fixed full F4 color \(S\), or any predetermined trimmed subset of that color. Fix one retained link \(e\notin S\) and put \(Y\) for all other retained links. The free variable is \(u=U_e\in S^3\), in the unit quaternion metric. Its six incident faces are distinct; when one has a first editable edge, that edge is the only such edge in the face and belongs to a distinct first star. Indeed two distinct stored links occur together in at most one elementary face for \(N\ge4\): perpendicular edges must share a corner and uniquely determine a face, and parallel edges must be opposite neighbors on it. Write \(m\le6\) for these affected first stars.

For each affected first star \(j\), orient the six faces in its staple convention. Its variable staple sum is exactly \(B_j^0+L_j u\), where \(B_j^0\) is the sum of the five other unit staples and \(L_j\) is the real orthogonal map on quaternion space given by multiplying fixed unit factors on the left and right and possibly applying conjugation (which is inversion on unit quaternions). This follows by isolating the one occurrence of the stored link \(e\) or its inverse in the remaining three edges of that face. Hence its length is \(r_{A_j}(u)=\sqrt{|A_j|^2+1+2A_j\cdot u}\), where \(A_j=L_j^T B_j^0\). Each of the other \(6-m\) faces through \(e\) is entirely held except for \(e\), and its half trace is \(D_\ell\cdot u\), for unit \(D_\ell\), by the same orthogonal-factor argument. Relative to Haar, the exact retained conditional log density, up to a constant, is
\[
  \sum_{j=1}^m \log Z_{\mathrm{vMF}}(\beta r_{A_j}(u))
   +\beta\sum_{\ell=1}^{6-m}D_\ell\cdot u+F_{\mathrm{eff}}(Y,u).
\]
The induced relative fermion term is the true normalized R165 log ratio, not a new approximation.

Require that every unaffected first staple norm be at least \(3/8\), and that for some unit \(b\) one has simultaneously \(|A_j-5b|\le3\) and \(|D_\ell-b|\le3/5\). This is a closed held-observable cone condition (the potential witness lies in compact \(S^3\)). A gauge transformation induces real orthogonal maps \(O_f\) on each stored link; \(B_j^0\) transforms by \(O_j\), \(L_j\) by \(O_j L_j O_e^{-1}\), so \(A_j,D_\ell,b\) transform by the same \(O_e\). Thus the condition is gauge invariant. The affected norms satisfy \(r_{A_j}\ge1\) for *every* \(u\); hence R165 estimates hold on the entire second one-link sphere, with no discontinuous restriction on \(u\).

## One well on the exact sphere

Write the log weight as \(\beta F(u)\). The classical part is \(G=\sum_j r_{A_j}+\sum_\ell D_\ell\cdot u\). Subtracting this in the pure gauge term leaves a Hessian \(O(1)\) from R165; the true \(F_{\mathrm{eff}}\) Hessian is \(O(H_\beta)\), \(H_\beta=C(1+\log\beta)^2\), with constants independent of volume. A global extremum of each remainder has zero gradient and geodesic integration bounds its sup gradient by \(\pi\) times its sup Hessian. Therefore the gradient and Hessian of \(F-G\) are each at most \(1/100\) for large \(\beta\).

For a star term set \(a=|A_j|\), \(v=A_j/a\). Then \(2\le a\le5\): the upper bound holds because it sums five unit staples up to isometry. The distance from \(5b\) to the line of \(A_j\) is at most \(3\), whence \(|v-(v\cdot b)b|\le3/5\), and \(v\cdot b>0\) directly from the cone. Thus \(v\cdot b\ge4/5\). For a held term \(v=D_\ell\), the same perpendicular bound follows from \(|D_\ell-b|\le3/5\), and \(v\cdot b\ge1-(3/5)^2/2>4/5\). Each term is \(j(t)\) at \(t=v\cdot u\), with \(j(t)=\sqrt{a^2+1+2at}\) for a star or \(j(t)=t\) for a held face. A star has \(j'=a/j\ge2/3\) and \(j''=-(a/j^2)j'\le0\); a held face has \(j'=1,j''=0\). On \(S^3\),
\[
 \nabla^2 j(t)=j''(t)\nabla t\otimes\nabla t-tj'(t)g,\qquad
 \Delta j(t)=-3tj'(t)+j''(t)(1-t^2).
\]

Let \(r_c\in(0,\pi/2)\) have \(\sin r_c=5/8,\ \cos r_c=\sqrt{39}/8\), and \(\Omega=\{d(u,b)\le r_c\}\). On \(\Omega\), \(t\ge (4/5)\cos r_c-(3/5)\sin r_c=\sqrt{39}/10-3/8>6/25\). Thus each term has Hessian at most \(- (2/3)(6/25)g\). On the antipodal cap \(t=-x\) with \(x\in[6/25,1]\). For a star, the bracket in \(\Delta j=j'[3x-(a/j^2)(1-x^2)]\), multiplied by \(j^2/a\), is
\[
 3x(a+1/a)-1-5x^2\ \ge\ (15/2)x-1-5x^2\ \ge\ 1/2.
\]
The last inequality holds by concavity and the two endpoints. Since \(a/j^2\ge a/(a+1)^2\ge5/36\), each star contributes \(\Delta j\ge5/108\); each held face contributes at least \(3(6/25)\). On the annulus \(r_c\le\theta=d(u,b)\le\pi-r_c\), the unit inward polar direction \(T=(b-(b\cdot u)u)/\sin\theta\) satisfies
\[
 v\cdot T\ge (4/5)\sin\theta-(3/5)|\cos\theta|
         \ge 1/2-3\sqrt{39}/40>1/32 .
\]
Six terms and the \(1/100\) derivative perturbations therefore give respectively \(-\nabla^2F\ge g/2\), \(\Delta F\ge1/5\), and \(|\nabla F|\ge1/10\) on these sets. A uniform bound \(|\Delta F|\le C_0\) on the entire sphere follows from the same formulas (\(j\ge1\) for stars).

For the exact normalized conditional \(\nu\), let \(L=\Delta+\beta\nabla F\cdot\nabla\), \(\phi=e^{-\beta F/2}>0\). Then \(-L\phi/\phi=(\beta/2)\Delta F+(\beta^2/4)|\nabla F|^2\), at least \(\beta/10\) off \(\Omega\) for large \(\beta\) and at least \(-C_0\beta/2\) on it. Weighted integration by parts on the closed sphere gives \(\int h^2(-L\phi/\phi)d\nu\le\int|\nabla h|^2d\nu\) by completing the square in \(2(h/\phi)\nabla h\cdot\nabla\phi-(h^2/\phi^2)|\nabla\phi|^2\). The smooth cap \(\Omega\) is a convex geodesic ball of radius \(<\pi/2\). Its restricted weighted Neumann gap is at least \(\beta/2\): for a first nonconstant Neumann eigenfunction use integrated weighted Bochner, with \(\mathrm{Ric}-\beta\mathrm{Hess}F\ge\beta g/2\) and outward squared-gradient derivative \(-2\mathrm{II}(\nabla_{\tan}h,\nabla_{\tan}h)\le0\). Subtract the local cap mean of an arbitrary test to get \(h\). The local inequality controls \(\int_\Omega h^2d\nu\) by \(2\beta^{-1}\int_\Omega|\nabla h|^2d\nu\), and the Lyapunov inequality controls the complementary integral by \(10\beta^{-1}\int|\nabla h|^2d\nu+5C_0\int_\Omega h^2d\nu\). This proves the actual one-link diffusion gap \(\ge c\beta\), with no whole-sphere convexity assumption or density-ratio comparison.

## Actual probability at one fixed link

At an original \(\mu_*\) sample take \(b=U_e\). For any affected first star let \(S_0=L_j U_e\), \(S_1,\dots,S_5\) be the five other unit staples, and \(U_j\) its originally sampled first link. By the exact oriented trace pairing, \(|S_l-U_j|^2=2I_{p_l}\). These sampled first links are used only as certificates, not conditioning variables. Orthogonality of \(L_j\) and weighted Cauchy–Schwarz give
\[
 |A_j-5U_e|^2=
 \left|\sum_{l=1}^5(S_l-U_j)-5(S_0-U_j)\right|^2
 \le (5+25)\sum_{l=0}^5|S_l-U_j|^2
 =60\sum_{p\ni j} I_p .
\]
Thus \(\sum I_p\le3/20\) guarantees the broad cone bound \(3\). A held-only incident face satisfies \(|D_\ell-U_e|^2=2I_p\), so \(I_p\le9/50\) guarantees its bound \(3/5\). These are at most six fixed-star six-face clusters and at most six fixed single faces, with uniformly bounded diameter. For sufficiently large even \(N\) each has a translated internal-patch representative, also across a periodic seam. R84 at \(s=15/16\), Markov, the fixed-cluster union, and the \(\mu_r\to\mu_*\) bounded-event superpolynomial transfer yield local failure \(O(e^{-(9/64)\beta})+\mathrm{sp}=O(N^{-9/16})+\mathrm{sp}\); held-only faces cost \(O(N^{-27/40})\) if present.

For unaffected-star failure separately use R154's old global first-staple estimate: if \(|B_i|<3/8\) then \(\sum_{p\ni i}I_p\ge45/8\) for every orientation, and the exact fixed six-face moment and union over at most \(4N^4\) first links give \(O(N^{-547/32})+\mathrm{sp}\). This is the already controlled FIRST-staple exception, not a union of second-link cone failures. Projecting the original certifying events to the actual \(Y\)-marginal gives fixed-\(e\) failure \(O(N^{-9/16})+O(N^{-547/32})+\mathrm{sp}\), at homogeneous base mass. Its square root already pays an \(N^{1/5}\) scalar price for a uniformly bounded single-link error, not an extensive union, a simultaneous retained-mask estimate, a physical source bound with possible additional volume or amplitude factors, or the covariance of the retained normalized mass prediction. The R166 balanced-sign obstruction violates the broad cone and is not contradicted.
