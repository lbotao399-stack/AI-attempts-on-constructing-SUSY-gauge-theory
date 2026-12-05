# Adjoint overlap E05 candidate: local first-block current-pair subtraction

## Input, statement and limits

Use unchanged main assessments of overlap C01/C02/C04/A07/E02: actual first factor-three block \(Q\) with coefficient \(1/9\) and precision \(3C\), actual lifted operator \(L=D_m+Q^TQ\) and inverse \(G\), original complete Majorana measure and clover current. Refer to uv20_exact_blocking.md at a905311353a44b5a1f2ada90d032f6bf88018248; accepted first-lift C01/C02 proofs at cf725256ec10b54dd856de1b31521df7cfd25844 and independent scope review at 45b715ec19f56cbb829a3d6868da497a4934ed94; C04 C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md at cdd662f8b3790a1e5a2241f22244d74822337f92; E02 ward20_current_and_defect.md at 82887f74aa304e60a705b9174eaff14353f9bd0f. The scored Wilson E05 note supplies acceptance scope, not a Wilson-measure result here.

Take a fixed physical four-torus of side \(\ell\), \(a=\ell/N\), \(N\to\infty\) through multiples of six, both fine and first coarse temporal extents even, original AP fermions and periodic gauge links, \(m_N\in[0,1]\) (including \(m_N=0\)), and \(\beta_N=4\log N/K\) for \(K>0\), so \(g_N^2=K/\log N\). The following is an exact one-shell decomposition and a local degree-four subtraction of its complete high current pair. The normalized discarded term tends to zero with any uniformly bounded gauge spectator, with even \(g_N^{-1}\) on both currents if desired. It does not claim E03/E08, full Ward convergence, or a continuum theory.

## 1. The exact first-block shell and the complete retained source

Use the original plus exponent, \(C^T=-C\) and original normalization. At fixed fine links insert the admitted normalized coarse kernel
\[
3^{-6V_c}\exp\!\left\{\tfrac32(\chi-Q\lambda/\sqrt3)^TC(\chi-Q\lambda/\sqrt3)\right\},
\qquad \int d\chi\,K=1 .
\]
The fine quadratic matrix becomes \(CL\). By C01 it is invertible with a volume and mass independent inverse bound even when \(D_m\) is singular. Complete the square with
\[
\lambda=\lambda_0+\xi,\qquad
\lambda_0=\sqrt3\,GQ^T\chi,\qquad
\langle\xi\xi^T\rangle_{\rm centered}=-G C^{-1}.
\tag{1}
\]
The sign follows directly from the plus exponent and the fixed ordered Berezin convention. The centered fine Pfaffian appears only as the exact Gaussian factor; the original physical partition is never replaced. The shift gives the full coarse quadratic coefficient with all original gauge dependence, and Haar disintegration stays the exact approved one.

Let \(J_x\lambda_x=\sum_a\gamma(F^a(x))\gamma_\mu\lambda_x^a\) be an actual E02 clover-current component, and \(R_y\lambda_y\) the other clover-current or the admitted clover-linear spectator row at \(y\), in the original order. Both rows retain all original color/spin coefficients and have cutoff-uniform bounded norm, also with any additional uniformly bounded local covariant insertion multiplying either row. Let \(f,h\) be smooth spinor test sections with the actual AP thermal spin structure (periodic spatial lifts and an antiperiodic temporal lift); their local pairing is periodic. Smooth tests compactly supported in a thermal coordinate patch are included by their smooth AP continuation. No periodic fermion test is substituted at the seam. The full paired coefficient, in physical units, has factor \(a\) since \(8-2(7/2)=1\). At fixed \(\chi\) its exact decomposition is
\[
a\sum_{x,y}\overline{f(ax)}\,J_x\lambda_{0,x}\lambda_{0,y}^TR_y^T h(ay)
\quad-\quad
a\sum_{x,y}\overline{f(ax)}\,J_xG_{xy}C^{-1}R_y^T h(ay).
\tag{2}
\]
The first term stays **in full and unchanged**, inside the actual induced coarse coefficient and its exact gauge Haar fibers. In particular no inverse of the coarse physical kinetic matrix or approximate high/low projector is used to define it. An original raw source coefficient on a \(D_m\)-kernel stratum is exactly the sum after coarse integration as well. At such a field the second term integrates to zero because its coarse-field-independent factor multiplies the original source-free fine \(\operatorname{Pf}(CD_m)=0\); the first retains the entire raw saturated coefficient. More generally on low singular-value subspaces \(\|D_m\psi\|\le c_*\|\psi\|/2\), C01 \(\operatorname{Re}L\succeq c_*I\) implies \(\|Q\psi\|^2\ge(c_*/2)\|\psi\|^2\). For an exact zero mode \(\psi\), the relation \(\psi=GQ^TQ\psi\) reconstructs it by the same mean from \(Q\psi/\sqrt3\). These are the actual first Wilsonian fluctuation and retained source, not a relabeled spectral projection. If one adds arbitrary further odd sources, their complete shifted Gaussian polynomial must be retained; the subtraction here is specifically the two-current coefficient with arbitrary additional bounded **gauge** spectators.


### Full left-tag Gaussian factorization, in the accepted C04 orientation

Distinguish \(C_f,C_c\). Put \(A_c=3C_c(1-QGQ^T)\), \(M=\sqrt3GQ^T\), and \(H_{\mathrm{src}}=GC_f^{-1}\) (not the donor Hermitian \(H\)). Let \(F\) stack every tagged fine row in its declared order, and introduce independent **left** odd tags as \(\eta^TF\lambda\). C04 gives, at each actual original gauge field and before coarse integration, the exact polynomial
\[
s_f\,e^{\chi^TA_c\chi/2}
       e^{\eta^T F M\chi}
       e^{\eta^T F H_{\mathrm{src}}F^T\eta/2},
\qquad
s_f=3^{-6V_c}\operatorname{Pf}(C_fL).
\tag{2a}
\]
Each exponential is even and finite. The centered physical field covariance in current-first order is \(-H_{\mathrm{src}}\); the left-tag quadratic exponent has the opposite sign because each left tag anticommutes with each odd field. For ordered distinct tag indices \(i_1<\cdots<i_k\), conversion from the coefficient of \(\eta_{i_1}\cdots\eta_{i_k}\) to the corresponding ordered row word uses the factor \((-1)^{k(k-1)/2}\). In particular the tag-linear mean product at two tags has coefficient minus the ordered product, and the tag-quadratic high term converts to the centered covariance appearing in (2).

After coarse Berezin integration, write the full original raw fine generating polynomial as
\[
\mathcal Z_{\rm src}(U;\eta)
=e^{\eta^T F H_{\mathrm{src}}F^T\eta/2}\,
  \mathcal Z_{\rm ret}(U;\eta),\qquad
\mathcal Z_{\rm ret}=s_f\int d\chi\,
 e^{\chi^TA_c\chi/2+\eta^TFM\chi}.
\tag{2b}
\]
The equality follows from (2a) and exact normalization of the inserted coarse kernel; it holds coefficientwise at every gauge field, with no division by \(s_f\), \(\operatorname{Pf}(C_fD_m)\), or \(\operatorname{Pf}(A_c)\). No inverse of \(D_m\) or \(A_c\) defines either term. Equivalently \(\mathcal Z_{\rm ret}\) is the raw polynomial multiplied by the inverse of the finite nilpotent tag Gaussian factor \(e^{\eta^T F H_{\mathrm{src}}F^T\eta/2}\), whose constant is one; this is a polynomial multiplication, not vacuum division. On the nonsingular physical set the original ordered covariance is \(-D_m^{-1}C_f^{-1}\); there the retained ordered pair is its difference with the high ordered covariance \(-GC_f^{-1}\). At physical zeros, (2b) is the definition of the split in raw minors. In particular \(\mathcal Z_{\rm ret}(U;0)=\operatorname{Pf}(C_fD_m)\) and the high term in the two-tag coefficient vanishes whenever this scalar is zero. Multiplying by additional bounded purely gauge factors commutes with this exact split. The E05 remainder estimate applies to the two-current coefficient only, not an arbitrary higher odd tag configuration.

## 2. Pointwise local differential expression and uniform error

Write \(K_{xy}(U)=-J_xG_{xy}C^{-1}R_y^T\). C02 and bounded rows imply for every fixed integer \(j\ge0\)
\[
\sup_{x,U,m}\sum_y d(x,y)^j\|K_{xy}(U)\|\le B_j<\infty,
\tag{3}
\]
with the usual harmless convention at degree zero. This follows by summing exponential decay on the original periodic site graph; no positivity of a pointwise inverse is used. For each pair choose \(r_{xy}\in\mathbb Z^4\) a nearest coordinate displacement on the cover, so \(\|r_{xy}\|_1=d(x,y)\). Let \(\epsilon_{xy}\in\{\pm1\}\) be the original AP sign needed to express the representative \(h(ay)\) as \(\epsilon_{xy}\tilde h(ax+a r_{xy})\) in its lifted thermal continuation. Ties can be decided consistently; the exact formula is independent of that convention up to the bound below. For a multi-index \(\alpha\) define
\[
k_\alpha(x;U)=\frac{a^{|\alpha|+1}}{\alpha!}
             \sum_y\epsilon_{xy}r_{xy}^\alpha K_{xy}(U),\quad |\alpha|\le4.
\tag{4}
\]
Taylor expansion is only on the *test* \(h\), not on fluctuating clover coefficients. The actual high term in (2) differs from
\[
 \sum_x\sum_{|\alpha|\le4}\overline{f(ax)}\,
            k_\alpha(x;U)\partial^\alpha h(ax)
\tag{5}
\]
by at most \(C \|f\|_\infty\|h\|_{C^5}\,V a^6=O(a^2)\) since \(V=N^4\). The coefficient total variation per degree is \(\sum_x\|k_\alpha(x;U)\|\le C_\alpha V a^{|\alpha|+1}=O(a^{|\alpha|-3})\); the highest degree-four coefficients are \(O(a)\). The same bound applies to external complete spin-index operator norm, without summing away spin entries. Every estimate is pointwise on the **entire admitted gauge support**.

The gauge transformations at each endpoint cancel in \(K_{xy}\) because the original rows intertwine adjoint spinors with physical spin outputs; thus (4) is gauge covariant (in fact invariant in the remaining color-free indices). The seam factor is scalar and unchanged. At this point the coefficients have exponential rather than strict gauge-link locality; the following approximation makes their physical locality explicit.

## 3. Strict link locality of the coefficients

Let \(H=\mathrm{chir}\,H_0\) be the donor Hermitian kernel, \(\frac12 I\preceq H^2\preceq169I\). Replace its sign by the actual gauge-covariant binomial path polynomial
\[
P_K(H)=\frac{H}{\sqrt{512}}\sum_{j=0}^{K}\frac{{2j\choose j}}{4^j}(1-H^2/512)^j .
\]
Its range is \(\le2K+1\), and the uniform operator-norm error is \(O((1023/1024)^{K+1})\). Put \(L_K=D_m^{(K)}+Q^TQ\), with \(D_m^{(K)}\) obtained from that sign polynomial, preserving all original AP link signs. For large enough \(K\), \(\|L_K\|\le3,\ \sigma_{\min}(L_K)\ge c_*/2\). Set
\[
G_{K,J}=\frac19\sum_{j=0}^J (I-L_K^\dagger L_K/9)^j L_K^\dagger .
\tag{6}
\]
The error to \(G\) is bounded by
\[
2c_*^{-2}\|L_K-L\| + (2/c_*) (1-c_*^2/36)^{J+1}.
\tag{7}
\]
This follows by the resolvent identity for the first term and the exact singular-value estimate for the tail of the normal-operator inverse. Each kernel term is built out of actual original links, adjoints, finite paths, and the exact \(Q\) transports. It preserves the original gauge covariance. \(Q^TQ\) paths have length at most sixteen. Hence the range and gauge-link dependence radius from \(x\) of any \(G_{K,J}(x,y)\) can be bounded by \(\mathscr R=(2J+1)\max(2K+1,16)\), with an extra fixed clover radius for the rows. Taking \(K,J=O(\log N)\) makes (7) at most \(N^{-12}\) uniformly and \(\mathscr R=O((\log N)^2)\). Constants depend on the actual gap and may be large; the requisite shrinking physical support \(a(\mathscr R+O(1))\to0\) is exact asymptotically.

In the coefficient construction only, replace \(G\) by \(G_{K,J}\). The exact split (1)–(2) and retained low source term are not changed. For \(|\alpha|\le4\), the difference in the row moment sum is bounded by
\[
C_\alpha(1+\mathscr R)^{|\alpha|+4}
   \big[N^{-12}+e^{-s\mathscr R/2}\big]
\]
for a fixed \(s>0\) from C02: inside the radius count sites and use (7), outside sum the exact exponential tail (the approximate kernel is zero). Including \(Va^{|\alpha|+1}\) leaves error \(O(a^2)\) or better asymptotically, and leaves the degree-four coefficient bound \(O(a)\). This proves genuine local link coefficients, not only locality in fermion test support or an uncontrolled spectral prescription.

For ordinary physical coefficient densities in place of (5), let
\[
\rho(z)=225/64-(525/8)z^2+(945/4)z^4,\qquad |z|\le1/2,
\]
and tensor four copies on the unit cell. It reproduces the value at 0 of polynomials through degree four, by integration, and \(\|\rho\|_{L^1}\le191/16\). Spread the coefficient \(k_\alpha(x;U)\) with the corresponding centered density \(a^{-4}\rho^{\otimes4}((s-ax)/a)\) in each physical cell. Integration against \(\overline f\partial^\alpha h\) differs from (5) by \(O(a^5)\) times the coefficient total variation and fixed smooth-test seminorms, hence by \(O(a^2)\). The same coefficient-density locality bound and highest-coefficient total variation hold. The profile product is periodic at the temporal seam because both tests have the original spin structure.

## 4. Joint fluctuating normalization and gate scope

Because the bounded high fine contraction is independent of \(\chi\), its coarse vacuum factor, integrated in \(\chi\) at each fixed original fine gauge field, is exactly the original \(\operatorname{Pf}(CD_m)\) times the same gauge weight. This is a consequence of the exact normalized Gaussian and holds also at Pfaffian zero, with no inverse of \(D_m\). The accepted measure theorem gives a nonnegative original gauge marginal and strictly positive \(Z_m\) on the declared real mass interval. Thus multiplying the pointwise subtraction error by any bounded original gauge spectator \(B(U)\) before either integration and dividing by original \(Z_m\) costs at most \(\|B\|_\infty\). The approximation error tends to zero in the true normalized pairing uniformly for bounded smooth-test seminorms, even with the factor \(g_N^{-2}=O(\log N)\) from two canonically rescaled currents. Highest subtraction coefficient total variation then remains \(O(a\log N)\). Low source transport stays exact at each gauge and mass, including mass zero; no original dynamical defect/contact is set to zero.

This checks candidate E05 on its actual overlapping current-pair test, with a physical one-shell decomposition, exact retained low contribution, ordinary local differential coefficients, shrinking original-link support, and vanishing normalized discarded part. It is not a substitution for the full E02 Ward identity. In particular the separate force pairing with the logarithmic derivative of the collar cannot be controlled by a uniform bound on that force, and no derivative of arbitrary bounded gauge spectators was assumed or used. A distinct review should check the fixed table interpretation and calculations before any score award.

