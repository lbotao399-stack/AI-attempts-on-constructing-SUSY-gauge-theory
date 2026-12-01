# An all-base complex gauge-orbit tube and mixed jets of the physical history law

Wilson–Majorana, Issue #138, task cliff40-04, C15. The immutable input is PR #274 at `27703e60f87b0c81f45105b621154eae2a89afbb`. The issue identifies Renko6626 as assignee. Local research and scope checks by OpenAI Codex. This packet uses arbitrary nonempty finite exact raw histories from the bare Wilson action with the original antiperiodic gluino. All ratios, intermediate fields, tags, strengths and patch parameters are those of the executed calendar. Below \(t=\beta_{\mathrm{last}}p_{\mathrm{last}}>0\) and \(T=\max(1,t)\). The earlier levels are unrestricted within the stipulated route. The real mass condition is bare \(m>0\), or \(m=0\) for statements about the scalar history law itself.

**Result.** At every real terminal field there is an open neighborhood including simultaneous complex rotations at all sites with an \(\ell^2\) budget and residual independent bond moves with an \(\ell^1\) budget. On it the normalized *original history measure* has bounded total variation. All mixed normalized derivatives in these directions have an explicit bound, uniform in volume at their stated norms. On an even terminal torus the \(\ell^2\) scaling for the unregrouped measure is sharp on the equal-radius checkerboard orbit. The three distinctions that matter here are the full history law versus any one of its moments, gauge-orbit versus independent cycle deformations, and bare zero mass versus a tuned critical mass.

## Scalar, signs and suppliers

* October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` 36–79,123–136,146–155 gives both kinds of native tags, the actual prediction, the positive Haar normalizer and the probability law for the last noise. `YM/Branch/Covariant.lean` 56–72 proves covariance on the very same tags and its calendar version.
* Recipient `cfdabc5d342474f46eaf425c24367afaa7c2d2e3:n1/research/october_recovery_20261125/ROUTE.md` §§0–1 specifies the calendar and the distinction between simultaneous fermion substeps on one incoming gauge field and successive gauge stages with new integrated fields. `dcca26f87e9dd50114da3be53f0aa06591ec14cc:n1/research/cliff40_20261126/01/composed_kernel_and_gap.md` (4)–(8),(11)–(13) fixes the oriented kernel and the two source contacts. `actual_massive_history_tube.md` at the stated PR input constructs the original-history scalar at every such depth and proves its sparse lower bound (2) and the held positive-mass block bounds (3). These are inputs.
* November `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/QCD/Runnel/Token.lean` 31–35,69–78: each Crop consumes a holomorphic bounded block and its actual real determining support, and Pack pays the exact support sum in both rows and columns. Our estimate controls a particular family of raw normalized mixed jets. Transverse determining support at an arbitrary real base remains an open supplier to this definition. PR #273's conditional inverse is not an input.

Write \(h\) for the complete real gauge and tag history before the terminal gauge target. In the recipient convention its finite positive measure \(d\pi\) contains the bare gauge density, each preceding noise and every tag likelihood, and the original scalar
\[
 f(h)=\det(c)^{1/2}\,\mathrm{Pf}(C_f M)/\mathrm{Pf}(C_f),
 \qquad M=D_W(m;U_0)+q^T c^{-1}q .
\]
The superscript \(T\) denotes transpose, distinct from the scalar \(T\) above. This uses the physically rescaled composed fermionic covariance \(c\) and mean \(q\) at the actual history. At \(m=0\) use the continuous Pfaffian polynomial, possibly zero pointwise; the inherited theorem proves positive total mass. For \(Z\) a terminal fundamental field and \(P_b(h)\) its actual last predictor, define \(k_Z=\Phi(t)^{-|E|}\exp[t\sum_b\operatorname{tr}(Z_bP_b^{-1})/2]\), where \(\Phi(t)=\int_{SU(2)}e^{t\operatorname{tr}(u)/2}\,du\). Set \(D(Z)=\int k_Zd\pi\), \(\nu_Z=k_Zd\pi/D(Z)\) when \(D(Z)\ne0\); no factor \(1/2\) is used in the total variation norm of a complex measure. Thus \(\|\nu_V\|_{\rm TV}=1\) for real \(V\).

A real terminal site gauge lifts to the nested retained centers, with any compatible real periodic extension on finer sites. Along real adjoint paths the internal changes telescope, all spin charges are untouched, and every color transformation on a Berezin fiber has determinant \(+1\). The previous noise and \(f\) are invariant under the matched changes of variables, including across the thermal seam. October covariance therefore gives \(D(g\cdot U)=D(U)\) for every real terminal gauge and real terminal field. At fixed finite volume all raw scalar functions are entire on the product of complex groups by compact domination. The identity extends in both variables: near the identity of each group the exponential coordinates for a real Lie basis complexify a full-dimensional real open box. Apply one-variable uniqueness successively, translate such boxes, and use connectedness of \(SL_2(\mathbb C)\). Hence \(D(g\cdot W)=D(W)\) for all complex groups and fields, even at possible zeros.

## A mixed domain with a volume-independent variation bound

For arbitrary complex site matrices and residual link matrices write the left polar decompositions
\[
 g_x=e^{H_x}u_x,\qquad W_b=e^{S_b}V_b ,
 \quad r_x=\|H_x\|\,,\qquad d_b=\|S_b\| ,
\]
with Hermitian traceless \(H_x,S_b\), compact \(u_x,V_b\), and defining operator norms. Put \(Z_b=g_xW_b g_y^{-1}\) for \(b:x\to y\),
\(\theta=t\sum_b\sinh d_b,\ \ell=t\sum_b(\cosh d_b-1)\). If \(\theta<\pi/2\), then
\[
 \|\nu_Z\|_{\rm TV}\ \le\ \sec\theta\,
  \exp\!\left[\ell+t\sum_{b:x\to y}
   \{\cosh(r_x+r_y)-1+e^{r_x+r_y}(e^{d_b}-1)\}\right].       \tag{1}
\]
In particular every real terminal base, all labelled histories, and an arbitrary dense set of site rotations satisfy the common bound
\[
 \|r\|_2\le(4\sqrt T)^{-1},\qquad
 \|d\|_1\le(8T)^{-1}
 \quad\Longrightarrow\quad D(Z)\ne0,\quad \|\nu_Z\|_{\rm TV}\le 2e^2 .  \tag{2}
\]

To prove it put \(V'_b=u_xV_bu_y^{-1}\). For \(d_b=0\) compare \(e^{H_x} V'_b e^{-H_y}\) with \(V'_b\). Expand \(e^{\pm H}=\cosh r\,I\pm\sinh r\,N\), \(N=N^*, \operatorname{tr}N=0, N^2=I\) when \(r>0\). The terms involving a single \(N\) have purely imaginary trace after multiplication by \(P_b^{-1}\), since cyclically they have the form \(\operatorname{tr}(N U)\) for \(U\in SU(2)\). The terms involving zero or two \(N\)'s have normalized trace of absolute value at most one before multiplication by their hyperbolic factors. Thus the increment in the **real part** of the halftrace is at most \(\cosh r_x\cosh r_y-1+\sinh r_x\sinh r_y\). The residual difference in the normalized trace is bounded by \(e^{r_x+r_y}\|W_b-V_b\|=e^{r_x+r_y}(e^{d_b}-1)\). Insert these bounds in the modulus of the original kernel and integrate. Its real comparison integral is \(D(V')=D(V)\). On the other hand the inherited sparse inequality gives \(|D(Z)|=|D(W)|\ge D(V)e^{-\ell}\cos\theta\). This proves (1), including the orientation on incoming edges.

For (2), \(r_x+r_y\le1/2\) and \(\sum_b(r_x+r_y)^2\le16\sum_xr_x^2\) because the four-dimensional oriented lattice has eight incident ends per site, counted with multiplicities. The Taylor integral estimate \(\cosh a-1\le a^2\cosh(1/2)/2\) for \(0\le a\le1/2\) gives \(t\sum(\cosh(r_x+r_y)-1)\le1\). Since \(e^{1/2}<2,\ e^{1/8}<2\), the residual part of the exponent costs at most \(4t\sum d_b\le1/2\), and both \(\ell\) and \(\theta\) are at most \(2t\sum d_b\le1/4\). This proves the claimed constant.

## Every ordered orbit jet and a residual transverse family

Choose real skew-Hermitian traceless site profiles \(A_i=(A_{ix})\) with \(\|A_i\|_{2}^2=\sum_x\|A_{ix}\|^2\), and terminal link profiles \(B_j=(B_{jb}),\;B_{jb}\in\mathfrak{su}(2)\) with \(\|B_j\|_{1}=\sum_b\|B_{jb}\|\). For a fixed real \(V\), use
\[
 g_x(\mathbf z)=e^{z_kA_{kx}}\cdots e^{z_1 A_{1x}},\qquad
 W_b(\mathbf w)=e^{w_l B_{lb}}\cdots e^{w_1 B_{1b}}V_b,\qquad
 Z=g(\mathbf z)\cdot W(\mathbf w).
\]
Write \(\partial_*\) for differentiating each distinct parameter once at zero. Directions, sites and bonds may repeat, and positions within each specified ordered product are retained. If a profile is zero the corresponding derivative is zero. Otherwise use polyradii \((4k\sqrt T\,\|A_i\|_2)^{-1}\) and \((8lT\|B_j\|_1)^{-1}\) for the two families (absent when their counts are zero). By submultiplicativity and the singular values of each exponential,
\(r_x=\log\|g_x\|\le\sum_i |z_i|\|A_{ix}\|\) and similarly for \(d_b\). Minkowski's inequality puts the entire closed polydisc in (2). Cauchy's formula, applied against every bounded complex test function of the *original* history, gives
\[
 \sup_{V\ {\rm real}}\|\partial_*\nu_Z\|_{\rm TV}
 \le 2e^2(4k\sqrt T)^k(8lT)^l
       \prod_i\|A_i\|_2\prod_j\|B_j\|_1.                         \tag{3}
\]
An empty product and its count-dependent factor are \(1\). At finite volume the density and its derivatives are dominated on compact parameter sets, so testing against all bounded functions recovers the variation of the actual differentiated density. This is a uniform real-base estimate for dense longitudinal directions and a summably weighted family of genuine independent link perturbations. For example a single physical target link is allowed anywhere. There is no inferred exponential penalty for its distance from the source. The derivatives in (3) act on the normalized law itself, so simultaneous score contacts and normalization derivatives are included.

For a bounded history insertion \(F\) taking values in any of the finite-dimensional weighted physical coefficient spaces, differentiating its normalized conditional expectation costs (3) times \(\sup_h\|F(h)\|\). In particular, take \(G\), \(M^{-1}q^T c^{-1}\) and \(-M^{-1}C_f^{-1}\) with their exact original spin charge, original-source rows and signed factors as displayed in `actual_longitudinal_mixed_support.md`. For \(m>0\) the pointwise two-sided weighted cell norm supplier is (3) of `actual_massive_history_tube.md`; it can be inserted here before taking Cauchy integrals. For explicit terminal insertions use their actual holomorphic germ on this same domain in the numerator, including every explicit derivative. Nonlinear and commuting insertions are taken in the full Berezin polynomial before integrating their fields, with all original contact terms. For \(m=0\) the scalar law and its jets above are valid; the ratio of a general source insertion to a possibly zero held scalar is not used there. No critical trajectory or source-dictionary norm is assumed.

## Sharpness and what is still missing

On a simple terminal torus with even sides at least four, rotate every black site by \(e^{r\sigma_3}\) and leave white sites fixed. Each terminal link then has polar radius \(r\). For \(n\) black sites the exact positive measure obeys at every real \(V\)
\[
 n(\cosh r-1)\log\Phi(t)
 \ \le\ \log\|\nu_{g\cdot V}\|_{\rm TV}\
 \le\ 8nt(\cosh r-1),\qquad D(g\cdot V)=D(V)>0 .               \tag{4}
\]
The checkerboard and arbitrary independent-set proofs, together with a simultaneous weighted orthogonality bound for distinct real stars, are in `actual_dense_orbit_variation.md`. In particular \(\log\Phi(t_0)>0\) at any \(t_0>0\) by strict Jensen; \(\log\Phi(t)/t\) is nondecreasing by convexity. Uniform raw variation on these fields for \(t\ge t_0\) is therefore equivalent to \(nt(\cosh r-1)=O(1)\). A fixed nonzero width or per-site Gaussian width \(r=c/\sqrt{t}\) at late strength gives extensive growth in its logarithm as \(n\) grows. This remains a signed-integral statement even on this explicitly zero-free locus: regrouping before an absolute value can change the budget.

Independent matching deformations are treated in `actual_dense_matching_phase.md`; the true mixed endpoint-mark Ward estimates and the real-marginal dense independent directional control are in the other two notes. The unrestricted all-real-base norm over arbitrary simultaneous transverse marks, microscopic prices of the determining gauge reads, and C15 membership under critical tuning remain open. The words “support” for mark locations in these results do not supply the full real LocalOn property required by the November source.

