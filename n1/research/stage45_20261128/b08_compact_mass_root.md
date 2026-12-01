# A scalar mass root with the full compact first-block gauge law

This note gives a finite-volume result for the Wilson–Majorana route toward B08 and C15. The earlier [first-step root][earlier] fixes the retained coarse links at identity. Here the exact normalized compact block is used and every retained coarse link is integrated with its induced positive body weight. The scalar condition is an explicit gauge-invariant projection of the retained quadratic kernel. It is a different condition from the thermal Ward determinant tested at separation \(N/3\). [Physical Ward determinant][ward]

Use the periodic fundamental Wilson gauge lattice of side \(N\in3\mathbb N\), periodic spatial and antiperiodic temporal fermions, \(\beta=4/g^2\), and \(V=N^4\) fine sites. Let \(U\) be the fine links, \(B\) the retained coarse links, \(Q(U)\) the exact rooted 81-site forest average with coefficient \(1/9\), and
\[
 L(U,m)=D_W(U,m)+Q^\dagger Q,\quad
 P_m(U)=\operatorname{Pf}_{\rm or}(C L(U,m)),\quad
 S_m(U)=I-Q(U)L(U,m)^{-1}Q(U)^\dagger.
\]
The pinned \(L\) and the exact output \(3S_m\) are the repository operators. On \(|m|\leq d=1/2592\) positivity of \(P_m\) follows by continuation from large positive mass using the proved compact accretive gap. Retained sources and higher degrees are present in the exact block. The scalar condition below evaluates its quadratic coefficient at zero retained and original sources. [Compact inverse and oriented block density][inverse] · [Full output and sources][output]

At a fixed coarse site \(x\), let \(\mathcal T^x_B(y,x)\) transport from \(x\) to \(y\) along a shortest coordinate-ordered coarse path. It acts by the adjoint representation and by the appropriate antiperiodic seam factor. Fix a translation-invariant rule for ties. Set
\[
 M_x(U,B;m)=\frac1{12}\operatorname{Re}\operatorname{tr}
       \sum_{y} S_m(U)_{xy}\mathcal T^x_B(y,x).
 \tag{1}
\]
The product in the trace has both endpoints at \(x\) and is gauge invariant. The coarse-link conditional law is exactly \(K_g(B\mid U)=\prod_E K_g(B_E\mid U)\) from the 81-path block. Each factor integrates to one. [Exact normalized gauge kernel][gauge-kernel] Write \(d\nu_{\mu,g}\) for the positive probability obtained by normalizing \(P_\mu(U)e^{-\beta S_W(U)}K_g(B\mid U)\,dU\,dB\), where \(S_W(U)=\sum_p(1-\operatorname{tr}_{\bf2}U_p/2)\).

There are positive constants \(C,c\), depending only on the fixed block and kernel parameter \(\kappa\), such that for \(g\le1\), \(|m|\le d/2,\ |\mu|\le d/2\) and compatible \(N\), setting
\[
 \epsilon_{g,N}=g^2\left(1+\frac{|\log g|}{V}\right)+e^{-cN},
\]
one has
\[
 \left|\partial_m^j\left(
      \mathbb E_{\nu_{\mu,g}} M_x(U,B;m)-\frac m{1+m}\right)\right|
 \le C\epsilon_{g,N},\qquad j=0,1.
 \tag{2}
\]
For the derivative the sea mass \(\mu\) is held fixed. In particular, for \(\epsilon_{g,N}\) sufficiently small, the same-sea scalar condition
\[
   \mathbb E_{\nu_{m,g}} M_x(U,B;m)=0
 \tag{3}
\]
has a real solution with \(|m|\le C'\epsilon_{g,N}\). At every fixed sea mass in that interval the valence condition has a unique simple root there, with derivative \(1+O(\epsilon_{g,N})\) at the root. The same-sea root is unique and simple whenever \(\epsilon_{g,N}+V\epsilon_{g,N}^2\) is below a fixed positive constant. This is a nonperturbative statement at one block for the full compact gauge law. Along \(g^2=K/\log N\) with \(K>0\) fixed the mass bracket is \(O(g^2)\).

## The exact projected retained quadratic

Let \(R_\mu(B)=\int P_\mu(U)e^{-\beta S_W(U)}K_g(B\mid U)\,dU\). It is the positive zero-fermion body of the first-step output up to a constant independent of \(B\). The coefficient of retained degree two in the logarithm of that output at zero sources is the Gaussian quadratic with matrix
\[
  3\mathscr S_\mu(B)=
  3R_\mu(B)^{-1}\int S_\mu(U)P_\mu(U)e^{-\beta S_W(U)}
                                K_g(B\mid U)\,dU .
\]
This follows by taking the constant term and degree two of the exact Pfaffian-times-exponential formula. The normalized degree two coefficient of an even exterior density equals the degree two coefficient of its logarithm. Degrees four and higher of the full output need no approximation for this identity. Because \(\mathcal T_B\) depends only on retained links, projection in (1) commutes with this conditional integration. Therefore (3) is exactly the gauge-invariant projection of \(\mathscr S_m(B)\) averaged over the induced retained body law.

## Localization and quadratic dependence on link angles

Root the fine path frame at the fine representative of \(x\). For each fine vertex take a coordinate-ordered path from \(x\) using an interval of \(N\) consecutive integer representatives whose lower endpoint is a multiple of three and lies within three of \(-N/2\). On coarse roots these are shortest representatives, including at the even tie. These paths form a spanning tree and are the gauge transformations used at the corresponding coarse endpoints as well. Spin seam signs can be moved to an edge plane at distance at least \(N/2-4\) from \(x\), aligned between time cells, by conjugation with site signs. The fine and coarse spin frames shift together. Every gauge transform used here is unitary and leaves (1) and each fundamental plaquette trace invariant.

In this frame write \(U_e=e^{X_e}, B_E=e^{Y_E}\) with principal fundamental Lie algebra logarithms and set \(\alpha_e=\|X_e\|\), \(\alpha_E=\|Y_E\|\). Choices at \(-I\) are immaterial. The elementary inequality \(\|\log V\|\le (\pi/2)\|I-V\|\) uses \(\theta\le(\pi/2)2\sin(\theta/2)\) for \(0\le\theta\le\pi\). All link-angle norms are at most \(\pi\).

There exist \(c_1,C_1>0\) such that, for \(j=0,1\),
\[
 \left|\partial_m^j\left[M_x(U,B;m)-M_x(I,I;m)\right]\right|
 \le C_1 \sum_{e,E} e^{-c_1 d(x,e\text{ or }E)}\alpha_{e\text{ or }E}^{\,2}.
 \tag{4}
\]
Every coarse edge is measured in fine lattice units. Here both sides use the same spin seam. To prove (4), interpolate all fine and coarse links by the above logarithms times a real factor \(t\in[0,1]\). On a fixed open complex mass neighborhood of \([-d/2,d/2]\), the compact accretivity and bounds for \(L\) imply that for some fixed \(\Lambda,q\) one has
\[
 L^{-1}=\Lambda^{-1}\sum_{n\ge0}(I-L/\Lambda)^n,\qquad
 \|I-L/\Lambda\|\le q<1 .
\]
For example, if \(\operatorname{Re}L\ge\delta I\) and \(\|L\|\le H\), take \(\Lambda=2H^2/\delta\). The same power estimate with a common \(q<1\) holds in sufficiently small simultaneous complex link neighborhoods about the compact orbit, as proved in the cited compact inverse result. These link neighborhoods are fixed independently of volume and \(t\). One can alternatively obtain them directly by bounding the norm of the finite products in the hopping and the cell forest. In complex coordinates inverse transports are continued as group inverses.

The \(n\)-th atom from \(Q(I-L/\Lambda)^n Q^\dagger\), with fixed left endpoint \(x\), has support inside a fine-coordinate ball of radius \(C_2(n+1)\). Every right endpoint \(y\) lies in that ball. Its attached coordinate path uses at most \(C_3(n+1)\) coarse edges, all within that ball after increasing \(C_2\). At a complex increment \(z\) of \(t\) with \(|z|\le r/\max_{\rm support}\alpha\), vary only the links of this atom's support, so the other links stay at their compact values. Each active link has complex displacement at most \(r\). Each transport in \(\mathcal T_B\) has norm at most \(e^{2r}\) on the spin-color space. Choose \(r>0\) so small that \(q e^{2r C_3}<1\). The Cauchy bound for two \(t\) derivatives of this traced atom is then \(C_4 q_1^n\max_{\rm support}\alpha^2\) for some \(q_1<1\). It also bounds one additional mass derivative by applying Cauchy's formula in the fixed mass neighborhood. The real part can be taken after these analytic estimates. The derivative is zero when every active angle is zero.

For each atom separately, the first \(t\) derivative at \(t=0\) vanishes. Invariance under simultaneous color conjugation gives an invariant linear functional of the Lie algebra variables at identity. Averaging a single such variable over conjugation gives zero in \(\mathfrak{su}(2)\), and linearity applies this observation one edge at a time. The spin seam is central for color and does not change this invariance. Taylor's formula with remainder now bounds the difference by the two-derivative estimate. There are at most \(C_5(1+n)^4\) possible right endpoints. Bounding the maximum square by the sum of squares and summing over \(n\) proves (4), since a term containing an edge of distance \(r'\) requires \(n+1\ge r'/C_2\).

Replacing the distant spin seam in \(M_x(I,I;m)\) by periodic time changes (1) and its first mass derivative by \(O(e^{-cN})\). Indeed, choose the seam at the boundary of the centered coordinate representatives for coarse paths. Then no coordinate-ordered path crosses it. The atom expansion just obtained is unchanged in every ball not meeting this seam, and its tail is exponentially small. In the periodic identity field, \(D_W(I,m)\) acts by \(m\) and \(Q^\dagger Q\) acts by one on fine constants. Also \(Q\) sends a fine constant to nine times the same coarse constant. Therefore \(\sum_y S_m(I)_{xy}=\frac m{1+m}I_{12}\) exactly there.

## Plaquette control in the rooted frame

For a fine edge \(e\) not within the distant coordinate seam region, the framed link is the transport around the loop formed by the two ordered paths to its endpoints and the edge. Their coordinates differ by one step. Commute that step past the later coordinate segments using elementary squares until it cancels, leaving the endpoint path. This gives a product of conjugated elementary plaquette factors and inverses, using at most \(C(1+d(x,e))^2\) squares in a ball of radius \(C(1+d(x,e))\) about \(x\), counted with multiplicity. The elementary transport telescope and Cauchy–Schwarz bound \(\alpha_e^2\) by \(C(1+d(x,e))^2\) times the sum of \(s_p=1-\operatorname{tr}_{\bf2}U_p/2\) over these squares, because \(\|I-U_p\|^2=2s_p\). Our use of this bound for \(d(x,e)\le N/4\) excludes every coordinate seam. The other fine edges have bounded angles and contribute \(O(e^{-cN})\) in (4). Summing all weighted squares and using the polynomial growth of four-dimensional balls yields
\[
 \sum_e e^{-c_1 d(x,e)}\alpha_e^2
    \le C\sum_p e^{-c_2 d(x,p)}s_p+Ce^{-c_2N}.
 \tag{5}
\]

For the coarse edge \(E\), let \(A_E\) be the arithmetic mean of the 81 full fundamental paths in its exact conditional kernel, written in the same frame. It is a real quaternion, \(s_E=\|A_E\|\le1\). If \(s_E\ge1/2\), the conditional distribution of \(B_E\) is the Haar tilt with center \(A_E/s_E\) and concentration parameter \(t=\kappa\beta s_E\), where \(\kappa>0\) is the fixed coarse kernel constant. Its radial scalar coordinate \(u\) has density proportional to \(e^{tu}\sqrt{1-u^2}\). The ratio of the first and zeroth moments of \(1-u\) is bounded by \(C/(1+t)\). For \(t\ge1\) this follows by integrating \(0\le1-u\le1/t\) for the denominator and bounding the numerator on the full interval by the Gamma integral of \((1-u)^{3/2}\). The compact interval \(0\le t\le1\) costs a fixed constant. Thus the conditional mean squared distance to the tilt center is \(O(g^2)\). Its squared distance to identity is at most \(4\|I-A_E\|^2\). If \(s_E<1/2\), \(\|I-A_E\|\ge1/2\) makes the unconditional compact bound for the distance sufficient. In either case
\[
 \mathbb E[\alpha_E^2\mid U]\le C\left[g^2+\|I-A_E\|^2\right]
 \le C'\left[g^2+\sum_{e\in J_E}\alpha_e^2\right],
 \tag{6}
\]
where \(J_E\) contains the fine edges on the 81 paths. The last inequality uses the transport telescope and the bound of nineteen edges per path. Each \(J_E\) has uniformly bounded incidence and diameter. Inserting (6) into the coarse part of (4) reduces its expectation to the fine weighted sum (5) and \(O(g^2)\).

## Uniform mean plaquette bound in the positive body law

Let \(Z_\mu(\beta)=\int P_\mu e^{-\beta S_W}\,dU\). Integrating \(K_g\) leaves this same marginal. There are \(3V+1\) non-tree fine links. In rooted tree coordinates the normalized product Haar law remains product Haar on these links. Use the tree consisting of directions \(j=1,\dots,4\) at \(x_1=\cdots=x_{j-1}=0,\ x_j<N-1\). For each direction-\(\mu\) edge with at least one nonzero preceding coordinate, take the preceding axis \(j<\mu\) with smallest nonzero coordinate and use the plaquette \((j,\mu)\) based at \(x-\hat j\). Both \(j\) links are tree links. The face weight is the one-link factor \(e^{-\beta s(U_\mu(x)U_\mu(x-\hat j)^{-1})}\). These faces are distinct. Their dependency graph is triangular since each parent lowers the sum of all preceding coordinates. The change from these links to their face holonomies preserves product Haar by triangular successive substitutions, keeping all wrap-root links as free variables. There are \(3V-N^3-N^2-N\) faces in this first set. Once their values are fixed, every nonwrapping link is fixed, since its parent steps preserve its own coordinate and end at a fixed tree link.

A remaining wrap-root link of direction \(\mu\) has all preceding coordinates zero and its own coordinate \(N-1\). For every such link with a nonzero later coordinate take the smallest such axis \(j>\mu\) and use the \((\mu,j)\) wrap plaquette based one step back along \(j\). Its two \(\mu\) links are the chosen wrap-root link and a parent wrap-root link at smaller sum of later coordinates. Both \(j\) links are nonwrapping since their \(j\) coordinate is one less than the chosen positive coordinate. Their values are determined by the first set. Changing each wrap-root variable to this face holonomy is consequently another Haar-preserving triangular change by left and right multiplication and, if needed, inversion. All these faces are new since their first direction crosses a seam, which never happens for the first direction in the earlier set. Only the four wrap-root links with all later coordinates zero remain free. Thus the exact selected set has \(3V-3\) distinct faces, with independent Haar coordinates. Discarding the other nonnegative action terms and integrating these faces gives one radial integral per selected face. For \(\beta\ge1\) each is bounded above by \(C\beta^{-3/2}\).

For a lower bound restrict all \(3V+1\) non-tree links to the fundamental ball of radius \(c/\sqrt\beta\) about identity. Its Haar volume is at least \(c'\beta^{-3/2}\). The four-link telescope makes \(S_W=O(V/\beta)\) on this entire cube. Uniform pinned singular-value bounds give \(e^{-CV}\le P_\mu(U)\le e^{CV}\) at all real compact configurations, with constants independent of \(\beta\) and \(N\). Including them in both estimates gives
\[
 \log\frac{Z_\mu(\beta/2)}{Z_\mu(\beta)}
   \le CV+6\log\beta,\qquad \beta\ge4.
\]
Jensen applied to \(\exp(\beta S_W/2)\) proves
\[
 \frac1V\mathbb E_{\nu_{\mu,g}} S_W
   \le C g^2\left(1+\frac{|\log g|}{V}\right).
 \tag{7}
\]
Translations by three lattice spacings preserve the pinned fermion weight. A translation moving the thermal seam is accompanied by the site spin signs that restore it. The signs act on twelve variables per site and preserve the oriented Berezin measure. Hence each plaquette has \(V/81\) translates of the same mean. As \(s_p\ge0\), each single mean is at most \(81\mathbb E S_W/V\). Equations (4)–(7) now bound both the valence scalar and its first mass derivative by (2).

## Existence and scope of the root

For every sea mass \(\mu\) in the stated fixed compact interval, (2) bounds \(|\mathbb E M_x-m/(1+m)|\) by \(C\epsilon_{g,N}\). On a symmetric interval \([-4C\epsilon_{g,N},4C\epsilon_{g,N}]\) inside \([-d/2,d/2]\) the endpoint signs are strict and opposite. The same signs hold with \(\mu=m\) at those endpoints. Continuity of compact normalized expectation gives the same-sea solution. For frozen sea mass the derivative bound in (2) gives strict monotonicity throughout the fixed valence interval and a unique root. Neither argument requires a change to the coarse gauge kernel, a curvature cutoff, or a choice of one flux sector.

For the same-sea derivative, the exact covariance term and a restricted quantitative bound are available. Put
\[
 H_m(U)=\partial_m\log P_m(U)=\tfrac12\operatorname{Re}\operatorname{Tr}L(U,m)^{-1}.
\]
Differentiating the compact quotient at real mass gives
\[
 \frac{d}{dm}\mathbb E_{\nu_{m,g}} M_x
 =\mathbb E_{\nu_{m,g}}\partial_m M_x
     +\operatorname{Cov}_{\nu_{m,g}}(M_x,H_m).
 \tag{8}
\]
The compact locality argument for (4) can be used on each fine-site spin-color trace of the lifted inverse. For this use the same \(n\)-th atom without the outer \(Q\)'s or the coarse transport, and root the fine frame at that fine site. Each first color derivative at the identity is again zero. Summing the resulting analogue of (5) over all fine sites gives \(|H_m(U)-H_m(I)|\le C(S_W+V e^{-cN})\). In the covariance in (8), \(H_m\) is invariant under coarse translations. Thus \(M_x\) can be replaced by the spacetime-averaged coarse-anchor observable, and then by its conditional average in \(B\) at fixed \(U\). Call the result \(\overline M(U;m)\). Equations (4)–(6) and summation over anchors give the pointwise bound
\[
 \left|\overline M(U;m)-\frac m{1+m}\right|
 \le C\left(g^2+\frac{S_W}{V}+e^{-cN}\right).
\]

The same tilted partition ratio used in (7) gives the tail
\[
 \nu_{m,g}(S_W>s)\le \min\{1,\exp(CV+6\log\beta-\beta s/2)\}.
\]
Integrate its first and second moments, splitting at \(2(CV+6\log\beta)/\beta\). In particular \(\mathbb E(S_W/V)^2\le C[g^2(1+|\log g|/V)]^2\). Multiplying the two pointwise bounds in the covariance, and applying this second-moment estimate to each term, now yields
\[
 |\operatorname{Cov}_{\nu_{m,g}}(M_x,H_m)|\le CV\epsilon_{g,N}^2,\qquad
 \left|\frac{d}{dm}\mathbb E_{\nu_{m,g}}M_x-\frac1{(1+m)^2}\right|
 \le C(\epsilon_{g,N}+V\epsilon_{g,N}^2).
 \tag{9}
\]
This proves the claimed same-sea simplicity and uniqueness on the stated stricter domain, which includes large-volume sequences \(g^2=o(N^{-2})\). A bound replacing the volume in (9) by a summable connected susceptibility would address transversality on the logarithmic coupling scale. The \(O(g^2)\) bracket (3) still applies there. No estimate here identifies this scalar root with the original thermal Ward root or proves the actual interacting continuation on a common physical renormalization trajectory. Later joint blocking and signed physical-source matching remain open.

## Finite replay

Run the following with Python, NumPy and SciPy.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_compact_root.py
~~~

The replay reconstructs the complete selected plaquette and holonomy coordinates on 32 exact noncommuting signed-quaternion fixtures on tori of sides two through five. It also checks the periodic identity mass value and derivative for the actual Wilson matrix and 81-site path average on a \(3\times3\times3\times6\) fine lattice. In the thermal version, two fine-and-coarse angle halvings divided both the mass correction and its first-derivative correction by approximately four. A separate sitewise adjoint transformation of all fine and retained coarse links preserves both values to the numerical test tolerance. The estimates at arbitrary volume and coupling follow from the analytic proof above.

[earlier]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4cb1f45343b6a95ae3d01983605a93c6eb9eaae/n1/research/october_ym_majorana_20261124/wilson/mass_root/one_step_mass.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md
[output]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/compact/global_compact_sources_and_surgery.md
[gauge-kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md
