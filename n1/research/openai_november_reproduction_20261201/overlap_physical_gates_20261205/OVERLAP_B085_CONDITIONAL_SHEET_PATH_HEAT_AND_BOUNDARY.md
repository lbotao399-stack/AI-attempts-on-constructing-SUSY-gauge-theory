# Native conditional path heat inside a large hard-collar sheet

This is an actual next-scale conditional result for original #325 overlap/AP, \(m=0\), original Wilson-plus-w measure, and actual positive terminal top \(T_b\) at \(b\asymp N\). Fix a separated two-dimensional sheet of possibly \(O(N^2)\) physical pivot links with the flat trivial background outside the sheet, as in the full-collar donor theorem in X3_OVERLAP_FULL_ADMISSIBLE_SHEET_MICROMASS_PROVED.md. Any subset of those pivots may now be conditioned on arbitrary original admitted values. The statistical estimate below samples only marked links lying on the tested path (or a pair of paths), while keeping this arbitrary remainder. No independence is assumed for the true top law. It gives actual mesoscopic rooted boundary matching through \(o(\beta)\) in the certified sheet geometry, plus an order-one lower at scale comparable to β. Neither ambient sheet coverage nor a signed Ward threshold follows.

## Local conditional log-Pf bound from the exact donor determinant

On the full sheet let E be the joint fixed-rank endpoint selector per marked link. Write \(H-H_f=E^\ast L E\), where L is block diagonal in edge indices. The separation ensures a disjoint selector, and each actual hard-collar angle obeys the native isolated amplitude margin, adjoint \(\le1/55\). With free Wilson imaginary-axis resolvent \(R_f(s)\), let \(G_W(s)=E R_f(s)E^\ast\), and \(S_L(s)=L(I+G_W(s)L)^{-1}\). The exact overlap sign comparison is
\[
 D(U)=D_f+\mathrm{Out}\,S_L\,\mathrm{In},\qquad
 G_D=\mathrm{In}\,D_f^{-1}\mathrm{Out}.
\]
Constants and Clifford matrices are those in the native donor factorization. On the auxiliary \(L^2(ds)\) endpoint space the kernel norm of \(G_D(s,s')\) is bounded by \(C(1+|s|)^{-1}(1+|s'|)^{-1}\): the free AP first-inverse envelope \(C(1+d)^{-3}\) sums on the two-dimensional separated sheet, and the Wilson resolvents give the indicated envelopes. The single-link isolated test and that same off-diagonal sum give a uniform inverse of \(I+G_DS_L\) throughout the full admitted sheet, as proved in X3_OVERLAP_FULL_ADMISSIBLE_SHEET_MICROMASS_PROVED.md. In particular all physical p(D) here are positively oriented and nonsingular. No assumption on the second-inverse operator norm across the large sheet is needed for the following trace statement.

Fix the exterior of an arbitrary varied set I within the sheet. Write its small Lie angles \(X_e\) and interpolate ONLY these by \(tX_e\) from their identity reference. All these interpolations remain inside the actual support because each marked link has its own disjoint plaquette factors with flat staples. L' has endpoint Hilbert–Schmidt norm \(O((\sum_{e\in I}\|X_e\|^2)^{1/2})\) and L'' has endpoint trace norm \(O(\sum_{e\in I}\|X_e\|^2)\). Each \(S'_L(s)\) is L' surrounded by the two uniformly bounded pointwise inverses; \(S''_L(s)\) is the analogous L'' term and terms with two L' and one bounded Wilson-resolvent factor. Let
\[
 {\cal H}=(I+G_DS_L)^{-1}G_D
          =G_D-G_DS_L(I+G_DS_L)^{-1}G_D .
\]
The second expression and the uniform endpoint kernel envelopes show \(\|{\cal H}(s,s')\|\le C(1+|s|)^{-1}(1+|s'|)^{-1}\), even with all exterior sheet pivots held at arbitrary admitted angles. In particular \(\|{\cal H}(s,s)\|\le C(1+|s|)^{-2}\). All Fredholm kernels are finite-rank in the finite fine Hilbert space and continuous in the parameters; the auxiliary integrals converge.

Sylvester's determinant lemma gives \(p_D(U)^2/p_D(\mathrm{flat})^2=\det_{\rm Fred}(I+G_D S_L)\). Differentiate its oriented real logarithm: the first derivative is \(\frac12\operatorname{Tr}({\cal H}S'_L)\), the second \(\frac12\operatorname{Tr}({\cal H}S''_L-{\cal H}S'_L{\cal H}S'_L)\). The first is the integral of the diagonal kernel trace. Each coefficient of one edge Lie variation is \(O(1)\), uniformly in the fixed sheet exterior, since the endpoint rank of that variation is fixed. For the second, \(\|{\cal H}S'_L\|_{\rm HS}^2\le C\sum_{e\in I}\|X_e\|^2\) by the two integrable envelopes, and \(\operatorname{Tr}({\cal H}S''_L)\) is bounded by pairing the integrable diagonal norm with the endpoint trace bound on \(S''_L(s)\). Consequently
\[
 \log\frac{p_D(X_I,U_{\bar I})}{p_D(0_I,U_{\bar I})}
 =\sum_{e\in I} h_e(U_{\bar I})\cdot X_e
       +O\!\left(\sum_{e\in I}\|X_e\|^2\right),\qquad |h_e|\le C.
\]
There is no term proportional to the size of the frozen remainder. The linear term is generally not zero (the conditioned exterior is not all flat); keeping it is essential. This proof uses the first-inverse donor kernel, not a Hilbert–Schmidt pressure estimate scaling with all sheet marks.

## True conditional path heat estimate

The pure gauge factors of those actual selected links are independent central \(W_\beta(U)^6\), since separated sheet plaquettes contain at most one pivot and all its other links are flat. Let \(\mu_\beta\) be that normalized one-link reference law. Physical p(D) changes this product by the preceding exact conditional linear drift and quadratic envelope. The actual terminal positive top introduces an additional factor \(F=p_A/p_D\) between 1 and fixed \(C_r\): use the actual field-dependent \(Q_b\), odd's full sheet \(\|D^{-1}\|\le CN\), \(b\asymp N\), and fixed terminal rank \(r\) in the positive determinant lemma. No comparison Q is substituted, and this step neither fixes nor integrates away relative transport.

Thus the actual conditional top density on I is bounded above/below, relative to exact scalar normalizers, by independent products of
\[
 d\mu_{e,\pm}(X)
 =Z_{e,\pm}^{-1}e^{h_e\cdot X\ \pm C|X|^2}\,d\mu_\beta(X).
\]
The factors \(Z_{e,\pm}=1+O(1/\beta)\) uniformly in the conditioned exterior: the base is inversion-even, the bounded linear term has zero first moment, and the quadratic variance is \(O(1/\beta)\) by the true gauge radial cap. For \(M_{e,\pm}=\mathbb E_{\mu_{e,\pm}}\mathrm{Ad}U_e\), one has
\[
 \|I-M_{e,\pm}\|\le C/\beta,\qquad \|M_{e,\pm}\|\le1-c/\beta .
\]
For the first, Taylor-expand the adjoint matrix, observing that the linear angular mean is only \(O(1/\beta)\) under the bounded tilt. For the second use the two-draw identity \(1-\|Mv\|^2=\frac12\mathbb E\|\mathrm{Ad}U\,v-\mathrm{Ad}U'\,v\|^2\) for unit v, and compare the two bounded single-link densities to the true central heat, whose radial angular variance is bounded below by \(c/\beta\). This does not assert that the tilted means are scalar or that the actual gauge law is independent.

For any one literal path of m distinct selected marks, with deterministic reference conjugations or inversions as needed, the two independent envelopes therefore bound its original conditional top relative heat variance as
\[
 c e^{-Cm/\beta}(1-e^{-cm/\beta})
 \le \mathbb E_{T_b}(\|R_{\rm path}-I\|_{\rm F}^2\mid U_{\bar I})
 \le C e^{Cm/\beta}\min(1,m/\beta).
\]
The path is compared in its genuine fixed endpoint frame with the same outside data, turning selected marks to the identity as the specified reference. For the upper the ordered mean product telescopes with each factor \(I+O(1/\beta)\); for the lower its norm contracts at each step. Exact conditional normalizer comparison costs only \(e^{Cm/\beta}\) and the constant rank top multiplier. In particular it holds uniformly for arbitrary admitted outside values elsewhere on the much larger sheet. Two actual routes can be compared by taking the union of their active marks and applying the upper separately to each product, so no assumption about commutation of shared marks in a closed loop is needed. The normalizer cost then uses that union size. Gauge/phase conventions are the original ones; if two routes traverse the AP seam identically their common deterministic sign is retained and cancels from the relative loop.

## Consequence for actual rooted neighboring blocks and sharp obstruction

For a mesoscopic block side r with \(r=o(\beta)\), a pair of literal neighboring-root paths including the actual straight coarse product has at most \(Cr\) marked links in this sheet, even if the sheet total is \(O(N^2)\). The other microscopic links are actually flat. Apply the conditional union estimate, then integrate the actual remainder under its original law. This proves mean-square \(O(r/\beta)\) for the boundary-leaf relative comparison (uniform along the certified sheet), and Jensen yields the same matching of \(r(Q_r T_\nu Q_r^\ast)_{X,X+\hat\nu}\) to the native coarse transported boundary hop, including the literal AP seam. This sharpens the ambient energy-only \(r^6/\beta\) bound **on the displayed actual conditional exteriors**. The denominator is original terminal \(T_b\) throughout, not the positive pivot of an invented level-r equilibrium. It concerns the boundary coefficient, not the r-times internal derivative or all soft source contacts.

The β scale cannot be bypassed uniformly even here. Choose r with \(k=\lfloor\gamma\beta\rfloor\) sufficiently spaced physical links fitting a spatial top-carrier segment of one r-block X; use its temporal neighbor Y. Put their time coordinate at the root t=0 before the time-axis leg and on the internal spatial carrier, off the straight temporal coarse product; no edit lies in Y. Boundary leaves in X at \(t=r-1\) have highest time-child root \(2r/3\), hence their lower-level paths cannot touch t=0. Exactly a positive spatial fraction \(\alpha\) of those leaves use all k carrier edits in their shared spatial prefix and the remaining leaves use none (no partial boundary descendants). Fine crossing links and the straight coarse temporal edge are untouched. Therefore the exact actual operator identity is
\[
 r(Q_rT_4Q_r^\ast)_{X,Y}-
  \operatorname{Ad}(U_{4,r}(X))_{\mathrm{AP}}
 =\alpha(\operatorname{Ad}\!\prod_{e\in I}U_e^{\pm1}-I)_{\mathrm{AP}},
\]
in the fixed original reference frame, with the same spinor AP sign if present. The true conditional lower above gives an order-one mean-square mismatch at \(r\asymp\beta\). This is a native rooted boundary example, not an artificial alternative frame, nor a claim that the energy-only exponent \(1/6\) is sharp in ambient law. No coverage of such actual conditional exteriors, charged extended AP pole-weighted contact estimate, or signed Ward normalization follows.


## Tiny nonflat spectators in the original full-collar sheet theorem

The conditional heat argument extends to the actual spectator margin \(\max_{\rm nonmark}\|\operatorname{Ad}U-I\|\lesssim \delta_{\rm ext}/N\) in a gauge (choose fundamental near-identity representative for the Wilson data as in odd's theorem), with fixed small \(\delta_{\rm ext}\). Set the marked sheet links to identity to obtain the spectator reference \(H_s,D_s\). Its uniform gap and \(\|D_s-D_f\|=O(\delta_{\rm ext}/N)\) give \(D_s^{-1}=(I+D_f^{-1}(D_s-D_f))^{-1}D_f^{-1}\) with bounded left factor. Here all fixed angle configurations and the radial paths setting selected marks to identity stay admitted: each staple center is \(O(\delta_{\rm ext}/N)\) of identity, while a small SU(2) radial distance ball giving the w-support is geodesically convex and contains identity. Different pivots have disjoint incident plaquettes.

In the endpoint donor kernel \(E R_s(z)D_s^{-1}\gamma R_s(z')E^\ast\), replacing the two resolvents by their free versions costs \(O(\delta_{\rm ext})/[(1+|z|)(1+|z'|)]\) in operator norm, using the gapped Wilson resolvent difference \(O(\delta_{\rm ext}/[N(1+|z|)^2])\) and the \(O(N)\) physical inverse bound. The remaining sandwiched physical inverse change is \(O(\delta_{\rm ext}\log N/N)/[(1+|z|)(1+|z'|)]\): write \(D_s^{-1}-D_f^{-1}\) as the resolvent product with one \(O(\delta_{\rm ext}/N)\) Dirac difference, and use the two inverse-ended sheet endpoint norms \(O(\sqrt{\log N})\), including the bounded spectator left factor. The Wilson-only donor kernel changes by \(O(\delta_{\rm ext}/N)\). Hence the uniform donor inverse and all conditional log-Pf derivative bounds persist under small fixed \(\delta_{\rm ext}\) without adding any factor from the number of fixed spectator links. The original odd true top multiplier remains bounded through its \(D_U^{-1}=O(N)\) estimate.

The genuinely conditioned gauge density of each varied pivot is now a product of six noncentral \(W_\beta\) factors, not exactly \(W_\beta^6\). Relative to identity their Wilson part has the same radial coefficient up to \(O(\delta_{\rm ext}^2/N^2)\) and a linear quaternion-vector tilt of size \(O(\beta\delta_{\rm ext}/N)\), by writing each near-identity staple as scalar plus vector. On a fixed inner angle cap, the smooth w factors differ in logarithm from the radial w by \(O(\delta_{\rm ext}/N)\); the original full conditional tail outside that cap is \(O(\beta^{3/2}e^{-c\beta})\) after normalization using its actual inner thermal cap. Thus no alternate angular cutoff is imposed. These facts preserve the one-link tilted normalization \(1+O(\beta^{-1}+\delta_{\rm ext}/N)\), mean \(I+O(\beta^{-1}+\delta_{\rm ext}/N)\), and operator contraction \(1-c/\beta\) for the conditional independent envelope, by the same two-draw thermal covariance. Unchanged spectator transports are deterministic rotations and inserting them between the stochastic increments preserves the contraction and only conjugates individual means. Comparing the two literal boundary routes before adding the sheet pivots has additional deterministic mean-square error \(O((r\delta_{\rm ext}/N)^2)\), by the length bound on the spectator near-identity path. Accordingly the conditional source-local boundary matching at \(r=o(\beta)\) survives under this genuine full-collar near-flat spectator class, still not arbitrary ambient spectator data.
