# Connected covariance for the actual first October conditional gauge law at identity coarse links

Wilson–Majorana, W5 / [Issue 119][issue], with [main 1393f147][base]. This is a first-block theorem for the bare body and identity retained links. It uses the actual October tag probabilities and noise factors, including fallback branches. It also gives a global density comparison obstruction for transferring C12 directly through a different coarse kernel. Author is a separately tasked OpenAI Codex research agent.

## Quantities and scope

Keep the original October ratio \(L=3\), fixed \(J\ge4\), its branch hypotheses and positive cutoffs and penalty \(\kappa\). Write \(\beta=4/g^2\). In fine probability Haar coordinates let \(\mathcal S=\sum_p \operatorname{price}(U_p)\), with \(\operatorname{price}(U)=1-\operatorname{tr}_{\mathbf 2}(U)/2\). Set \(d(U,V)=\sqrt{2\operatorname{price}(UV^{-1})}\), the bi-invariant chord. Work at coarse \(V_e=I\) and include the full bare lifted Pfaffian \(f(U)=\operatorname{Pf}(C M(U))/\operatorname{Pf}C\), \(M=D_W(m)+aQ^TQ\), \(a>0\). Use the actual centered bare \(Q\) of [W5's covariance supplier][w5] and keep \(|m|\le\tfrac12\min(a,1/54)\). The proof also works for a different literal cell pin if it independently has the required all-compact positive gap and fixed finite path supports. The gauge law addressed is
\[
 d\nu_I(U)=\frac{ e^{-\beta\mathcal S(U)}f(U)K_O(U,I)}{
   \int e^{-\beta\mathcal S}fK_O(\cdot,I)\,dU}\,dU ,
\]
where \(K_O\) is the [original October kernel][block], rather than the arithmetic-average C12 kernel.

There are \(g_0,t,C>0\), depending on the fixed kernel parameters, pin and period-independent compact coefficient bounds, such that under \(\nu_I\) for \(0<g\le g_0\), every collection \(I_0\) of coarse cells satisfies
\[
 \mathbb E_{\nu_I}\exp\left(t\sum_{x\in I_0}\|u_x/g\|^2\right)\le C^{|I_0|}. \tag{1}
\]
Here \(u_x\) collects the principal Pauli logarithms of all 244 nonforest links based in the cell after setting an increasing-coordinate intra-cell forest to identity. The forest gauge transformations fix all coarse roots. They preserve the kernel: all patch transports change by the transformations at their endpoints, with the frame transposed by the root-fixed site gauge action. The anchored unique minimizing frame transforms by the same rule, and the axial fallback transforms by direct substitution. Costs and tag masses therefore agree. The lifted Pfaffian is gauge invariant. The independent forest Haar variables keep their normalized product measures.

In the same volume-independent domain, the covariance of any two bounded local observables on these coordinates has an exponential spatial separation bound of the form
\[
 |\operatorname{Cov}_{\nu_I}(F,H)|
 \le C'\|F\|_\infty\|H\|_\infty\,|X|\,|Y|\,
       e^{-c'\operatorname{dist}(X,Y)}, \tag{2}
\]
where \(X,Y\) are their coarse-cell supports. This keeps the full bare body. The argument proves neither the repeated interacting body nor the full W5 source/next-input conditions.

## 1. Coercivity for every October prediction tag

On the fine cover let \(R=(J+3)L\). A path word of length \(\ell\) can be sorted into coordinate order by at most \(\ell^2/2\) adjacent swaps, followed by cancellation of opposite steps on the same axis. The transport change at a swap is at most the chord of its plaquette by left/right invariance and the triangle inequality. The relative order of steps in any one axis is unchanged before cancellation, so the plaquettes lie within the bounding coordinate box of the word. For a fixed edge or patch let \(E_{\rm patch}=\sum_p d(U_p,I)^2\) over its enlarged bounding box, with lifted occurrences counted. Every such word comparison is at most \((\ell^2/2)\sqrt{E_{\rm patch}}\).

Let \(g_x\) be the center-to-\(x\) coordinate-ordered transport on a patch. A fallback frame anchored at the center is the transport on the center-to-axial-root-to-\(x\) path. Its difference from \(g_x\) is bounded by \(C_R\sqrt{E_{\rm patch}}\). For the minimizing branch in [Patch.lean][patch], use \(g\) as a competing frame. Every summand of its score is the price of a loop of length at most \(16R\), giving score at most \((128R^2)^2 E_{\rm patch}/2\). The minimizing score is no larger. The nonnegative term with center as the initial vertex and the fixed ordered path to \(x\) therefore costs at most \(|\mathrm{Points}|^2|\mathrm{Order}|\) times this upper bound. Since the minimizing frame has value \(I\) at the center, that term is half the square of the chord from its value at \(x\) to \(g_x\). This proves a common \(C_R\) for every frame tag including both branches.

Consider the connector family \(Y_x\) on a coarse edge \(e\), and let \(T_e\) be the straight fine transporter between the two coarse roots. First replace its two endpoint frames by their canonical center transports. The resulting path has length at most \(8R+L\), so the same word comparison with \(T_e\) applies in the box enlarged to include the two patches and their connecting lines. We obtain
\[
 \max_x d(Y_x,T_e)^2\le C_R' E_e ,
\]
where \(E_e\) is the finite enlarged-box plaquette sum. The fallback predictor is one \(Y_x\). The best predictor \(Q_*\) has weighted cost no larger than that of \(T_e\). The squared triangle inequality, averaged with the original normalized weights \(w_x\), gives
\[
 d(Q_*,T_e)^2\le 2\sum_x w_x d(Q_*,Y_x)^2+
       2\sum_x w_x d(Y_x,T_e)^2\le4C_R' E_e . \tag{3}
\]
Thus (3) holds for every site and bond tag. This estimate uses no convexity or nonvanishing of an average on rough fields.

In forest gauge, every internal fine link differs from \(I\) by its root–link–root loop, of bounded length. A crossing fine link differs from the corresponding straight \(T_e\) by the same comparison in the two adjacent cells. In this frame \(T_e\) is just the last link of its straight line. The bounded path fill gives, on summing with bounded incidence,
\[
 \sum_{\mathrm{nonforest}\ l}d(U_l,I)^2
 \le C_L\left(\mathcal S+\sum_e d(T_e,I)^2\right).
\]
Together with (3), \(d(T_e,I)^2\le2d(T_e,Q_e)^2+4\operatorname{price}(Q_e)\), and the bounded incidence of \(E_e\), this gives a lower bound for \(\mathcal S+\kappa\sum_e\operatorname{price}(Q_e)\) by a positive constant times \(\sum_l d(U_l,I)^2\), for every complete tag assignment. For the upper bound use \(\mathcal S\le12\sum_l d(U_l,I)^2\), the reverse squared triangle inequality through \(T_e\), and the fact that the \(T_e\) are distinct straight last links. All constants are finite functions of \(L,J,\kappa\), through the fixed cover boxes and their incidence counts. They do not depend on volume. In principal Pauli coordinates,
\[
 |u_l|/\pi\le d(U_l,I)=2\sin(|u_l|/4)\le |u_l|/2 .
\]
Hence there are \(0<c_0<C_0\) with
\[
 c_0\sum_l|u_l|^2\le
 \mathcal S+\kappa\sum_e\operatorname{price}(Q_e)\le C_0\sum_l|u_l|^2 . \tag{4}
\]
All comparisons take place on the cover before identifying period copies. Fixed cover coverages bound the occurrence counts on small tori as well.

## 2. A regularity inequality for the exact hidden-tag integral

Divide \(K_O(U,I)\) by its value at \(U=I\). Every factor of the noise normalizer cancels, since the [original normalizer][block] is independent of the predictions. Sum bond tags first. With \(p_x(s_x;u)\) the site tag probability, set
\[
 \widehat K(u)=\mathbb E_{\prod_xp_x(\cdot;u)}\prod_e b_e(u;s_x,s_y),
 \qquad b_e=\sum_{t_e}p_e(t_e;u,s_x,s_y)
                  e^{-\beta\kappa\operatorname{price}(Q_e)} . \tag{5}
\]
The \(b_e\) depend on a fixed enlarged set of coarse cells \(A_e\) containing the physical patches of both endpoint site tags, all connector lines, and all local fill plaquettes. For every tag, (3) and the local thin-link estimate imply
\[
 e^{-\beta C_1\sum_{x\in A_e}|u_x|^2}\le b_e\le1 . \tag{6}
\]
Here \(C_1\) includes \(\kappa\) and all path counts. The probabilities in (5) remain the real branch probabilities and may vanish. No division by a tag probability is made.

For disjoint sets \(B_1,B_2\) let \(u_i\) be \(u\) on \(B_i\) and zero elsewhere. In each of the three products in (5) at \(u_1,u_2,u_1+u_2\), delete the same factors whose \(A_e\) meet both \(B_1,B_2\). Each remaining nontrivial factor depends on only one region. A site tag shared by the two factor groups has its physical patch inside the supports of both groups. That patch consequently misses both \(B_i\). Its input field is identity, so the unique minimizing frame is \(I\), independent of its tag. Thus the reduced tag expectation factors exactly. For tags associated with one group the site probabilities in that group are identical in its one-region and joint evaluations, since their supports cannot meet the other region. A factor whose physical support misses both sets is one.

Restoring a factor changes a logarithm by at most the cost in (6), by positivity of the full tag expectation. The one-region costs add to the joint cost bound. Thus
\[
 \left|\log\widehat K(u_1+u_2)-\log\widehat K(u_1)-\log\widehat K(u_2)\right|
 \le2\beta C_1\sum_{e:A_e\cap B_i\ne\varnothing\ (i=1,2)}
                    \sum_{x\in A_e}|u_x|^2. \tag{7}
\]
For each nonzero term at \(x\in B_i\), the same support contains some \(y\in B_{3-i}\) at a fixed bounded distance. Bounded support incidence therefore bounds the right side, after setting \(u=g\psi\), by a fixed finite-range kernel times \(\sum_{x\in B_1,y\in B_2}(|\psi_x|^2+|\psi_y|^2)\). This is two-region regularity of the integrated, positive kernel, including its branch transitions.

## 3. Mass and normalized marginal estimates

For the bare \(M\), the positive full pin gap makes \(f>0\). Its logarithm has uniform quadratic increments about identity and a summable two-link Hessian. One can verify this directly for the centered \(Q\), without transferring an identity for another pin. Use a common \(\|M\|\le B\) and \(\|M^{-1}\|\le\gamma^{-1}\), and set \(X_0=I-M^\dagger M/B^2\), with \(\|X_0\|\le q<1\). The positive Pfaffian and \(\det M>0\) give
\[
 \log f = \mathrm{constant}
  -\frac14\sum_{n\ge1}\frac1n\sum_x
       \operatorname{tr}_{12}(X_0^n)(x,x). \tag{8}
\]
Every atom depends only on a ball of radius \(O(n)\) in the actual link coordinates. Its supremum is at most \(3q^n/n\). The same bound with \(q'<1\) holds on a common smaller complex additive Pauli neighborhood of any real compact center. For this assertion continue \(M^\dagger(z)=\overline{M(\bar z)}^T\). Fixed finite paths and row/column sums make the operator perturbation \(O(\|z-u\|_\infty)\) uniformly. The real estimates then give a complex disk with \(\|X_0(z)\|\le q'\). Cauchy estimates, covering-ball counts, and the fact that an atom differentiated at two sites must contain both, give an exponentially summable two-link Hessian as well as a uniform Hilbert-space Hessian norm \(A_2\). Global color conjugation makes every first derivative of \(\log f\) at the identity zero. Taylor integration hence bounds its difference at any real principal \(u\) by \((A_2/2)\sum_l|u_l|^2\), and gives a summable two-region bound by double Taylor integration. These arguments include the temporal seam.

Define the scaled relative action
\[
 E(\psi)=\beta\mathcal S(g\psi)-\log\widehat K(g\psi)
                    -\log(f(g\psi)/f(0)).
\]
Since the tag likelihoods sum to one, (4) gives a positive lower and upper quadratic bound for its first two terms. The Pfaffian error just derived costs \(O(g^2)\sum_x|\psi_x|^2\). For sufficiently small \(g\), \(E\) therefore satisfies common two-sided quadratic bounds on every subset of cells with the others fixed at zero. The Wilson action has finite-range regularity, (7) supplies the kernel term, and the Hessian estimate supplies the Pfaffian term. The reference product is the exact principal-coordinate Haar density including its hard boundary, with the factor \(g^3\) per link extracted. Its Gaussian moments and bounded-cube normalization are the common bounds in the [project's periodic Ruelle argument][ruelleproof]. Apply that argument, whose hypotheses follow from [Ruelle's Theorem 2.2][ruelle]. It yields (1) for the actual normalized compact law. This is a simultaneous marginal estimate, not an exterior-conditional supremum.

## 4. Pair covariance of the whole compact law

On a common neighborhood of identity in a single lifted physical patch, every site uses the minimizing frame and every bond the best predictor. At identity, the minimizing score has the unique anchored identity minimum. Its frame Hessian is a positive complete graph Laplacian after anchoring the root. Compactness forces minimizers for nearby inputs into a common local neighborhood, and the analytic implicit-function theorem makes this branch analytic. In the same neighborhood each best predictor is the polar direction of a nonzero quaternion average, hence is analytic and independent of its bond tag. This supplies a uniform neighborhood on all periodic restrictions of the fixed lifted patch; repetitions of fine links only reduce the number of variables. On all-good supports the site factors relative to the uniform tag law are identically one. The \(b_e\) are single smooth exponentials.

The common smooth scalar energy \(4(\mathcal S+\kappa\sum_e\operatorname{price}(Q_e))\) near identity has a finite-range Hessian \(H\) with spectrum in a fixed interval \([a_0,a_1]\subset(0,\infty)\), by differentiating (4) on the smooth branch. Use the [finite polynomial whitening][white] with \(a_1\) in place of 32. For fixed order \(n\), put \(u=gT_n\phi\). The uniform weighted row and column bounds on \(T_n\) and its inverse and the weighted quadratic residual \(O(n^4 e^{-c n})\) follow by the same binomial series. Use (1) and the weighted Hölder transfer of the replica proof to get a simultaneous bound \(p(r)^{|I_0|}\), \(p(r)\le C_2 e^{-c_2r^2}\), for \(\|\phi_x\|>r\) at all specified cells. This does not require the transformed hard Haar domain to be a product.

For the replica product reference group \((\phi_x,s_x)\) in each cell, with independent standard Gaussian vectors and independent uniform frame tags. Relative to it retain the exact factors below.

- The site tag factors \(p_x\) relative to the uniform tag law and the bond factors \(b_e\) in (5).
- Each Wilson and smooth-branch bond quadratic divided out into \(H\), with its inverse inserted as an exact local factor even on rough configurations. Retain the entire residual quadratic after \(T_n\).
- The exact Haar and hard principal-domain factors after the finite-range change, and every Pfaffian atom in (8).

Thus the only infinite-range factors are the exponentially decaying Pfaffian atoms with ball supports of polynomial growth. No branch weight is approximated. On a short support that is good on all its involved variables, every site-tag weight is one on all replica swaps, the bond factor is tag independent, and its post-quadratic logarithm has size \(O(g r^3)\) with fixed \(n\) and \(r\). The gauge action terms have the same bound. The Haar and fixed short Pfaffian atom differences from constants are \(O(g r)\) there. All supports containing any rough branch or forbidden Haar hybrid fall into the bad-ball class of the replica lemma.

For clarity, the parameters can be taken in the same noncircular order as in [the existing whitening proof][white]. Fix a sufficiently small positive target diameter exponent. Truncate the Pfaffian split into long and short at a radius linear in \(n\), with slope large enough that the exponentially small long-atom tail wins the enlargement by \(T_n\). Its rooted replica bond budget is then less than \(1/16\), from the \(O(n^4)\) volume growth of each atom's support and the exponential coefficient tail. All short supports have diameter \(D(n)=O(n)\); the rough support budget is bounded by \(C p(r)(1+D(n))^8 e^{c D(n)}\). Choose \(r^2=C_3(1+n+\log(n+2))\) to put this below \(1/16\). The residual quadratic budget is \(O(r^2n^4 e^{-c n})\), so a sufficiently large fixed \(n\) makes it less than \(1/16\). Finally take a fixed positive \(g_0\) so that every all-good hybrid is inside the common smooth patch and all remaining finite-range good budgets stay below \(1/16\). The same choices work in all finite volumes. The [replica connectivity theorem][replica] now gives (2) for bounded observables supported in the product coordinates. A local original-coordinate observable remains finite-support after \(T_n\), with argument support enlarged by a fixed radius. Thus (2) applies in the original link variables as stated.

This supplies pair covariance for the actual first October identity-coarse conditional law, including the full bare Majorana body. It does not address the moving curved coarse mean, a repeated interacting scalar body, the complete ordered W5 source invoices, or the critical physical ratio.

## 5. An exact obstruction to replacing the October kernel by C12 globally

For all fine \(x\), put
\[
 U_0(x)=e^{i\theta f(x_1)\sigma_3/2},
 \quad f(0)=0,\quad f(1)=1,\quad f(2)=-1\pmod 3
\]
in direction zero and take every other link identity. The increasing-coordinate forest of the [C12 averaged kernel][c12] uses direction zero while \(x_1=0\). Its transports are identity. The C12 arithmetic average in direction zero is \(t_\theta I\) where \(t_\theta=(1+2\cos(3\theta/2))/3\). The other averages are identity.

For the October kernel with small \(\theta\), all translated patch inputs agree by period three. The unique frame at every coarse site is the same function of relative \(x\). It is Cartan-valued, since conjugation by the Cartan subgroup preserves the input and the unique anchored minimizer. Thus the direction-zero connectors are the three-link Wilson lines in this frame, unchanged by its conjugation. The other connectors are identity. The original \(J\)-fold box convolution is uniform modulo three, since each uniform centered block projects to the uniform measure modulo three and convolution preserves it. Both nontrivial connector averages therefore equal \(t_\theta I\). October takes their polar direction \(I\), independently of all tags. Consequently \(K_O(U_\theta,I)=K_O(U_0,I)\) exactly for sufficiently small \(\theta\), where \(U_0\) on the right denotes the identity field.

By contrast, with \(h=4/g^2\), \(v\) the number of coarse cells, and \(Z(h)=\int e^{h\operatorname{tr}V/2}\,dV\), the exact C12 density obeys
\[
 \frac{K_A(U_\theta,I)}{K_A(U_0,I)}
  =\left[\frac{e^{h(t_\theta-1)}Z(h)}{Z(h t_\theta)}\right]^v .
\]
Let \(F(h)=h-\log Z(h)\). The substitution \(y=h(1-\cos\varphi)\) in the SU(2) Haar angle integral gives
\[
 h F'(h)=
 \frac{\int_0^{2h} y^{3/2}e^{-y}\sqrt{2-y/h}\,dy}
      {\int_0^{2h} y^{1/2}e^{-y}\sqrt{2-y/h}\,dy}
 =\frac32+O(h^{-1}).
\]
For the error bound use \(|\sqrt{2-y/h}-\sqrt2|\le y/(\sqrt2 h)\) on \(0\le y\le 2h\) and bound the omitted exponential tails by a first-moment estimate. Since \(t_\theta=1-3\theta^2/4+O(\theta^4)\), with \(\theta=b g\) and fixed \(b\ne0\),
\[
 \log\frac{K_A(U_\theta,I)}{K_A(U_0,I)}
    =-\left(\frac98 b^2+O(g^2)\right)g^2 v .
\]
Any common positive fine gauge/fermion factor cancels from the oscillation of the ratio of the two laws. Normalizing each law can only multiply their density ratio by a constant. Its range thus cannot be bounded above and below by volume-independent positive constants on a joint sequence with \(g\to0\) and \(g^2v\to\infty\). These points are in open smooth regions and the two kernels there are continuous, so the same obstruction holds for essential bounds. This eliminates a global multiplicative comparison even at small curvature. A proof built from the finite-support tagged factors, as above, avoids that comparison.

## Replay

Run **python3 -I -B verify_october_identity.py**. The script checks 12 convolution orders by exact integer counting, and 800 rational tag-deletion examples with vanishing local tag masses. The tag graph examples test the factorization and restoration algebra, not a physical-volume covariance estimate. The SU(2) Haar replay evaluates the scaled per-cell logarithmic comparison at four coupling values. At \(g=0.02\), it gives \(-1.1250562518\), approaching the analytic value \(-9/8\).

All claims are first-block results. The original tags, normalized kernels, and scalar fine Majorana factor are included. No milestone completion is implied.

[base]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1393f147044ca7e3357b55e805cbdd4beca172c6
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[w5]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md
[c12]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_20261124/compact/averaged_compact_coercivity.md
[white]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md
[replica]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md
[ruelleproof]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md
[ruelle]: https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B47%5D.pdf
[block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean
