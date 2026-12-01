# Connected mass responses with all intermediate coarse links integrated

Fix the second retained gauge field at identity on a four-torus with \(9\mid N\). Integrate all original fine links \(U\) and all first retained links \(B\) with the **two actual normalized 81-path gauge kernels** of the Wilson block, at the same coupling \(g>0\) and fixed kernel parameter \(\kappa=1\). Keep the original antiperiodic temporal spin structure and the full first-block lifted Pfaffian
\[
 L_m=D_W(U,m)+Q_3(U)^\dagger Q_3(U),\qquad
 p_m(U)=\operatorname{Pf}_{\rm or}(CL_m)>0.
\]
The second kernel acts on gauge links. No second fermion variable has been integrated. Denote the complete normalized positive law by
\[
 d\mu_m(U,B)\ \propto\
     p_m(U)e^{-S_W(U)/g^2}K_g(B\mid U)K_g(I\mid B)\,dU\,dB .
 \tag{1}
\]
Here \(S_W=2\sum_p\|I-U_p\|^2\), the dimensionless convention of the compact-kernel proof. Let \(M_x(U,B;m)\) be the same gauge-invariant transported first-block quadratic scalar as in the [first compact root][first]. Let \(h_z=\tfrac12\operatorname{Re}\operatorname{tr}_{12}(L_m^{-1})_{zz}\) and \(H=\sum_z h_z\).

There is a fixed \(g_*>0\) and there are \(c,C>0\), all independent of \(N\), such that for \(0<g\le g_*\) and \(|m|\le 1/5184\),
\[
\begin{split}
 \left|\operatorname{Cov}_{\mu_m}\!\left(
      \mathbb E[M_x\mid B],\mathbb E[H\mid B]\right)\right|
 &\le Cg^4,\\
 \left|\mathbb E_{\mu_m}\operatorname{Cov}_{\mu_m}(M_x,H\mid B)\right|
 &\le Cg^4 .
\end{split}\tag{2}
\]
See [the fixed-depth extension](fixed_depth_covariance.md) for the separate covariance contributions along every finite history with identity terminal links.

No admissibility restriction is imposed on \(B\) or \(U\). In particular both terms in the exact total-covariance decomposition are small even though the first conditional-fiber bound alone requires controlled curvature of \(B\). The same-sea scalar equation \(\mathbb E_{\mu_m}M_x=0\) has a unique simple real zero in the fixed mass interval whenever \(g^2+e^{-cN}\) is sufficiently small. Its absolute value is \(O(g^2+e^{-cN})\). This result constrains the second retained field, and the physical thermal Ward prescription remains separate.

## 1. Compact coercivity with the entire intermediate field present

Make the exact nested forest changes of variables. First use the original fine forest, fixing its coarse roots. Next use the forest of \(B\), fixing its second-level roots, and let its rotations act on \(U\) by the extension constant within each \(U\)-cell. That extension preserves the already fixed fine forest links. Each step is a change to independent Haar variables on nonforest links and independent normalized Haar orbit variables. The gauge action, normalized kernel and these scalar source observables are invariant under the changes. The second retained field stays at identity. Thus the two remaining coordinate sets are the full 244 nonforest links per first cell and the full 244 nonforest links per second cell. There are \(244(81+1)\) integrated triples per second cell.

Use the two normalized scalar potentials \(V_1=\sum_a V_g(B_a,U)\) and \(V_2=\sum_a V_g(I_a,B)\) with the exact kernel denominators. After removing only the field-independent constants common to all normalized expectations, the gauge energy is
\(\mathcal S=S_W(U)+V_1+V_2\). All summands are nonnegative, including the normalized potentials where the matrix path average vanishes. The [coarse Wilson transfer inequality][grouped], equation (11), gives
\[
 S_W(B)\le2706 S_W(U)+96 V_1 .
\]
The [all-compact relative staircase coercivity][relative], equation (2), gives
\[
\begin{split}
 \sum_U\|U_e-E_e(B)\|^2
 &\le1704\left[2\sum_p\|I-E_p(B)^{-1}U_p\|^2+V_1\right]
 \le1704(48710)\mathcal S,\\
 \sum_B\|B_e-I\|^2
 &\le1704\left[S_W(B)+V_2\right]\le1704(2706)\mathcal S .
\end{split}
\]
For the first inequality on the last side, the triangle bound costs \(2S_W(U)+2S_W(E(B))\), with \(S_W(E(B))=9S_W(B)\). The forest variables of \(U\) and \(B\) used in these sums are exactly those of (1), and any frozen forest occurrence adds zero. Each coarse link occurs at 27 fine offsets in the [staircase field][stair], so
\[
 \sum_U\|U_e-I\|^2+\sum_B\|B_e-I\|^2
 \le2\sum_U\|U_e-E_e(B)\|^2+55\sum_B\|B_e-I\|^2
 \le419610000\,\mathcal S .
\]
Let \(u\) collect the real principal Pauli triples at both levels. Since \(\|I-\exp(iu_e\cdot\sigma/2)\|\ge |u_e|/\pi\) for \(|u_e|\le2\pi\), this proves \(\mathcal S\ge c_0\|u\|_2^2\) with \(c_0=(419610000\pi^2)^{-1}\). Conversely \(S_W\) is a sum of local terms bounded by a fixed multiple of the squares of link angles on their supports. The same bound holds for either normalized kernel potential, because \(V_g\le4(1-q)\), and \(1-q\) is half the average squared distance between the retained link and its 81 unitary paths. The length at most 19 of each path, the finite incidences and the triangle inequality give \(\mathcal S\le C_0\|u\|_2^2\) on the entire compact domain. All these inequalities include the compact boundaries.

Write \(J_m(u)=\log p_m(U)-\log p_m(I)\). Simultaneous color conjugation fixes the vacuum and gives \(\nabla J_m(0)=0\), including with the thermal seam. The [all-compact Pfaffian Hessian bound][hessian] therefore gives \(|J_m(u)|\le (A_2/2)\|u\|_2^2\). It applies with \(Q_3\) constant in the fine forest gauge and \(B\) absent from \(L_m\). For \(g^2A_2\le c_0\), the actual full energy \(\mathcal H=\mathcal S-g^2J_m\) is bounded below by \((c_0/2)\|u\|^2\) and above by \(C\|u\|^2\), with zero value and first derivative at zero. The gradient and curvature statements are for the exact density, with no mean-replacement operation.

## 2. Uniform moments and replica connectivity on the complete two-level law

We check the inputs of the one-level method on this particular two-level probability. Group the coordinate triples into the second cells and set \(u=gz\). The product of actual Haar densities has fixed finite Gaussian moments per cell and a fixed positive lower measure for the cube of scalar coordinates \([-1,1]\) when \(g\le1\). The positive local upper and lower action bounds above hold on every subspace obtained by setting the complementary cells to zero. This verifies the stability and bounded-cube conditions of the [common-family compact marginal theorem][ruelle]. For two disjoint cell sets the gauge interaction difference is the sum over exactly those finite supports that meet both sets. Each of the three terms in that difference is bounded by \(C\) times the squared angle sum in its support. By finite incidence this verifies the theorem's two-region kernel with a bounded finite-range kernel. There is no derivative requirement for a normalized potential at a canceled path average. For \(J_m\), twice integrate its cross Hessian from [the all-compact bound][hessian]. Its magnitude is bounded by \(C\sum_{i,j}e^{-\gamma d(i,j)}|u_i||u_j|\) over links in the two cell sets. Taking \(2ab\le a^2+b^2\), summing the fixed counts per cell, and using \(g\le1\) gives a fixed summable kernel in the scaled action. All Ruelle hypotheses therefore hold with constants independent of \(N,m,g\). In particular there are \(t_0>0,\ B_0\ge1\) with
\[
 \mathbb E_{\mu_m}\exp\!\left(t_0\sum_{i\in K}|z_i|^2\right)
 \le B_0^{|K|}
 \tag{3}
\]
for every specified link set at either or both levels. The grouping into second cells used to apply Ruelle costs at most the number of specified links in the exponent of \(B_0\).

Here is a choice of finite parameters for the [positive replica criterion][replica]. The gauge Hessian \(A=\mathcal S''(0)\) is finite range \(R\) in fine units and \(2c_0I\le A\le CI\), by the quadratic bounds. The mixed fine and coarse link Taylor bounds of the [exact normalization][kernel] are uniform at a fixed small coordinate radius. Each potential uses just the same original 81 paths, whether its link coordinates lie on the first or second lattice. Set \(q=1-2c_0/C\), increasing \(C\) if necessary so that \(0<q<1\). For fixed \(J\) use the exact invertible change \(u=gT_J\phi\), where
\[
 T_J=C^{-1/2}\sum_{j=0}^J\frac{\binom{2j}{j}}{4^j}(I-A/C)^j .
\]
For some fixed \(\eta,s>0\) the weighted row and column bounds of \(T_J\) and \(T_J^{-1}\) are uniform for all sufficiently large \(J\), and
\(\|T_JAT_J-I\|_\eta\le C_1e^{-sJ}\). Indeed, the \(j\)-th power has range \(jR\) and operator norm at most \(q^j\), so its weighted row bound is at most \(C(1+j)^4 e^{\eta jR}q^j\) and similarly for columns. The series tail is exponentially small for small fixed \(\eta\). The inverse bound follows by comparison with \(A^{1/2}=AA^{-1/2}\) and a converging weighted Neumann series. The bounds pay both levels since at most eight oriented link labels occur at a fine vertex. By (3) and the replica inverse-change Hölder bound, \(\phi\) has uniform simultaneous exponential moments. In particular the bad-site weight for a threshold \(r\) is bounded by \(B_1e^{-t_1r^2}\).

Under this change keep the exact product Gaussian reference, the full residual quadratic, all untruncated gauge Taylor remainders, every Haar principal-domain factor and every \(J_m\) compact atom. The latter have the original uniformly summable weighted compact-support norm on connected fine sets \(Y\) by the [compact inverse/logarithm theorem][inverse]. Split only their declared supports into long \((|Y|>L_J)\) and short. Because \(T_J\) is finite range \(JR\), an expanded support is in the \(JR+O(1)\) neighborhood of \(Y\), has size at most \(C(1+J)^4|Y|\), and has diameter at most \(|Y|+C(1+J)\). These estimates imply that for some \(\kappa_0>0\) the entire weighted replica bond sum of the long terms is bounded by
\[
 C(1+J)^8 e^{C\kappa_0 J-aL_J/2}
\]
where \(a>0\) is a fixed compact-support exponent. For example, bound the original root placements by \(C(1+J)^4\), pay the other \(C(1+J)^4|Y|\) for \((|X|-1)\), and choose \(\kappa_0\le a/4\) to absorb \(|Y|e^{\kappa_0|Y|}\) into its exponential reserve. Choose \(L_J=O(1+J+\log(1+J))\) to make this less than \(1/16\). Every remaining short support lies in a ball of diameter \(D_J=O(1+J+\log(1+J))\) about any of its involved variables. Choose \(r_J^2=O(D_J+\log(2+D_J))\) large enough that
\[
 2B_1 e^{-t_1r_J^2}C(1+D_J)^8e^{2\kappa_0D_J}\le1/16 .
\]
This is the entire connected bad-ball part of the criterion. The assigned \(J\) can now be taken large enough for the residual quadratic's good-field bond sum \(C r_J^2e^{-sJ}\) to be at most \(1/16\). These choices are fixed before \(g\) and \(N\).

On a short support with no bad site, every \(gT_J\phi\) field occurrence has norm at most \(C g r_J\). Its complete gauge remainder divided by \(g^2\) is \(O(g r_J^3)\), by the uniform local Taylor radius, and the Haar logarithm differences and short Pfaffian differences are \(O(g r_J)\) in the complete summed rooted norm for the fixed support ranges. All principal-domain hard factors are active with indicator one on that good region once \(g\) is small. The remaining short good-support bond sum therefore tends to zero, and is at most \(1/16\) for one strictly positive volume-independent bound \(g_*\). Constants and residual actions have been kept in the identical factorization of (1). A hard factor remains exactly zero where its original domain fails, and its bad support is included in the bad-ball bound. By the [exact replica theorem][replica] the two-replica connectivity satisfies
\[
 \mathbb P(i\leftrightarrow j)\le \tfrac43 e^{-\kappa_0d(i,j)}
 \tag{4}
\]
on the complete two-level law. The original orbit Haar variables can be integrated since the observables and all factors in (1) are invariant under their rotations.

## 3. The outer covariance

The all-compact scalar locality proof from the [conditional slope note][slope], Section 1, applies to \(M_x(U,B;m)\) and \(h_z(U;m)\) on both sets of real link coordinates. In this application both vacuum fields are identity, so the first variation with respect to any \(U\) or \(B\) angle vanishes by common color conjugation, without a flat-holonomy comparison. The same statement holds with the antiperiodic temporal seam because its matrices are scalar in color. The resolvent atom expansion gives their single and mixed link derivatives with weight \(C e^{-c d(a,e)}\) and \(C e^{-c[d(a,e)+d(a,f)]}\) for an observable anchored at \(a\). For \(M_x\), \(B\) occurs only in its attached path, with length bounded by the kernel atom range. Replacing the fields by arbitrary replica hybrids still gives real compact links, so the all-compact constants are valid. The zero first derivative gives site variation at most
\[
 Cg^2 e^{-c d(a,i)}|\phi_i-\psi_i|
             \sum_j e^{-c d(a,j)}(|\phi_j|+|\psi_j|).
\]
The complete proof is the same two-derivative and weighted-whitening argument as that of the conditional slope note, with no deterministic curvature contribution. The replicated moment (3) after inverse whitening bounds the eighth moments of the four factors in the product of two such site variations. Applying the exact swap covariance inequality and (4) thus gives, for either choice \(O_a,O_b\) from these two marked families,
\[
             |\operatorname{Cov}_{\mu_m}(O_a,O_b)|
                   \le Cg^4e^{-c d(a,b)}.                  \tag{5}
\]
The square-root loss in the connectivity exponent comes from Cauchy–Schwarz, with no independence asserted between mark amplitudes and the connecting cluster.

Translations by nine fine sites preserve (1), the block geometry and the retained identity field. Translating the temporal seam is a sitewise spin-sign conjugation and preserves the original odd orientation on each twelve-coordinate site. For a fixed first retained site \(x\), average \(M_x\) over its orbit of \(V/9^4\) sites under these translations, writing the result as \(M_{\rm av}\), where \(V=N^4\). The global \(H\) is translation invariant. The \(B\) marginal is invariant and the conditional expectations commute with these translations, so the **outer** covariance is unchanged on replacing \(M_x\) by \(M_{\rm av}\). Equation (5) gives
\[
 \operatorname{Var}_{\mu_m} M_{\rm av}\le Cg^4/V,
          \qquad \operatorname{Var}_{\mu_m} H\le CVg^4 .
\]
Each variance can only decrease after conditioning on \(B\), by the \(L^2\) projection identity. Cauchy–Schwarz now proves the first estimate (2) on the actually mixed \(B\) marginal, with no fine-field condition at fixed rough \(B\). The sum of the two covariances in (2) equals the total covariance \(\operatorname{Cov}(M_x,H)\) by exact conditioning. This total is bounded by \(Cg^4\) from (5) and summation over \(z\), proving the second estimate as well.

## 4. The same-sea root and what is still needed

For \(j=0,1\) the same localized second variation about the joint identity field gives
\[
 \left|\partial_m^j\left(M_x-\frac m{1+m}\right)\right|
 \le C\left[e^{-cN}+\sum_i e^{-c d(x,i)}|u_i|^2\right].
\]
The periodic identity value is exactly \(m/(1+m)\), and the antiperiodic seam is handled by moving it opposite the anchor and paying the exponentially small atom tail. Equation (3) bounds the expected difference by \(C(g^2+e^{-cN})\). Differentiate the same positive normalized quotient (1) before whitening. Only \(p_m\) and \(M_x\) depend on mass, so its derivative is the expected explicit kernel derivative plus \(\operatorname{Cov}(M_x,H)\). This gives the free slope \((1+m)^{-2}\) with error \(O(g^2+e^{-cN})\), and the expected scalar is within this error of \(m/(1+m)\). Strict endpoint signs at a sufficiently large multiple of the error and the strict positive slope give the unique simple zero claimed above. In particular the result is valid along \(g^2=K/\log N\) for fixed \(K>0\) and all sufficiently large compatible \(N\).

Removing the identity condition at the second retained field introduces the next projected covariance. This calculation handles one additional integrated gauge scale, independently of any interacting C15 fermion-block iteration. It neither fixes the bare mass from the original thermal Ward determinant nor proves that integrating over all remaining gauge scales retains the stated covariance. The established kernel and its sign are retained throughout.

## Review and finite replay

Human operator liukn-thp. An OpenAI Codex research agent derived and replayed the two-level estimates. A separate coordinating OpenAI Codex agent reviewed the coercivity, scalar source choice, fixed-depth extension and limits of the claim. Work under [Stage 45, Issue 72][stage], on B08 in the Wilson–Majorana route. The pinned starting repository version is 1393f147044ca7e3357b55e805cbdd4beca172c6.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_second_covariance.py
~~~

The numerical replay evaluates both complete normalized gauge kernels, including their Bessel denominators, in six noncommuting \(9^4\to3^4\to1^4\) fixtures. It checks the staircase equality, compact transfer and global coercivity with exact geometric coefficients. The diagnostic projection calculation uses rational weights in finite translation-invariant sample laws with both covariance terms nonzero. It checks the total-covariance split and the invariance of its outer term under anchor averaging. Spatial decay in the actual two-level compact law is proved analytically in Sections 2–3.

[first]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/b08_compact_mass_root.md
[slope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/b08_conditional_slope.md
[grouped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage45_energy_rough_20261124/background/fixed_group_scalar_precision.md
[relative]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/curved/shifted_compact_coercivity.md
[stair]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/compact/staircase_reconstruction.md
[hessian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/compact/all_compact_pfaffian_hessian.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md
[ruelle]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md
[replica]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md

[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
