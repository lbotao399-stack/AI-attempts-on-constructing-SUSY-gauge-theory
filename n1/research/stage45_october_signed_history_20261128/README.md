# A complete fixed-depth October source expansion through singular fine histories

This is Wilson–Majorana C15 work under [Issue 119][issue] and [Stage 45][stage]. Fix a depth \(k\ge2\). Use the complete original ratio-three October gauge kernels and normalized Majorana kernels in sequence, with the bare thermal Wilson input, periodic gauge links, and its antiperiodic time seam. Start from the original unnormalized oriented Boltzmann polynomial. The actual successive block outputs are integrated by exact Fubini in one joint history. In particular the second block uses the exact first output, with every degree and the source-free scalar.

There are \(\delta_k,m_k,g_k,b_k,c_k,r_k>0\), independent of volume and of terminal holonomy, as follows. Fix any real terminal \(V\) with intrinsic fundamental curvature at most \(\delta_k\), let \(|m|\le m_k\) and \(0<g\le g_k\). The full conditional partition integrates every compact gauge history at the first \(k\) levels and the complete corresponding internal Majorana coordinates. Its scalar value is strictly positive in the original orientation. Its complete normalized source logarithm has connected terminal-cell atoms with
\[
 \sup_x\sum_{Y\ni x}e^{b_k|Y|}
      \|(\log\mathcal Z)_Y\|_{2,r_k,c_kg}\le C_k .
 \tag{1}
\]
The norm is the absolute coefficient sum at terminal Grassmann radius two, fixed positive original-source radius \(r_k\), and simultaneous coarse Pauli Taylor radius \(c_kg\) about the admitted real \(V\). All original canonical linear fine Grassmann sources, their contacts, and every terminal coefficient remain. Here \(\mathcal Z=Z(Ve^{i\zeta\cdot\sigma/2},\chi,\eta)/Z(Ve^{i\zeta\cdot\sigma/2},0,0)\). The scalar denominator and its extracted normalizers are specified below as part of the exact formula.

The fixed signed mass interval includes any \(m=O(g^2)\) once \(g\) is sufficiently small at this depth. It is a pin-assisted conditional estimate, with constants allowed to depend on \(k\). The unblocked physical signed normalization, scale-uniform tuning, and output membership in the specified iterative input class require separate estimates.

## 1. Exact joint fermion form and the smooth reference gap

Use W5's [equation (29)][fermion] for each actual normalized Gaussian pin. Write \(\psi_0,\dots,\psi_{k-1}\) for all internal Majorana variables, \(\psi_k=\chi\), and \(Q_j=Q_3(U_j)\) for the literal centered forest average. In the W5 normalization the penalty is \(a_j(\psi_{j+1}-Q_j\psi_j)^T C(\psi_{j+1}-Q_j\psi_j)/2\), with \(a_j>0\) fixed. The argument allows a specified positive factor multiplying \(Q_j\) in the penalty, with the factor carried in every residual and source below. For clarity the formulas use the W5 factor one. The charge form \(C\) below is the sitewise form on the complete spaces at all levels.

Use the exact nested forest coordinates of [the history gauge proof](october_history_gauge_stability.md). In this chart write the whole fermionic exponent as
\[
 -\tfrac12\psi^T C M(U)\psi
   +\psi^T\xi_\chi(U)+\psi^T\xi_\eta(U,\Omega)
   -\tfrac{a_{k-1}}2\chi^T C\chi .
 \tag{2}
\]
Here \(\xi_\chi=a_{k-1}Q_{k-1}^T C\chi\) in the last internal slot, the other slots are zero, and \(\xi_\eta\) is the original fine source with its exact fine endpoint orbit rotations \(\Omega\). All \(\operatorname{Pf}(a_j C)\) normalizers and original fine orientation factors are retained. Real adjoint \(Q_j\) commutes with the sitewise spin charge form in the rectangular sense. Thus \(M^T C=CM\). Its Hermitian part is the quadratic form
\[
 \langle\psi_0,(W(U_0)+m)\psi_0\rangle
   +\sum_{j=0}^{k-1}a_j\|\psi_{j+1}-Q_j(U_j)\psi_j\|^2,
 \qquad \psi_k=0 .
 \tag{3}
\]
The matrix (2), its charge form, and the source rows are finite range in terminal-cell units. Their entries are uniformly bounded (at fixed \(k\)) on all original compact fields. Endpoint frames and the temporal seam are included.

Use aligned centered cells \(3x+\{-1,0,1\}^4\) for the forests and their nested unions for terminal cells. At the coherent staircase \(E(V)\) every path internal to a terminal cell is the identity in gauge coordinates. Place the fine thermal seam on the common cell boundary using its spin sign conjugations at all levels. Then on that cell \(Q_{k-1}\cdots Q_0\) is the constant coisometric average with coefficient \(L^{-2}\) on each fine site, \(L=3^k\). The fine internal Wilson bond form and this average give
\[
 \|\psi_0\|^2\le C_k\bigl(\langle\psi_0,W(E_0)\psi_0\rangle
                          +\|Q_{k-1}\cdots Q_0\psi_0\|^2\bigr)
\]
by the free-boundary scalar Poincaré inequality in each cell. Crossing fine bonds have nonnegative Wilson energy, so none is required in this lower estimate. Write \(d_j=\psi_{j+1}-Q_j\psi_j\), \(\psi_k=0\). Iterating \(\psi_{j+1}=Q_j\psi_j+d_j\) bounds \(\|Q_{k-1}\cdots Q_0\psi_0\|\) by \(\sum_j\|d_j\|\), and bounds each \(\|\psi_j\|\) by \(\|\psi_0\|+\sum_i\|d_i\|\), since all these \(Q_j\) are contractions. This proves a positive lower bound in (3) at \(m=0\) on the entire internal direct sum, independent of volume and terminal holonomy.

Let \(U_*\) be the gauge-only smooth stationary history from the gauge proof. Its coordinates differ from the coherent staircase by \(O_k(\delta_k)\) in supremum. Fixed ranges give \(\|M(U_*)-M(E)\|\le C_k\delta_k\). Choosing \(\delta_k,m_k\) small fixes a common strictly positive accretivity gap \(\gamma_k\) of \(M_*=M(U_*)\) on the stated signed interval. This gap is used only at the stationary reference. The complete actual matrix \(M(U)\) can be singular or have a negative oriented Pfaffian on included compact histories.

## 2. A finite-range change of internal Berezin variables

Choose \(\lambda>0\) so that \(X=I-M_*/\lambda\) has operator norm at most \(q<1\) uniformly. This follows from the common accretivity and norm bounds. With \(c_j=\binom{2j}{j}/4^j\), use
\[
 T_n=\lambda^{-1/2}\sum_{j=0}^n c_jX^j,\qquad
 P_n=\lambda^{-1}\sum_{j=0}^n X^j,\qquad
 B_*=CM_*.
 \tag{4}
\]
Both polynomials have finite range. Each \(X^j\) has on each row at most \(C_k(1+j)^4\) terminal-cell endpoints times the fixed internal dimension, and operator norm at most \(q^j\). At sufficiently small fixed distance exponent the binomial and resolvent series then converge in the absolute weighted row and column norms. In these norms \(M_*T_n^2-I\) and \(I-M_*P_n\) are bounded by \(C_k e^{-c n}\) at a possibly smaller rate \(c>0\). The first identity follows by squaring the absolutely convergent binomial series and multiplying by \(M_*\). In particular \(T_n\) is invertible for all sufficiently large \(n\): the infinite limit squares to \(M_*^{-1}\), has a uniformly bounded inverse, and the operator-norm tail is uniformly small. The exact change of variables uses \(T_n\), not its infinite limit. Each of its powers is charge-symmetric, so \(T_n^T C=CT_n\) and \(T_n^T B_* T_n=CM_*T_n^2\).

Let \(\xi_*=\xi_\chi(U_*)\), \(s_n=P_n C^{-1}\xi_*\), and change the internal generators by \(\psi=T_n\lambda_f+s_n\). Keep \(\det(T_n)^{-1}\) in the original Berezin orientation. This is exact for the entire finite polynomial even through singularities of the actual \(M(U)\). The reference source-only term moves outside as
\[
 F_n(\chi)=-\tfrac{a_{k-1}}2\chi^TC\chi
                 +s_n^T\xi_*-\tfrac12 s_n^T B_* s_n .
\]
The independent internal reference is \(-\lambda_f^T C\lambda_f/2\). The other reference terms are
\[
 -\tfrac12\lambda_f^T C(M_*T_n^2-I)\lambda_f
       +\lambda_f^T T_n^T(\xi_*-B_*s_n).
 \tag{5}
\]
Their coefficient norm, with absolute internal radius one and terminal radius two, is exponentially small in \(n\) after the polynomial support-placement cost. Indeed \(\xi_*-B_*s_n=C(I-M_*P_n)C^{-1}\xi_*\). The full remaining perturbation is exactly
\[
 -\tfrac12(T_n\lambda_f+s_n)^T C[M(U)-M_*](T_n\lambda_f+s_n)
 +(T_n\lambda_f+s_n)^T
       [\xi_\chi(U)-\xi_*+\xi_\eta(U,\Omega)] .
 \tag{6}
\]
Thus external contacts and signs are retained by a polynomial identity. No covariance at the actual history has been evaluated.

Normalize the site Grassmann reference by its original onsite Pfaffian once per complete field. Evaluation against its product Gaussian contracts the absolute coefficient norm at internal radius one. For one site its coefficient on an ordered monomial is a Pfaffian of a principal submatrix of the unitary \(C^{-1}\), hence has absolute value at most one by determinant compression. For many sites the reference product factors, with the inherited ordering and signs, and the bound is the same. This applies inside a bad collar together with its full bosonic integration, and outside in the independent good-cell reference.

## 3. Exact tagged integration with independent reference variables

Use the positive finite polynomial gauge transformation \(u=v+gT_n^{\rm g}\phi\) of the smooth gauge Hessian. Its inverse and row/column bounds are uniform, the weighted quadratic residual is exponentially small in \(n\), and its least eigenvalue stays bounded below. By (5) of [the relative gauge proof](october_history_gauge_stability.md), the relative gauge exponent after the change is at least \(\alpha_k\sum_x|\phi_x|^2\) on its principal domain, for any fixed site tags after the bond-tag sum. Here \(\alpha_k>0\) is independent of \(n\). Use the independent Gaussian, onsite Grassmann, uniform tag and orbit Haar references, grouped into full terminal cells.

Extract exact gauge and Haar constants. Keep the local Taylor counterterms even on rough fields as in [the one-step expansion][onecopy]. The full gauge linear term vanishes at \(v\). Keep the gauge remainders and residual quadratic, Haar ratios including hard indicators, site likelihoods and the entire fermionic factors (5)–(6). Each support lies in a radius \(D_n=O_k(1+n)\) ball about any of its cells. Include the full finite polynomial neighborhoods, all source endpoints, and all variables entering any branch test, with connecting paths as needed.

Choose \(b=b_n=c'_k(1+n)^{-4}\). The two fermionic reference errors in (5) are globally weak. Their rooted norm with weight \(e^{3b|Y|}\) is bounded by a polynomial in \(n\) times \(e^{-cn}\) by (4). Assign each matrix row its \(O_k(n)\) box, which contributes a bounded exponential support weight and at most \(O_k((1+n)^4)\) row placements per root. The gauge residual quadratic obeys the same good-field estimate with an extra \(r^2\), where \(r\) is the complete cell norm threshold. Original-source terms in (6) are globally weak at a small fixed original-source radius, since every term contains such a source and the compact rotations and polynomial row budgets are bounded.

The remaining short fermionic atoms in (6) have compact coefficient norm \(O_k(1)\) per original label at internal radius one and retained radius two. They are \(O_k(g r)\) on all-good supports by the finite-range Wilson hopping and block derivatives. The finite transforms enlarge each support only by their ranges, so the rooted count after enlargement is polynomial in \(n\). In particular the full compact norm sum of these short labels touching a bad-center set \(B\) is at most \(K_n|B|\) with \(K_n\) polynomial in \(n\).

Partition by the exact bad cells \(|\phi_x|>r\). Join bad centers whose radius \(D_n\) balls intersect. The union of those balls for one component \(B\) is \(\Gamma_B\). Its block retains every short factor touching \(B\), including zero-capable site likelihoods, hard Haar factors and the complete fermion exponentials. Every such factor lies inside \(\Gamma_B\). All other short factors use their exact good Mayer increments. Global weak factors stay outside block decorations. Keep \(p_r^{|\Lambda_k|}\) from the good-ball probability and \(p_r^{-|\Gamma_B|}\) in each block. The block fermionic variables are integrated together with the incident weak factors when grouping connected components. Bound their absolute coefficient norm before the onsite reference evaluation. Thus disjoint components factor with every internal generator accounted for.

Extend the gauge variables of a block by zero outside \(\Gamma_B\) and choose outside tags arbitrarily. Omitted Haar domains are valid and omitted site likelihoods are one on their all-good supports. Every omitted scalar cost is on a good support and if nonzero touches the collar, since the costs vanish at \(v\). The rooted good cost bound below charges at most \(|\Gamma_B|\) for all of them. Hence the complete gauge-relative lower bound applies to the extended integrand. The kept Haar ratios and site likelihoods cost at most \(e^{H_n|B|}\), with \(H_n\) polynomial in \(n\) by fixed factor upper bounds and finite incidence. The fermion polynomial decoration costs \(e^{K_n|B|}\) by submultiplicativity before contraction. Using \(p_r^{-1}\le2\) and reserving half of the lower Gaussian exponent on the bad centers yields the total block norm bound
\[
 \exp\!\left[-\frac{\alpha_kr^2}{2}|B|+(H_n+K_n)|B|
       +|\Gamma_B|\{\log2+1+(d_k/2)|\log\alpha_k|\}\right].
 \tag{7}
\]
Here \(d_k\) is the real gauge dimension per terminal cell. This estimate uses Gaussian integration on the whole collar and the complete Grassmann absolute norm. It keeps the exact polynomial through singularities.

To include terminal Pauli perturbations \(\zeta\), freeze both real references. Only the retained argument of the last gauge kernel changes. Extract its exact stationary link tilt as in [the preceding one-step proof][onecopy]. The residual tagged bond ratio minus one at Taylor radius \(s=c_\zeta g\) has norm at most \(e^{C_k c_\zeta\sum_{x\in X_e}|\phi_x|}-1\). This uses the tagwise bound on the difference of the actual and stationary predictions by \(C_k\|u-v\|_{\rm local}\), from the relative gauge proof, and the fact that the posterior bond weights are probabilities. The total weighted good increment is small when \(c_\zeta\) is small. Retain the full ratio on any support meeting a bad center. Their product in a bad block costs at most \(\exp(C_{k,n} c_\zeta\sum_{\Gamma_B}|\phi_x|)\). Young's inequality absorbs this into \(\alpha_k\sum|\phi|^2/4+|\Gamma_B|\) by decreasing \(c_\zeta\). Reserve in (7) the resulting bad-center penalty \(\alpha_kr^2/4\) and an extra collar cost \(+|\Gamma_B|\).

## 4. Ordered parameter selection and normalization

Put \(n_{\rm ball}=(2D_n+1)^4\) and \(\Delta_n=(4D_n+1)^4\). The collar of a \(j\)-center block has at most \(n_{\rm ball}j\) cells, and at most \(n_{\rm ball}\Delta_n^{2j-2}\) such connected center sets have a collar containing a chosen root. Choose one center within distance \(D_n\) and use a depth-first spanning tree walk for the count. Thus the reserved (7), charged \(e^{3b|\Gamma_B|}\), is summable with rooted norm at most \(b/8\) if \(r^2\) is a sufficiently large fixed multiple of
\[
 H_n+K_n+n_{\rm ball}(1+d_k|\log\alpha_k|+3b)
                  +\log(2\Delta_n^2+16n_{\rm ball}/b)+1 .
\]
This grows polynomially in \(n\) up to its displayed logarithm. Choose \(n\) large enough that all weighted residual Mayer norms after that threshold cost are below \(b/32\), and freeze \(n,r,b\). Then choose \(g\) small enough that all remaining short good increments together cost below \(b/32\). Their bounds are \(O(gr^3)\) for the exact gauge higher remainders, \(O(gr)\) for the Haar and fermionic differences, and zero for site increments on good supports. At this fixed geometry choose \(r_k,c_\zeta>0\) to make all original-source and coarse-perturbation good factors cost at most \(b/16\), with the Young reserve above. These choices make the omitted scalar cost used in (7) less than one per root, and they precede the volume.

Apply the overlap grouping and two connected-tree bounds of [the one-copy logarithm theorem][connected]. The elementary bad-block plus weak-factor norm is at most \(b/4\). The proof of that theorem applies because the independent reference, now also with normalized onsite Grassmann evaluation, is contracting in the displayed coefficient norm and factors on disjoint supports. This gives the exact connected logarithm of the relative integral \(\Xi(\zeta,\chi,\eta)\), including its body, at joint radii \((2,r_k,c_\zeta g)\) with rooted norm at most \(b/4\). It gives \(\Xi(\zeta,0,0)\ne0\) in the same chart.

The original \(Z\) is \(\Xi\,\exp F_n(\chi)\) times the exact scalar prefactor. That prefactor consists of the original gauge and Berezin kernel normalizers, the stationary gauge factor \(e^{-G_{\rm sm}(v)/g^2}\), the terminal link tilt, \(g^{d_k|\Lambda_k|}\det T_n^{\rm g}\), all principal Haar densities at \(v\), \(p_r^{|\Lambda_k|}\), and the oriented \(\det(T_n)^{-1}\) with the onsite Pfaffians used to normalize the reference. Every factor is nonzero. The actual oriented Pfaffian is real at all real compact histories. The charge-normalized Pfaffian is real analytic in the original connected product of \(SU(2)\) links. Its square is \(\det M\), which is real by \(\Gamma_5\)-Hermiticity since every real spin-scalar pin commutes with chirality. At the smooth reference the determinant is strictly positive by accretive interpolation to the identity. The Pfaffian is therefore real in an open neighborhood and real throughout the connected product by the analytic identity theorem. The original normalized kernel orientations are calibrated at positive accretivity.

For real \(m>0\), (3) controls every compact history, by the triangular recursion from \(\|\psi_0\|^2\) and the residuals. Its oriented Pfaffian is positive by accretive interpolation to the identity. The conditional \(Z\) is positive there. Continuity in real mass and the nonvanishing on the entire signed interval extend positivity to every admitted \(m\), even though the signed individual history coefficients have all been integrated.

The fully normalized connected scalar and source identity is
\[
 \log\mathcal Z=F_n(\chi)+\log\Xi(\zeta,\chi,\eta)-\log\Xi(\zeta,0,0).
\]
The subtraction deletes exactly the zero-Grassmann coefficients. The finite-range \(F_n\) has a uniform rooted bound at retained radius two by (4). This proves (1). Finite-lattice Fubini agrees with applying each exact normalized block in sequence, because every coefficient is computed by finite Berezin operations and bounded compact gauge and tag integrals. The generated first output enters as an unnormalized polynomial, including at possible zeros of its body. Exact source covariance follows by conjugating the fields and their source endpoint frames in the original integral. The original polynomial Berezin identities transport under the same integrations with all breaking and contact insertions.

The [retained fluctuation estimate](retained_fluctuation_size.md) also gives an \(O_k(g^2)\) bound on the complete generated degree-four-and-higher retained interaction after the exact stationary Gaussian is extracted.

## Scope and review

The result controls a fixed number of actual compact October steps for the bare input and a fixed admitted terminal curvature domain. The constants can deteriorate with depth. The unrestricted terminal gauge integration, a physical critical mass and signed physical normalization, physical-resolution source scaling, and the particular inductive output-to-input hypotheses remain open. The canonical score is 40/100.

Human operator liukn-thp. OpenAI Codex derived the fermion polynomial change and complete tagged composition. A separate OpenAI Codex research agent derived the history gauge bound and the exact finite replays, and reviewed the charged polynomial substitution and its normalization.

## Exact finite replays

Run `python3 -I -B verify_history_fermion_polynomial.py` and `python3 -I -B verify_history_gauge_words.py` from this directory. The first checks all 1,536 ordered external coefficients across three polynomial degrees for reference and singular coisometric two-kernel histories with six internal Grassmann coordinates. The singular history has zero vacuum and a nonzero fully saturated original-source coefficient. The replay includes the exact charged shift and Berezin Jacobian. The second checks 5,576 centered coherent thin transports, 492 noncommuting thin faces and 4,428 exact swap plaquettes. These are finite checks of the indicated algebra and geometry.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[fermion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md#5-full-retained-fields-and-the-original-gaussian-contacts
[onecopy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/705cce231f082a0d9633839285ffb7b9cab2211a/n1/research/stage45_october_stationary_20261128/october_tagged_one_copy.md
[connected]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/extraction/one_copy_connected_logarithm.md
