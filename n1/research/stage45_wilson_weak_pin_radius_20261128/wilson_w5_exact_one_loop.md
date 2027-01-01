# One-loop formula for the actual normalized first W5 block

Use the original corner-root arithmetic W5 gauge kernel, its full coarse-link Haar denominator, the original Wilson action, original unit fermion pin, and the original fine and retained Grassmann source convention. Use a compatible finite torus and a real coarse center \(V_0\) in the fixed small intrinsic-curvature rectangle, with arbitrary allowed holonomies. The mass is in the small signed interval of the all-compact pinned gap. This note concerns the exact single step.

In the frozen fine forest chart about \(E(V_0)\), let \(u_\star(\zeta)\) be the analytic stationary coordinate for the full normalized dimensionless **gauge** action \(S_g(u;V^\zeta)\), including the Haar kernel denominator and with its exact flat constant extracted. Write \(S_\star^{(g)}(\zeta)=S_g(u_\star(\zeta);V^\zeta)\), \(H_\star^{(g)}(\zeta)=D_u^2S_g(u_\star(\zeta);V^\zeta)\), and \(U_\star(\zeta)=E(V_0)e^{iu_\star(\zeta)\cdot\sigma/2}\). Continue the fine Haar density \(J\) at the stationary point through its small analytic neighborhood. All scalar logarithms use their positive real-base branches, after extracting the constant charge orientation.

Let
\[
 \Psi(U,\omega;\chi,\eta)
 =\log f(U)+\tfrac12(\chi,\eta)^T K(U,\omega)(\chi,\eta)
\]
be the exact bare pinned fine Majorana integral logarithm, up to its fixed pin and charge constants. Here \(K\) is the complete retained Schur quadratic, mixed term and original-source contact, and \(\omega\) consists of the original independent Haar forest frames acting on the original fine source map. This formula assumes the elementary universal original fine-coordinate sources or a source map with the same complete anchored/rooted radius budget. Root-frame insertions have no \(\omega\) dependence. The actual original source frames, if present, are retained.

There are \(a,c,g_0,r_\eta,C>0\) independent of the volume, holonomies and admissible base, such that for \(s=cg\), \(0<g\le g_0\), the exact W5 source functional satisfies
\[
 \begin{aligned}
 \log Z_{\rm W5}(V^\zeta;\chi,\eta)
 ={}&-\frac{S_\star^{(g)}(\zeta)}{g^2}
 +\log C_{\rm exact}(g)
 +d|\Lambda_c|\log(g\sqrt{2\pi})\\
 &+\log J(u_\star(\zeta))
     -\frac12\log\det H_\star^{(g)}(\zeta)\\
 &+\log\int \exp\bigl(\Psi(U_\star(\zeta),\omega;\chi,\eta)\bigr)
                                                   d\omega
 +{\cal E}_2(\zeta;\chi,\eta),\\
 &\hspace{40mm}\|{\cal E}_2\|_{a,s,2,r_\eta}\le Cg^2 .
 \end{aligned}                                                   \tag{1}
\]
The norm is the complete absolute coefficient norm with connected support weight \(e^{a|Y|}\), retained radius two and original-source radius \(r_\eta\). The constant \(C_{\rm exact}(g)\) is the exact volume-dependent product of extracted flat gauge normalization and field-independent fermion normalization factors, including any fixed orientation as specified above. Here \(d=732\). In (1), complete normalization at each marked \(V^\zeta\) means subtraction of the entire Grassmann-degree-zero value, including the same subtraction in the error. No unpinned physical partition enters (1).

## Scalar port to the exact original gauge kernel

Use the [global relative action][relative] and [intrinsic stationary matching][stationary] in the literal W5 chart. For each retained link, \(q\) is its original arithmetic quaternion average, \(a=|q|\), \(t=4\kappa/g^2\), and the full scalar price apart from its exact flat value is
\[
 4\kappa(a-v\cdot q)+g^2 h_g(a),\qquad
 h_g(a)=\log Z(ta)-ta-\log Z(t)+t .
\]
Near the common stationary fine chart, \(a\) has a fixed positive margin and the original exact Haar normalizer gives uniformly bounded derivatives of \(h_g(a)\) through order four. The multiplication by \(g^2\) is retained. On the real rough region \(a\) may reach zero. There \(|g^2h_g(a)|\le Cg^2\log(2+t)\) is uniformly bounded, and the classical price is bounded. The literal W5 action is a sum of fixed-range exact factors. In particular it satisfies the global hypotheses of the [pressure interpolation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/119-october-growing-depth-locality/n1/research/stage45_october_depth_growth_20261128/october_actual_gauge_pressure_matching.md) and [two-mark calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/119-october-growing-depth-locality/n1/research/stage45_october_depth_growth_20261128/october_actual_gauge_one_loop.md) as follows.

Put \(v_*=u_\star(0)\) and \(w=u-v_*\). Extend \(u\) edgewise by using the same \(u_e\) inside the principal domain and \(v_{*,e}\) outside it. Add a fixed positive multiple of the squared distance to this extension. The exact relative lower bound then holds globally in the extension variables, and the physical domain and factors are unchanged when the original Haar ratios are present. At fixed real \(V_0\), subtract the common constant and full stationary quadratic of each exact scalar factor. On a collar with all \(|w_e|\) sufficiently small use the uniform Hessian and cubic and fourth derivatives. In a remaining collar the compact factor and subtracted local Taylor polynomial are bounded by the corresponding power of \(\sum|w_e|\), since some \(|w_e|\) exceeds a fixed positive number. If coordinates have been extended, the difference of the raw and extended quadratic polynomials has the same bounds since that difference is supported outside a fixed margin. The complete linear sum is zero by stationarity. This gives the exact global quadratic and cubic bounds of (3) of the pressure proof, and uniform fourth remainder for the first interpolation derivative. All constants here are uniform in small \(g\). No derivative at \(q=0\) is used.

The frozen-chart terminal change of the exact W5 exponent depends on \(\zeta\) only via \(-4\kappa(v^\zeta-v)\cdot q\). The exact entropy denominator does not depend on \(\zeta\) when the fine field is fixed. Extract the exact static term at \(U(v_*)\), and the common local fine-linear term \(\ell(\zeta)[w]\) there. The remainder before division by \(g^2\) has the same \(C s\sum|w|^2\) bound as in the pressure proof, with \(C s\sum|w|^3\) after its exact marked Hessian term is removed. Here these bounds even follow by smooth finite paths for \(q\) on the full principal domain and the fixed-threshold extension. This separates the exact marked Hessian \(B_\zeta\) used in the two-mark calculation.

The real \(H=H_\star^{(g)}(0)\) is a positive uniformly gapped fixed-range matrix by the full relative action. Use a finite positive polynomial \(T\) in \(H\) for \(w=gT\phi\), using its actual spectral interval. All gauge, terminal and Haar factors are short after whitening. The finite quadratic whitening defect \(T^THT-I\) has the exponential error in polynomial degree and can be made arbitrarily small on a fixed good set with polynomially growing threshold. The actual supported inverse and \(u_\star(\zeta)\) follow from the intrinsic matching and the accepted normalized stationary theorem. They can be transferred into this frozen chart by analytic coordinate multiplication, since both charts parametrize the same original nonforest variables. In this chart the fixed real Hessian has summable row and column inverse bounds. The marked difference has the same supported analytic bounds needed in the one-loop calculation.

Interpolate the exact gauge Taylor remainders and actual Haar ratios as in the pressure proof. There are no tag factors or long gauge path remainders in this port. At every real \(\theta\) the unmarked extended exponent is a convex interpolation of two uniformly coercive quadratic bounds. The full local scalar factors, the exact marked terminal difference, the Haar hard constraints and the two derivative marks fit the same disjoint bad-collar estimate. The derivative markers multiply the unmarked real weight by a short polynomial of degree at most six in the scaled coordinates, and are bounded in absolute norm. The bad collars keep a fixed Gaussian reserve, as in the two-mark proof. In particular that proof gives the exact scalar at zero fermion insertions in (1), with all determinant and stationary terms evaluated for the **full** normalized gauge action. The determinant in (1) is in the frozen fine chart. At a smaller equivalent real chart the product of the Haar and Hessian factors is invariant under the coordinate Jacobian at the stationary point.

## Complete fine Majorana factors with original source frames

Use the exact all-compact pinned inverse and logarithm in [the accepted analytic atom construction][fermion]. For the original unit pin, the precise finite-range reference is \(D_W(U,m)+Q_U^\dagger Q_U\). Its uniform pinned accretivity on the stated mass interval and compact fine fields is the one of [the full compact body][body]. The exact lifted scalar \(f\) has fixed positive orientation, so its real logarithm is continued by the pinned accretive logarithm with the same constant extracted. The full source quadratic \(K\) is assembled from the two original pin copies, the same inverse, the charge matrix, original source map, and the direct retained contact. All source labels and actual finite forest supports are kept, as in [the guarded completed polynomial][sources]. At zero original source degree the sum \(\Psi^0(U;\chi)\) is independent of \(\omega\). The part \(\Psi^{>0\eta}\) contains every fine-source mixed and contact term and has complete rooted norm \(O(r_\eta)\) at retained radius two.

For this finite-range W5 precision, the atom envelopes can be taken summable after taking the supremum on each label, uniformly over the compact fields and the original orbit angles. To verify this stronger order of the bounds, take \(B=I-M/\lambda\) using its uniform complex gap and uniform norm, with fixed \(\lambda\) large enough that \(\|B\|\le q<1\). For fixed large \(n\), every complete block of \(B^n\) has uniform analytic amplitude at most \(q^n\), independent of its endpoint positions and its particular real center. Declare its whole finite-radius dependency box as its connected support. There are only polynomially many possible endpoints. A smaller fixed complete coefficient radius, chosen in this finite box, costs a common Cauchy factor less than two. Thus the sum of the individual sup envelopes along each row is \(O((1+n)^4 q^n)\) before support weights, and can be made arbitrarily small by choosing \(n\) first. Choosing a fixed positive support weight next preserves this smallness. Join actual \(B^n\) blocks and finite powers \(B^r\), \(0\le r<n\), at their matrix endpoints in the exact inverse and logarithm series. Rooting the trace or a long chain contributes at most the number of blocks times their fixed support-volume bound. This produces deterministic summable envelopes also after a rooted sum. Finite forest matrices, local contact terms and their derivatives only multiply fixed incidence constants. In particular the accepted connected labels \(Y\) may be chosen with a summable envelope \(\epsilon_Y\) and an exponential margin before evaluating any compact field or frame. For such atoms, uniformly on compact real \(U\) and original frames, the amplitude, first derivative along real link paths and second Taylor remainder can be bounded by
\[
 C\epsilon_Y,\qquad
 C\epsilon_Y\sum_{e\in Y}|w_e|,\qquad
 C\epsilon_Y\Big(\sum_{e\in Y}|w_e|\Big)^2 ,
\]
respectively, in the full Grassmann coefficient norm. Any support polynomial from the derivative is absorbed into the exponential reserve. To see the global real first derivative estimate, take the complete coefficient Taylor bound at each point of the compact link segment by the fixed auxiliary complex radius. Integrating the tagged derivative along the segment gives the formula. Apply it on the extended compact angles as well. When using the Taylor expansion at \(v_*\) with raw \(w\), the extension difference is covered by the second-power bound outside its fixed margin. For the stationary argument \(U_\star(\zeta)\) take the complete supported analytic substitution of the actual stationary displacement, with radius small enough to remain within the same auxiliary bounds. This gives summable connected atom norms, including their marked Taylor derivatives. These estimates concern the complete bare pinned Majorana/source polynomial, rather than the unpinned Pfaffian or an arbitrary inherited many-body fermion input.

Extract \(\Psi^0(U_\star(\zeta);\chi)\) and keep \(\Psi^{>0\eta}(U_\star(\zeta),\omega;\chi,\eta)\) under the independent original Haar frames as *stationary factors* at every interpolation value. Insert the entire remaining factor
\[
 \exp\{\theta[\Psi(\bar U,\omega)-\Psi(U_\star(\zeta),\omega)]\}.
                                                               \tag{2}
\]
At \(\theta=1\) the full original Majorana and source factors are exact. At zero the fine Gaussian and stationary orbit integral factor independently. To assign actual supports in (2), split its difference into
\[
 [\Psi(\bar U,\omega)-\Psi(U(v_*),\omega)]
 -[\Psi(U_\star(\zeta),\omega)-\Psi(U(v_*),\omega)] .
\]
The second term is independent of \(\phi\), with complete marked rooted norm \(O(s)\). Its derivative markers divided by \(g\) have norm \(O(c)\), and both are bounded weak factors. The stationary orbit baseline factors have small rooted norms by choosing \(r_\eta\) small. The first difference has unmarked compact sup bound \(C\epsilon_Y\), sharper \(C g\,\epsilon_Y\sum_{x\in Y}|\phi_x|\), and therefore second-derivative marker growth at most quadratic in the latter sum. Finite whitening neighborhoods and support polynomial costs fit the norm margin.

No square-root summability of the fermion atom envelope is required here. Use the two derivative marks in the commuting auxiliary algebra modulo \(t_*^3\), with coefficient norm at radius \(\tau\). Every nonzero coefficient in the connected component product has at most two positive marked occurrences. The unmarked long Majorana Mayer increments are bounded by \(C\epsilon_Y\) from the compact sup bound and have a small tail after the fixed length cutoff. A selected positive marked long increment costs
\(C\tau\epsilon_Y(1+\sum_{x\in Y}|\phi_x|)\), or
\(C\tau^2\epsilon_Y^2(1+\sum_{x\in Y}|\phi_x|)^2\).
In a single connected product at most two powers of such sums occur. Use
\[
 1+\sum_{x\in Y}|\phi_x|
    \le C_\lambda(1+|Y|)\,
                   e^{\lambda\sum_{x\in Y}|\phi_x|^2}
\]
for a fixed small Gaussian reserve \(\lambda>0\). At most \(2\lambda\) is spent anywhere, since no product of higher positive mark degree enters. The support polynomial is absorbed by the original exponential margin. Treat a positive marked short Majorana factor in a bad collar by the same reserve. There are at most two such occurrences, giving at most a quadratic polynomial in collar size when assigning their labels. The unmarked short Majorana factors touching the bad set cost at most \(e^{C|\Gamma_B|}\) on that collar and contribute \(O(g)\) on all-good supports. They do not alter the positive real gauge exponent used for the collar estimate. For original good-site and bad-block measures, all amplitudes and polynomial estimates are taken in complete absolute Grassmann coefficient norm before integration. Thus the exact one-copy factor expansion closes in the truncated mark algebra. Its ordinary two connected regroupings use the same weak rooted budgets for the unmarked activities and sufficiently small marks at fixed \(\tau,r_\eta,c\). The uniform degree-two logarithmic derivative bounds follow as in the scalar proof. This argument is insensitive to zeros of any individual coefficients or to signs of Grassmann contractions.

At \(\theta=0\) the gauge and Haar first derivatives are unchanged, because the independent stationary orbit factor cancels from their normalized expectation. For each atom of (2) use the normalized Gaussian marginal argument of the two-mark proof, with complex linear mean \(m=-H^{-1}\ell\), covariance \(g^2H^{-1}\) in \(w\), and actual stationary movement \(w_\star=m+O(s^2)\). The Gaussian expectation of its first derivative has first-order term
\(D\Psi_Y(U(v_*))[m-w_\star]\) and uniformly supported \(O(g^2)\) remainder, including its original \(\omega\) dependence. In detail the compact second-order remainder in \(\bar U\) is bounded by the all-compact envelope times \(g^2(\sum|\phi|)^2\). Its expectation has the weighted bound with every new coarse mark in a real support, by the marginal tilt and rooted attachment argument. The stationary Taylor remainder costs \(O(s^2)\) with the same support budget. The difference \(m-w_\star=O(s^2)\) uses the genuine supported inverse.

Finally take the normalized original frame expectation of this remainder. The \(\omega\)-independent scalar and pure retained baseline factor has already been extracted. For the remaining small positive-original-source stationary potential, the orbit variables are independent Haar variables before its bounded weak factors are expanded. Insert a single commuting marker multiplying the uniformly bounded rooted family of remainders divided by \(g^2\). The bounded one-copy expansion in this marker, at sufficiently small fixed radius, gives a rooted logarithmic derivative of size \(O(1)\), and hence \(O(g^2)\) for the original remainder. This reproduces exactly the normalized orbit expectation even with fixed Grassmann generators. The marker insertion does not approximate the stationary source polynomial by its Haar average in the exponent. Combining with the scalar two-mark calculation gives (1), with the actual logarithm of the stationary orbit integral and its complete source contacts.

## Scope of the compensation

The [intrinsic W5 matching][stationary] bounds the classical term against the positive reference \(S_1^+\). On \(\delta+\rho\le A g\), after subtracting the exact local chart constant the classical compensated difference divided by \(g^2\) is \(O_A(g)\). Formula (1) supplies the actual full analytic one-loop, including the original microscopic contact terms, plus the \(O(g^2)\) rooted error after subtracting those explicit terms. The exact global next-input sharp energy comparison and inherited interacting source control are separate from the single-block estimate.

[relative]: wilson_w5_full_relative_action.md
[stationary]: wilson_w5_intrinsic_classical_match.md
[body]: wilson_full_compact_pinned_body.md
[fermion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/sources/finite_support_inverse_logarithm.md
[sources]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md
