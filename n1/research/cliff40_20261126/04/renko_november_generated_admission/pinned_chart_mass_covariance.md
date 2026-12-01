# A connected mass bound for the original tagged, pinned Wilson–Majorana posterior

Issue #138, cliff40-04, C15, PR #274, Wilson–Majorana, input **c314346715d8feaee109cced66676fe5bbecacf8**. Issue workstream owner Renko6626. OpenAI Codex research and internal AI checks. All constants here belong to the actual first bare elementary L=3, W=0, real V=I stage. Fix the original patch, kernel choices (including both positive branch cutoffs), p>0, the original compatible cell forest and nonwrapping collar geometry. Use every eligible period, the temporal antiperiodic fermion signs, and every real |m|≤γ=1/108, within any tighter incoming physical admission. The mass can depend on β or the period. N_c is the number of coarse cells and N_f=81 N_c. Use coarse torus nearest-neighbour distance d and its diameter D. The constants below are uniform in the period, forest shape within each fixed-size cell, and mass. A stage with varying branch cutoffs needs its own constants.

## 1. Result

Write \(R=(D_W(m)+Q^TQ)^{-1}\), \(q_y=\operatorname{Tr}(P_yR)/2\) for the actual twelve-component physical mass insertion. Let \(F_{y,n}=\operatorname{Tr}(P_yR_n)/2\) denote the local polynomial specified in the assignment, and set \(F_{y,\infty}=q_y\). In the completely normalized original conditional law, uniformly for **all** \(n,n'\in\mathbb N\cup\{\infty\}\),
\[
 |\operatorname{Cov}_{\nu_I}(F_{y,n},F_{z,n'})|
 \le {C\over\beta^2} e^{-s d(X_y,X_z)}
       +864\gamma^{-2}\epsilon,\qquad
 \epsilon\le\min\{1,\,N_c e^{-b_{\rm bad}\beta},\,e^{N_f A_\beta-\beta c/2}\}.
                                                                        \tag{1}
\]
This includes exactly \(n=n'=\max(0,\lfloor r/4\rfloor-1)\) where \(r=d_\infty(X_y,X_z)\) is the original periodic max distance; the displayed decay uses the larger nearest-neighbour distance \(d\). We use the polynomials themselves under the physical law and do not need the telescoping covariance comparison. The covariance is bilinear. Here \(0<s\le s_0\) from (7), \(A_\beta=6\log(10/\gamma)+K_{\rm pin}+4\log24+6\log\beta\), \(c\) is given in §6, and \(b_{\rm bad}>0\) is given by the explicit shell estimate in the companion proof at the cube threshold in §6. Take \(\beta\) above the fixed thresholds of both proofs. In particular
\[
 \log N_c+2\log\beta+sD\le b_{\rm bad}\beta                              \tag{2}
\]
gives an actual \(C'\beta^{-2}e^{-s d}\) estimate across the full torus after complete gauge and tag integration. It holds eventually on all eligible tori with \(D=o(\beta)\), since \(N_c\le(2D+1)^4\), and permits sides proportional to \(\beta\) with sufficiently small stage-dependent proportionality. It includes legal fixed-stage W5 periods of side of order \((\log\beta)^2\), with \(B=\lceil(\log\hat\beta)^2\rceil,\ \hat\beta\asymp\beta\), subject to the original divisor, thermal, patch and collar margins. Compatible multiples above the required lower bound give such periods.

**Volume-unrestricted extension.** The [localized proof](localized_pinned_mass_covariance.md) removes the condition on total volume for pairs with \(d(X_y,X_z)\le b_{\rm bad}\beta/(2s)\). For all such pairs it proves \(C_s\beta^{-2}e^{-s d(X_y,X_z)}\) on every eligible finite torus, at all polynomial degrees including infinity. It compares both single moments and their product to one common restricted interior law, varying the actual exterior only after the exterior-only guarded factors have canceled. This also pays the rooted sum of **all pairs in this distance range** for \(\kappa/B+\mu<s\). Beyond this range (1) and the whole-volume alternatives below still apply at their stated prices.

For the physical source-hull norm of weighted_root_hull_note.md (20), retain the original \(B,\kappa,\mu,\tau_y\). If \(\lambda=\kappa/B+\mu<s\), (2) pays the entire mass covariance hull at \(O(\beta^{-2})\), including path-interior roots. Direct summation also gives the sufficient condition \(3\log N_c+2\log\beta+\lambda D\le b_{\rm bad}\beta\) in place of (2). The original exchange term then gives the full relative physical mass Hessian at \(O(\beta^{-1})\) by the local alarm moment estimate and the prior exchange proof. The separated-polynomial covariance has its own \(O(\beta^{-2})\) bound for the same prices. Constants along a calendar retain the actual \(\tau_*^2e^{2\kappa}\) and the slack \(s-\lambda>0\). The gauge exponent \(s_0\) can be much smaller than the compact fermion Combes–Thomas exponent. No source price is adjusted to satisfy this test.

The research checkout remained at the requested commit. During the read-only scope check, the previously internal polynomial definition was also available at later PR head f3f00d5f6483599d6215e0e5df55d2430437f9a4. Only its identity (6) is used as a cross-check of which finite polynomial is at issue. [Polynomial definition and original read set, lines 100–125](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f00d5f6483599d6215e0e5df55d2430437f9a4/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_mass_covariance_reduction.md#L100-L125).

## 2. Original law, sources and cylinder geometry

At fixed real target the probability law, in the root-fixed intrablock tree slice, has unnormalized numerator
\[
 dH(U)\sum_k f_m(U)\,{\cal L}(U,k)\exp[-\beta S(U,k)],\qquad
 S=S_W+p\sum_b{\rm price}(P_b(U,k)^{-1}),\quad
 f_m=L^{-6N_c}\operatorname{Pf}(C_fM)/\operatorname{Pf}(C_f).             \tag{3}
\]
Here dH is product probability Haar on free links, \(M=D_W+Q^TQ\). The constant product of the original noise normalizers cancels in this normalized law. The unsliced law pushes to this law for the observables used here. The root-fixed orbit variables act by conjugation and leave each trace invariant. The denominator is the integral of (3), with exactly the same mass and all tags. Leaving the retained fermions unintegrated gives this strictly positive Pf multiplier by the bare compact gap and oriented homotopy. The source identity uses \(q_y\) with the original zero-shift denominator. Restoring the coarse Berezin/gauge integrations retains the original signed terminal denominator. The theorem is about this intermediate conditional physical coefficient.

At a given link write \(d_e=\|U_e^F-I\|_{\rm op}\) in the fundamental representation; plaquette and pin chords are also fundamental, with \(\mathrm{price}=d^2/2\). Let \(R_*=(J+4)L,\ D_0=(8R_*+1)^2,\ D_w=32R_*D_0(\max(2,\mathrm{alignCost})+1)\). Put \(A=(2L^4-1+L)D_0+D_w,\ C_{\rm pin}=L+4D_w,\ K_{\rm pin}=48+2p C_{\rm pin}^2/L^4\). For the cell containing the tail of e, the two-patch and forest-path bound gives \(d_e\le A\max_{\rm collar}d_f+\max_{\rm incident}d_b\) for every tag and configuration. For internal links the pin term can be dropped. The maxima are over full comparison rectangles and incident coarse pins. This uses the Wilson plaquettes and the true guarded predictor. For clarity, in a contractible lifted patch a coordinate tree compares each edge to identity by at most \(D_0\) face chords. Each anchored minimizing or fallback frame then differs from the straight route by the frame comparison. Minimizing the weighted connector price increases the worst connector chord by at most a factor two. Both intrablock tree hikes have length at most \(L^4-1\). This yields the stated all-tag bound even when a local chord is large.

A fine face belongs to at most \(C_P=6(2R_{\rm loc}+5)^4\) translated cell collars, \(R_{\rm loc}=(J+6)L+2\), using the source's bounding cube of complete face offsets. For each offset a coarse translation taking it to a given face is unique if it exists. An undirected pin belongs to at most two cell incident lists. Squaring, summing over at most \(4L^4\) positive free-link origins per cell, and using the actual action therefore gives
\[
 \sum_{e\ {\rm free}}d_e^2\le C_0 S,\qquad
 C_0=16L^4\max(A^2 C_P,2/p),\qquad g=1/C_0.                             \tag{4}
\]
This inequality eliminates all infinitesimal gauge zero directions left in these coordinates: Wilson faces and actual coarse pins together control every free link. The independent tree gauges have already been integrated and never supply a covariance estimate.

## 3. The good cube has a smooth uniformly convex leading action

Use fundamental coordinates \(U_e^F=\exp(i\,x_e\cdot\sigma)\). For \(h>0\) we use the Cartesian product \(Q_h=\{|x_{e,j}|<h\}\) inside the principal chart, with \(\sqrt3h<\pi/2\). Each factor is parametrized by the quaternion length; its Haar Jacobian is proportional to \((\sin |x_e|/|x_e|)^2\). All coordinates here are genuine free gauge links.

At the all-identity configuration, the guards usesMin and usesBest hold strictly by the fixed positive cutoffs. At identity the frame objective averaged over all point pairs and routes has the unique anchored minimizer \(h_x=I\): equality requires every pair to agree. Its Hessian at identity is the average of \(|v_x-v_y|^2\) over all point pairs, positive definite on \(v_{\rm center}=0\). The score is real analytic in the finitely many link and frame coordinates. The implicit function theorem gives a real analytic critical frame near identity. Compactness of the anchored frames implies every global minimizer for nearby inputs lies in its uniqueness neighborhood (otherwise take a sequence to identity). The finite set of route guards stays strict there. Thus the selected frame is this analytic frame, independently of its site tag. For a bond the unit quaternion minimizing the weighted connector price near identity is the normalized weighted sum of the connectors; the weights sum to one and the norm stays positive. Its strict guard persists. Both unused site and bond tags then have precisely their uniform original masses. On \(Q_h\) the *full* tag sum is exactly one and the energy is one analytic function \(S_{\rm good}(x)\). This conclusion uses all tags and only applies on that cube. All face, connector and frame functions have fixed finite stencils, with a common positive cube radius \(h_0\) and bounded derivatives up to order three there, uniformly in every allowed period. For a precise definition use any closed cube inside the intersection of the finitely many strict/analytic local patch neighborhoods just constructed; dyadic radii tending to zero suffice. No volume-dependent minimization enters this step.

Write \(H_S=S_{\rm good}''\). Expanding \(d_e^2=|x_e|^2+O(|x_e|^4)\) in (4) and using \(S(0)=0,\ S'(0)=0\) gives \(H_S(0)\ge2g I\). Define \(T_3\) by summing \(\sup|\partial_i\partial_j\partial_k s_\ell|\) over \(j,k,\ell\) for each index \(i\), taking the maximum over the finite local templates and root types. Here \(s_\ell\) runs over the original individual Wilson faces and coarse pin terms with their physical coefficient, and the sup is over their \(h_0\)-cubes. Include every incidence before periodic projection. Similarly let \(L_S\) majorize the maximum absolute Hessian row sum, computed from second derivatives of these templates. These are finite fixed-stage constants specified without assuming a random-field inequality. The bounds also hold for column sums by symmetry. For \(h=\min(h_0/2,\ g/(1+T_3))\) the Schur estimate gives \(\|H_S(x)-H_S(0)\|\le h T_3\) and hence \(H_S(x)\ge g I\) everywhere in the closed cube. Let \(r_0\ge1\) be a common upper bound for the d-diameter of every original template in coarse cells including all contributing free link origins. For example enlarge to \(8(J+7)+8\), or take the maximum diameter of the finitely enumerated complete cubes. Thus \((H_S)_{ij}=0\) if \(d(c_i,c_j)>r_0\).

## 4. Curvature of the actual normalized chart including the Pfaffian

The conditional good-cube density relative to Lebesgue is proportional to \(e^{-\Phi}\), where
\[
 \Phi=\beta S_{\rm good}-\log f_m-\sum_e\log J(x_e).
\]
All three terms are smooth up to the closed cube. Set \(T=(-\log f_m-\sum\log J)''\), \(u=1/\gamma\), \(\alpha=\log(1+\gamma/16)\). For any compact real field, including the cube and its exterior, \(\|R\|\le u\). For any cell sets E,F, conjugate M by the exponential of the distance to F. Only the eight Wilson shifts move, with total operator perturbation at most \(8(e^\alpha-1)=\gamma/2\). The Gram is intrablock. Hence
\[
 \|\Pi_E R\Pi_F\|\le2u e^{-\alpha d(E,F)}.                               \tag{5}
\]
Transposition or normality of R is unnecessary.

The derivative \(M_i\) is supported on both sides in the radius-one cell neighborhood \(E_i\) of the free-link origin. All its nonzero terms are Wilson hops of that edge or terms in the intrablock Gram of actual paths. \(M_{ij}=0\) for \(d(c_i,c_j)>2\). The local first and second derivatives have uniform operator bounds \(m_1,m_2\), obtained by taking sup norms of the finite physical stencils on the closed chart, summing their finite multiplicities. All \(E_i\) have rank at most \(k_*=9(12L^4)\). From the positive oriented Pf and the derivative of its squared determinant,
\[
 \partial_j\partial_i\log f_m
 =\tfrac12\operatorname{Tr}(R M_{ij}-R M_j R M_i).                        \tag{6}
\]
When \(M_{ij}\ne0\) its trace costs at most \(k_* u m_2\) (one may enlarge \(k_*\) to twice that value). The second trace costs at most \(k_* m_1^2(2u)^2 e^{-2\alpha[d(c_i,c_j)-2]_+}\) by (5) on both legs. The Haar Jacobian Hessian is bounded within each link. These majorants, including the factors 1/2, define a symmetric nonnegative envelope \(t_{ij}\). Put \(C_T=\sup_i\sum_j t_{ij}e^{\alpha d(c_i,c_j)}\) using the corresponding integer-lattice sum with at most \(12L^4\) real coordinates per cell. This gives a finite period-independent constant, including the finitely many terms at distance at most two. In particular \(\Phi''\ge(\beta g-C_T)I\).

Let \(W_i=\exp[s\,d(c_i,E)]\) for any nonempty cell set E. For
\[
 s_0=\min\{\alpha/2,\ r_0^{-1}\log(1+g/[8(1+L_S)])\},\qquad
 \beta_0=\max(1,8 C_T/g),                                                 \tag{7}
\]
and \(0<s\le s_0,\ \beta\ge\beta_0\),
\[
 \|W\Phi''W^{-1}-\Phi''\|\le \beta L_S(e^{sr_0}-1)+C_T
 \le\beta g/8+C_T .
\]
Indeed \(|W_i/W_j-1|\le e^{sd(c_i,c_j)}-1\) and both absolute Schur sums obey the bound. The real quadratic form of the conjugate is therefore at least \(\beta g/2\), uniformly on the cube. This proves the needed interacting coercivity and spatial rate; they are not assumed mixing inputs.

## 5. Connected covariance on the cube

Let \(\pi\propto e^{-\Phi}\) on the cube with reflecting faces. For smooth \(F,G\) the scalar Neumann equation \(Lu=F-E_\pi F,\ L=-\Delta+\nabla\Phi\cdot\nabla\) gives
\(\operatorname{Cov}_\pi(F,G)=E_\pi[\nabla u\cdot\nabla G]\). In phase-space indices, \(v=\nabla u\) solves the vector weak equation with matrix term \(\Phi''v\). The component \(v_i\) has zero trace on the two faces normal to i. On all other faces its natural boundary condition is Neumann.

Here is a justification on this rectangle, including corners. At each finite volume the density is smooth and bounded above and below by positive constants on the closed cube. The ordinary cube Poincaré inequality and the scalar variational problem give a mean-zero solution. Testing with a smooth test divided by the positive density gives the ordinary Neumann Poisson equation with \(L^2\) right side \(F-EF-\nabla\Phi\cdot\nabla u\). Expanding in the product cosine basis gives \(H^2\) convergence of its cosine truncations \(u_N\) (the squared Laplacian eigenvalues control all second derivatives). For a vector test with component \(w_i=0\) on its i-normal faces, integrate the commuted equation for smooth \(u_N\) against \(w\). On a j-normal face with \(j\ne i\), \(\partial_j\partial_i u_N=0\) by tangential differentiation. On an i-normal face \(w_i=0\). Moving the derivative from \(Lu_N\) to the test uses \(w\cdot n=0\). The limiting identity follows by \(H^2\) convergence, \(Lu_N\to F-EF\) in \(L^2\) and the weak first-derivative identity for F. Thus in the weak vector equation the test \(w=W^2v\) is admissible. Its derivative term is nonnegative and its Hessian form has lower bound \((\beta g/2)\|Wv\|_{L^2(\pi)}^2\) by (7). Cauchy–Schwarz gives
\[
 |\operatorname{Cov}_\pi(F,G)|
 \le {2\over\beta g}\|W\nabla F\|_{L^2(\pi)}
                          \|W^{-1}\nabla G\|_{L^2(\pi)}.                   \tag{8}
\]
For complex observables use the sesquilinear energy test for \(u\) and take absolute values in the final bilinear pairing. The auxiliary Neumann operator proves an integral inequality for the restricted physical measure. No Markov dynamics of the original gauge field is postulated.

The following derivative calculation is needed for the covariance gain. It applies to the full inverse and uniformly to every requested polynomial, including when its degree grows with the pair distance. Put \(\eta=\gamma/100,\ T=I-\eta M,\ q=1-\gamma^2/200,\ b=\log(1+(1-q)/(16\eta))\), and \(q_b=(1+q)/2<1\). The real compact gap \(\operatorname{Re}M\ge\gamma I,\ \|M\|\le10\) gives \(\|T\|\le q\). Under the same distance conjugation as (5), the perturbation of T is at most \(8\eta(e^b-1)\). Hence \(\|\Pi_E T^j\Pi_F\|\le q_b^j e^{-b d(E,F)}\) for arbitrary sets and \(j\ge0\). This is used to price the derivatives of \(R_n=\eta\sum_{j=0}^n T^j\). At \(n=\infty\) it gives the true inverse. In particular \(\|F_{y,n}\|_\infty\le6\eta/(1-q)=12u\) on all compact fields.

For clarity let \(d_i=d(X_y,c_i),\ d_{ij}=d(c_i,c_j)\). Differentiating once inserts \(-\eta M_i\) between two powers; twice gives the two orderings of \(M_i,M_j\) between three powers and one insertion of \(M_{ij}\). Each term is an ordered matrix product. Summing nonnegative bounds permits extending the sums of the two or three power indices independently to infinity, at the respective costs \((1-q_b)^{-2},(1-q_b)^{-3}\). The endpoints have rank twelve and each intermediate cell support extends by at most one. For all \(n\), this gives
\[
 \begin{split}
 |\partial_i F_{y,n}| &\le B_1 e^{-2b d_i},\\
 |\partial_{ij} F_{y,n}| &\le
 B_2\left(e^{-b(d_i+d_{ij}+d_j)}
           +{\bf1}_{d_{ij}\le2}e^{-2b d_i}\right),                       \tag{9}\\
 B_1&=6e^{2b}\eta^2m_1(1-q_b)^{-2},\\
 B_2&=12e^{4b}\eta^3m_1^2(1-q_b)^{-3}
        +6e^{2b}\eta^2m_2(1-q_b)^{-2}.
 \end{split}
\]
These estimates involve the true within-cell Gram and the AP Wilson hops. For example, each of the three propagating factors in the first Hessian term goes between \(y,E_i,E_j,y\). The total loss compared to the center perimeter is at most four in cell distance. The \(M_{ij}\) term has both matrix legs in \(E_i\). Norm convergence of both differentiated series justifies the same argument at infinity.

Let \(K_2^2\) be the sum over i,j of the square of the right side of (9)'s Hessian bound times \(e^{2s_0d_i}\), using an infinite-lattice shell majorant uniform in y and the period. It is finite: \(P=d_i+d_{ij}+d_j\ge2d_i\), \(P\ge d_i+d_j\), so \(e^{s_0 d_i-bP}\le e^{-(b-s_0/2)(d_i+d_j)}\). For the contact term j is within two of i. Each cell has at most \(12L^4\) real coordinates, and \(s_0\le\alpha/2<2b\). Summation of the two radial integer-lattice majorants bounds the torus summation including wrapping.

A *single common* colour rotation by angle \(\pi\) around a quaternion axis changes the signs of the other two coordinates at every free link. The cube, its Lebesgue measure, the complete physical density and each \(F_{y,n}\) are invariant. Choose the axis to flip the coordinate i. Differentiation gives \(E_\pi\partial_iF_{y,n}=0\). No separate local gauge rotations are integrated. Use (8) at \(W=I\) with \(\partial_iF_{y,n}\) and its conjugate. It bounds its squared norm by \(2(\beta g)^{-1}\sum_j E_\pi|\partial_{ij}F_{y,n}|^2\). Consequently
\[
 \|W_y\nabla F_{y,n}\|_{L^2(\pi)}^2\le 2K_2^2/(\beta g),
 \qquad W_{y,i}=e^{s d(X_y,c_i)}.
\]
Since \(W_{y,i}^{-1}\le e^{-s d(X_y,X_z)}W_{z,i}\), applying (8) once more gives \(4K_2^2 e^{-s d(X_y,X_z)}/(\beta^2g^2)\) on the cube. The two singlet gradients account for the additional inverse power of β. The derivative bound is uniform in the truncation order even when the size of a read set grows.

## 6. Return to the full gauge law

The original same-mass partition ratio gives
\[
 E_{\nu_I} e^{\beta S/2}= Z^*(\beta/2)/Z^*(\beta)\le e^{N_f A_\beta}.
                                                                            \tag{10}
\]
Both \(Z^*\) use exactly the same mass, Pfaffian, patch, penalty and complete likelihood. To see the bound, use in the unsliced original integral the product of Haar balls of angle \(\beta^{-1/2}\) at identity. Each has probability at least \((\beta^{-3/2}/24)\). On the ball every face has chord at most \(4/\sqrt\beta\), and the all-tag predictor comparison yields pin chord at most \(C_{\rm pin}/\sqrt\beta\). Thus \(\beta S\le N_f K_{\rm pin}\). Sum *all* tag masses to one. The bare compact bound \(L^{-6N_c}\gamma^{6N_f}\le f_m\le L^{-6N_c}10^{6N_f}\) on the lower and upper partition integrals gives (10). In particular (10) handles hard guards on the complement with their true weights.

Outside \(Q_h\) at least one principal link coordinate has magnitude at least h in some component, hence its chord is at least \(d_h=2\sin(h/2)\); the principal cut point has Haar measure zero. Equation (4) gives \(S\ge c=d_h^2/C_0\). Thus \(\epsilon=\nu_I(Q_h^c)\le\min(1,e^{N_f A_\beta-\beta c/2})\). For any bounded pair, the normalized full covariance differs from its value in the conditional good chart by at most \(6\epsilon\|F\|_\infty\|G\|_\infty\). This follows by writing \(\nu=(1-\epsilon)\pi+\epsilon\nu_{\rm bad}\) both in the product moment and in each first moment. It retains the change of both means. For the general pair, the \(12u\) compact bound costs \(864u^2\epsilon\); for two exact inverse traces it costs \(216u^2\epsilon\).

The companion posterior_mass_alarm_shell.md (7), (9) bounds simultaneous fundamental link alarms on arbitrary eligible periods. Let \(K_0,K_1\) be its explicit constants. For \(X_x\), the sum of squared fundamental chords of free links based in x, the single-cell version gives \(\nu_I\{X_x\ge t\}\le e^{-\beta t/(2K_1)}\) when \(\beta t\ge2K_0\). A cube failure implies \(X_x\ge d_h^2\) for some x. Thus for \(\beta\ge2K_0/d_h^2\) choose \(b_{\rm bad}=d_h^2/(2K_1)\) and use the union bound. This proves the other tail in (1), with \(C=4K_2^2/g^2\).

For any other bounded smooth local observables with complete free-link reads in sets \(E_1,E_2\), (8) gives the direct full-law inequality
\[
 |\operatorname{Cov}_{\nu_I}(F,G)|\le
 {2 e^{-s d(E_1,E_2)}\over\beta g}
 \|\nabla F\|_{L^2(\pi)}\|\nabla G\|_{L^2(\pi)}
 +6\epsilon\|F\|_\infty\|G\|_\infty .                                   \tag{11}
\]
The stronger centered mass estimate uses (9), not a supposition that disjointness buys a gap comparable to the centers' distance.

## 7. Paying all roots and checking scope

For any chosen shortest paths of the prior note, the price is at most \(e^{2\kappa}e^{\lambda d}\), and a hit anchor o satisfies \(d(X,o)\le d(X,Y)\). For \(t=(s-\lambda)/2>0\) the remaining double sum is bounded by \(V_t^2\) where \(V_t=[(1+e^{-t})/(1-e^{-t})]^4\): retain one \(e^{-t d(X,o)}\) and one \(e^{-t d(X,Y)}\). Counting all fine sites per endpoint, (1) and (2) give for the exact covariance, and also for the pair-dependent physical polynomials,
\[
 {\cal H}(C_{\rm mass})\le
 \tau_*^2 L^8 e^{2\kappa} V_t^2[\,4K_2^2/g^2+864u^2\,]/\beta^2.            \tag{12}
\]
The overcount permits diagonal marks; the Taylor factorial on repeated physical marks only decreases the price. One can also sum the bad term directly. Its entire anchored contribution is at most \(\tau_*^2 L^8 e^{2\kappa}864u^2 N_c^3 e^{\lambda D-b_{\rm bad}\beta}\), since there are at most \(L^8N_c^2\) ordered pairs. This proves the alternate domain in §1, including prices with small or vanishing \(\lambda\).

For the exchange part of the original physical mass Hessian, weighted_root_hull_note.md (17)–(22) bounds the entire source hull by a constant times \(\sigma^2=\sup_X E_{\nu_I}\epsilon_X^2\) for \(\lambda<a<\alpha\). The sharper energy estimate below buys \(\sigma^2=O(1/\beta)\) on **all** eligible periods. The cost of the relative mass Hessian on the stated domains is therefore \(O(1/\beta)\), including contact terms, the unchanged factorial and the original weights.

Here is an independent all-volume first-moment proof. Work in the genuine forest slice with \(m_f=4N_f-(N_f-N_c)=3N_f+N_c\) free positive links. By (4) and summing the true likelihoods, \(Z^*(\beta/2)\le f_{\max}(G\beta^{-3/2})^{m_f}\). Indeed single-link polar integration of \(\exp[-\beta d^2/(2C_0)]\) gives this bound with \(G=\pi^{5/2}C_0^{3/2}/2^{5/2}\): use \(\sin\theta\le\theta,\ d=2\sin(\theta/2)\ge2\theta/\pi\), then extend the Gaussian integral to infinity. The lower ball argument in §6 can instead be taken in the same free variables, with all trunks equal to identity. It gives \(Z^*(\beta)\ge f_{\min}e^{-N_fK_{\rm pin}}(\beta^{-3/2}/24)^{m_f}\). The powers of \(\beta\) cancel and
\[
 \log E_{\nu_I}e^{\beta S/2}\le N_f A_{\rm slice},\quad
 A_{\rm slice}=6\log(10/\gamma)+K_{\rm pin}+4\log\max(1,24G).
\]
In particular one may use \(A_{\rm slice}\) in (1) instead of \(A_\beta\). Jensen gives \(ES/N_f\le2A_{\rm slice}/\beta\). The original unsliced law at \(V=I\) is invariant under translations by whole coarse cells, with signed thermal fermion translations and the actual tag permutation. Each fine face and each positive coarse pin is in an orbit of \(N_c\) nonnegative action terms. Thus each expected squared face chord is at most \(2 ES/N_c\) and each pin chord squared at most \(2 ES/(pN_c)\). Use the all-tag local path bound before squaring, the fixed number of face and pin reads per collar, and \(\|\mathrm{Ad}(U)-I\|\le2d(U,I)\). This proves the claimed RMS bound even for a nontranslation-invariant choice of intrablock forest.

At fixed cost \(\lambda\) the price condition and the rare-event volume condition are independent. For fixed positive \(\mu\), (2) is consistent with the W5 legal lower period bound, although \(\mu\) may exceed the proven \(s_0\). Sending the volume to infinity at fixed β exhausts the price for a bad cell anywhere. The localized argument pays the every-volume rooted estimate up to \(b_{\rm bad}\beta/(2s)\); the joint alarm estimate itself has no distance or volume cutoff. Uniform connected decay over all separations at fixed β, all-depth C15, complex supported jets and control of the terminal signed physical denominator remain open.

There is also a concrete obstruction to a worst-exterior alarm proof. On the original unsliced physical torus take two distinct oriented fine plaquettes beginning with the same positive link u and having disjoint three-link returns A and B. Two different transverse directions work on the legal periods. There is an open Haar-positive exterior with \(d(A,B)>2d_*\) for any \(0<d_*<1\), by setting one of the distinct remaining links near \(-I\) and the others near I. For every u, \(d(uA,I)+d(uB,I)\ge d(A,B)\). Conditional on such an exterior the probability that at least one of these two **gauge-invariant Wilson plaquettes** is bad is exactly one. The open exterior has positive physical marginal probability at every finite β, since the Pf and noise are positive and the likelihood sums to one for each fine field. The same construction works in the slice for a crossing u by moving the parallel free crossing in one transverse plaquette; choose transverse offsets within its cell face. This witness refutes uniform good probability for this particular conditional block. It does not force large unconditional mass correlations.

## Sources and verification

* [Original patch and tags, October 3456e5e, Patch.lean L28–54 and L99–185](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L99-L185) and [Block.lean L30–72](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L30-L72) give the exact frames, path routes, site/bond weights, real prediction and normalized noise. The quadratic minimizer and cube derivative argument in §3 are proved here.
* [#208, 3cae3ae, coarse_lift_reference.md L21–46](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/coarse_lift_reference.md#L21-L46) supplies the fundamental all-tag comparison. [actual_local_rms_bridge.md L147–149 and L177–216](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L177-L216) supplies the true normalization and collar estimates.
* [W5 compact bare input, a901387, L14–45, L94–115](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L14-L45), [canonical joint law and mass marks at the input head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md), and [weighted_root_hull_note.md, (14)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/weighted_root_hull_note.md#L146-L226).
* [November QCD, revision 53f81ca, Token.lean L31–35 and L47–76](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L76). The Crop definition requires support, complex differentiability and covariance of actual labels. The joined proof unions both supports and uses unitarity at the intermediate endpoint. Pack sums the resulting prices. The result here pays physical mass partners at fixed real target; that additional donor contract has not been imported.

The companion Python program and Lean file certify the finite checks listed in REPLAY_pinned_covariance.txt. The analytic compact group, elliptic and normalized-measure arguments above are the human-readable proof. No external referee or complete Lean formalization is claimed.
