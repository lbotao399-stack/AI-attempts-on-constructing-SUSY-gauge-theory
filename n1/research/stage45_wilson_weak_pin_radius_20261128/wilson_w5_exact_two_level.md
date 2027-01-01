# Exact two-level arithmetic W5 forest through the generated first output

Apply twice the [original normalized arithmetic W5 gauge kernel][kernel] and its original unit normalized Majorana kernel. Use the bare Wilson–Majorana initial input on a compatible fine torus, with the original antiperiodic fermion time seam. Use a common coupling \(g\) and the actual stiffness \(\kappa=1\) at both gauge levels. The same estimates hold for a fixed bounded ratio of two couplings after inserting that ratio in the second dimensionless energy. Fix the terminal real retained field \(V_2\) in a uniform small intrinsic-curvature rectangle, with arbitrary allowed holonomies. There is a fixed signed mass interval \(|m|\le m_2\) and \(g_2,c,r_\eta,a,C>0\), independent of volume and holonomies, such that:

- The exact two-level source functional is nonzero at scalar degree on the terminal Pauli disc of complete radius \(c g\). After retaining all explicit constants below, its logarithm has complete absolute connected coefficient norm bounded by \(C\) at retained Grassmann radius two and original fine source radius \(r_\eta\).
- This is the exact block of the generated first output, with its source-free term, all its fermion degrees and original source contacts, including intermediate gauge histories anywhere in the compact cycle. Every rough fine and intermediate Majorana history enters polynomially. The proof uses no inverse of the actual rough joint precision.
- The primary norm is a fixed-real-center connected Taylor norm. For any fixed \(A<\infty\), on the terminal cone \(\delta(V_2)\le Ag\) the local center choice at the end gives the stronger genuine real-background support bound at a possibly smaller positive exponent and radii.

This theorem concerns two successive blocks of the bare input. It does not admit a general inherited interacting input or give a common source radius for arbitrary iteration.

## 1. Exact Fubini and the two distinct coisometries

Write the original gauge and Majorana kernels at levels \(j=0,1\) as \(K_j^{\rm g}\) and \(K_j^{\rm f}\), with gauge fields \(U_0,U_1,U_2=V_2\) and Majorana coordinates \(\psi_0,\psi_1,\psi_2=\chi\). The exact Majorana link of the history is
\[
 K_j^{\rm f}=3^{-6V_{j+1}}
 \exp\!\left[
 -\frac32\big(\psi_{j+1}-Q_j(U_j)\psi_j/\sqrt3\big)^T
 C_{j+1}\big(\psi_{j+1}-Q_j(U_j)\psi_j/\sqrt3\big)
 \right].
\]
Here \(V_j\) counts sites on lattice \(j\) and \(C_j\) denotes the stipulated site-diagonal charge matrix. The two operators \(Q_0:\mathcal H_0\to\mathcal H_1\) and \(Q_1:\mathcal H_1\to\mathcal H_2\) are the original full \(1/9\) block sums on their respective gauge graphs. Each is a coisometry, \(Q_jQ_j^\dagger=I_{\mathcal H_{j+1}}\), independently of the other gauge field, and each intertwines the fixed charge pairings. Thus \(Q_1Q_0\) is a coisometry, but no uniform lower bound for the corresponding actual rough two-level pin is inferred from this observation.

Let \(\rho_1(U_1,\psi_1,\eta)\) be the exact complete first step with original universal fine sources \(\eta\), including the original orientation. The two-level output is exactly
\[
 \rho_2(V_2,\chi,\eta)=
 \int dU_1\,d\psi_1\,
       K_1^{\rm g}(V_2\mid U_1)K_1^{\rm f}(\chi\mid\psi_1,U_1)
                                  \rho_1(U_1,\psi_1,\eta).     \tag{1}
\]
Substituting the defining full integral for \(\rho_1\) gives the integral over both complete gauge fields and both complete internal Majoranas. Berezin integration is finite coefficientwise linear evaluation, using the fixed joint ordering of the two internal field sets. Their complete dimensions are even. Each coefficient is a continuous bounded compact-gauge integrand, with strictly positive Haar denominators even at zero arithmetic average. Thus ordinary Fubini applies to every coefficient and gives exactly (1). No logarithm, pointwise ratio, pin sign assumption or truncation for \(\rho_1\) is invoked in this identity.

Fix the original layer-one forest inside each terminal cell, and lift its nonroot rotations to layer-zero roots. Then fix the layer-zero forest with those root frames unchanged. This is the triangular form of ordinary tree Haar disintegration. The two original sets of remaining orbit rotations are independent Haar variables. A lower forest rotation fixes its higher roots, and the lift of an upper rotation can be chosen constant on each lower cell, preserving the lower forest identity links. The retained frame is still the given frame at the terminal roots. All accompanying Berezin rotations preserve their fixed measure, since each adjoint color rotation has determinant one in every spin coordinate. The original normalized gauge kernels and first bare scalar are invariant under these changes with the respective root action. For original fine sources keep both levels of endpoint frame rotations explicitly. Their supports stay within fixed terminal cell neighborhoods. In these forest gauges the two \(Q_j\) are exactly the corresponding ordinary color-identity averages on their separate lattices, with no seam inside their cells. This statement does not identify any fluctuating \(U_0\) transport along higher root connectors with \(U_1\).

Use independent principal nonforest coordinates
\[
 U_1=E(V_2)e^{iu_1\cdot\sigma/2},\qquad
 U_0=E(U_1)e^{iu_0\cdot\sigma/2}.                            \tag{2}
\]
The conditional group multiplication in the second change preserves product Haar for every fixed \(U_1\). Thus (2) still has independent principal Haar angle factors, with the exact product forest multiplicity. There are \(244(V_1+V_2)\) such gauge links and \(d_2=732(V_1+V_2)\) real coordinates.

## 2. Relative geometry for the full two-level compact gauge action

Let \(F_i\) denote the collection of fundamental plaquette chords \(U_{i,p}-I\), \(T_i(e)\) the original thin root connector over a retained edge of step \(i\), and \(q_i(e)\) the complete arithmetic quaternion average. Write \(a_i=|q_i|\). On a bond use the vector defect
\[
 X_i=\sqrt{a_i}(U_{i+1,e}-q_i/a_i),\qquad X_i=0\text{ if }a_i=0 .
\]
It stays bounded and satisfies \(\|X_i\|^2=2(a_i-U_{i+1,e}\cdot q_i)\) on the full compact cycle. The exact real dimensionless action apart from its extracted common flat normalization is
\[
 G_g=S_W(U_0)+4\kappa\sum_{i=0,1}\sum_e (a_i-U_{i+1,e}\cdot q_i)
           +g^2\sum_{i=0,1}\sum_e h_g(a_i),
\quad
 h_g(a)=\log Z(4\kappa a/g^2)-4\kappa a/g^2
                 -\log Z(4\kappa/g^2)+4\kappa/g^2 .
                                                               \tag{3}
\]
The whole positive real gauge weight is used here, with its two original entropy denominators.

Compare two joint configurations \(u\) and \(v\), the latter near the nested staircase \(u=0\), and put \(w=u-v\) and \(D=\delta(V_2)+\|v\|_\infty\). A superscript star denotes the \(v\) configuration. The baseline fine faces at both levels and the two defects \(X_i^*\) are all \(O(D)\). They have this bound at the nested staircase by the exact paths, and retain it by local Lipschitz bounds. The link changes satisfy on every physical compact principal domain
\[
 \|\Delta U_1\|_2\le C\|w_1\|_2,\qquad
 \|\Delta U_0\|_2\le C(\|w_0\|_2+\|w_1\|_2),
\]
by the literal staircase geometry and the unitary angle bound. The same bounds hold with sums over local collars, enlarged by fixed incidences.

Here are the relative comparisons needed when the first target \(U_1\) varies. For a bond let \(T=T_i(e)\), \(Z=T^{-1}q_i\) and \(B=T^{-1}X_i\), all in the end frame on that bond. A fixed filling of each root-path difference by original fine plaquettes writes \(Z-I\) as a finite sum of face chords multiplied by unitary side words. Subtracting the same representation at the baseline gives
\[
 |\Delta Z|\le C\sum_{\rm collar}\|\Delta F_i\|
                 + CD\sum_{\rm collar}\|\Delta U_i\| .
                                                               \tag{4}
\]
Every changed side word multiplies a baseline face of size \(O(D)\). Moreover
\(|\Delta B|\le|\Delta X_i|+CD\sum_{\rm collar}\|\Delta U_i\|\)
by the small baseline \(X_i^*\). If \(a_i\ge1/2\), the ratio map is uniformly Lipschitz between the two \(Z\) values and
\[
             T^{-1}U_{i+1,e}=Z/a_i+B/\sqrt{a_i}.
\]
It follows that the relative change of \(T^{-1}U_{i+1,e}\) is bounded by \(C(|\Delta Z|+|\Delta B|)\), since \(|a_i-a_i^*|\le|\Delta Z|\) and \(B^*=O(D)\). If \(a_i<1/2\), then \(|\Delta Z|\ge a_i^*-1/2\) has a fixed positive lower bound, so it bounds the trivial maximum change of this unitary word. Uniformly on all compact histories, therefore,
\[
 |\Delta(T_i^{-1}U_{i+1,e})|
 \le C|\Delta X_i|+C\sum_{\rm collar}\|\Delta F_i\|
                  +CD\sum_{\rm collar}\|\Delta U_i\| .       \tag{5}
\]

For an internal nonforest link, its root loop is filled by fixed fine faces, and the same subtraction as (4) controls its chord change. For a crossing link, compare its rooted transporter to \(T_i(e)\) in the same way, and then compare \(T_i(e)\) to \(U_{i+1,e}\) using (5). This controls \(\Delta(E(U_{i+1})^{-1}U_i)\), including the relative change of the moving staircase. A small baseline angle has chord distance from the exponential of any allowed principal angle bounded below by a fixed multiple of their angle separation. This follows by the local inverse chart near zero and a fixed positive chord distance outside it. Thus
\[
       \|w_i\|_2\le
          C\big(\|\Delta F_i\|_2+\|\Delta X_i\|_2+D\|w\|_2\big).
                                                               \tag{6}
\]
To compare the intermediate plaquettes, fill the plaquette of the thin connectors by original level-zero faces. The difference from the \(U_1\) plaquette is obtained by inserting the four mismatches \(T_0^{-1}U_1-I\). Their baseline sizes are \(O(D)\), by the baseline small charts. Telescoping the same finite word difference at \(u\) and \(v\) gives the change of each mismatch plus \(D\) times the changed side words. Equation (5) yields
\[
       \|\Delta F_1\|_2\le
          C\big(\|\Delta F_0\|_2+\|\Delta X_0\|_2+D\|w\|_2\big).
                                                               \tag{7}
\]
All factors have fixed finite incidence in terminal cells. Substituting (7) into the \(i=1\) case of (6) and including the \(i=0\) case gives, after absorbing \(CD\|w\|_2\),
\[
           \|w\|_2^2\le
       C\big(\|\Delta F_0\|_2^2+\|\Delta X_0\|_2^2+
                                          \|\Delta X_1\|_2^2\big).  \tag{8}
\]
The reverse bound holds by the local small-angle Lipschitz estimates, and off a local small-angle collar by uniform compact bounds and its fixed positive angle threshold.

Now subtract the exact baseline value and common first derivative of (3). For the Wilson and the two classical pin squares, the difference-squares identity gives the positive square differences in (8), plus the pairing of baseline defect with vector Taylor remainder. The latter is \(O(D\|w\|_2^2)\) as in the [single-step relative proof][relative], also on rough histories by the fixed threshold. The full denominator terms have uniformly \(O(g^2)\) second derivatives in a good collar near \(a_i^*=1\); on its complement they cost at most \(C g^2\log(2+g^{-2})\sum|w|^2\) after subtraction. This follows from the exact \(h_g\) bound and the same threshold, and applies to mixed level derivatives. For small \(D,g\) this proves
\[
 c\|w\|_2^2\le G_g(u)-G_g(v)-DG_g(v)[w]\le C\|w\|_2^2.       \tag{9}
\]
It holds for all principal compact histories, not just the smooth branch.

At \(v=0\), the relative Hessian from (9) has a positive uniform spectral interval and fixed fine range measured in terminal units. The smooth gradient is \(O(\delta(V_2))\) in absolute row norm, and its second derivative is uniformly Lipschitz in the same local norm. The inverse of this fixed-range positive Hessian has exponentially summable rows by exponential conjugation and the spectral gap. The fixed-Hessian contraction therefore gives an actual smooth real stationary history \(v\) with \(\|v\|_\infty\le C\delta(V_2)\). In particular its full relative energy satisfies (9) with no linear term. It is the entire compact gauge minimum by (9). These bounds are volume- and holonomy-uniform for this fixed two-level geometry.

## 3. Positive smooth joint reference and exact Berezin polynomial

With \(x=(\psi_0,\psi_1)\), set \(C_J=\operatorname{diag}(C_0,C_1)\). The actual internal precision before fixing any fermionic field is
\[
 M(U)=
 \begin{pmatrix}
 D_W(U_0,m)+Q_0^\dagger Q_0 & -\sqrt3 Q_0^\dagger\\
 -\sqrt3 Q_0 & 3I+Q_1^\dagger Q_1
 \end{pmatrix}.                                                \tag{10}
\]
The terminal linear source from the second exact kernel is the component
\(\sqrt3 Q_1^\dagger\chi\) of \(b\) in level one. The original fine linear sources are the level-zero component of \(C_Jb\), with their fixed original charge convention and retained orbit maps. The direct terminal term is \(-\tfrac32\chi^TC_2\chi\). This exponent has the form
\(-\tfrac12 x^TC_J M(U)x+x^TC_Jb+A(\chi)\), in the original ordering. Charge symmetry of (10) follows from that of the bare Wilson operator and the exact two \(Q_j\) intertwiners. The first-level field remains fully integrated.

At the nested staircase, the lifted higher forest paths inside a \(9^4\) fine terminal cell consist of \(24\) fine edges or fewer to the lower-cell root and at most eight more fine edges to an original site. Every such fine transporter is identity in those frames. The \(Q_1Q_0\) row is exactly the complete \(1/81\) sum along this compound forest in that cell. Repeating the usual covariant variance proof yields
\[
 \|x_0\|^2\le 32\cdot6561\sum_\mu\|\nabla^0_\mu x_0\|^2
                           +\|Q_1Q_0x_0\|^2 .               \tag{11}
\]
The length bound and the maximal number of sites in one cell give its coefficient. No such lifted path crosses the thermal seam. The periodic gauge links and actual fine thermal spin sign on other bonds are retained. Let \(r_f=x_1-Q_0x_0/\sqrt3\). Then
\[
 \|Q_1Q_0x_0\|\le\sqrt3(\|Q_1x_1\|+\|r_f\|),\qquad
 \|x_1\|^2\le2\|r_f\|^2+\tfrac23\|x_0\|^2 .
\]
Combining with (11), the real Wilson form
\(\operatorname{Re}D_W=mI+\frac12\sum_\mu\nabla_\mu^{0\dagger}\nabla^0_\mu\)
and the two exact pin squares gives a strictly positive uniform spectral lower bound for (10) at \(m=0\) on the nested staircase. For example \(C_2=4\cdot32\cdot6561+16\) bounds \(\|x_0\|^2+\|x_1\|^2\) by \(C_2\) times its nonnegative form there. For sufficiently small signed \(|m|\) and \(\delta(V_2)\), the gap persists at the actual real stationary history \(U_*\), by the uniform finite-range link Lipschitz norm. Let \(M_*=M(U_*)\). Its upper norm is also uniform. This establishes a gap only for the smooth reference used next.

Choose fixed \(\lambda>0\) with \(\|S\|=\|I-M_*/\lambda\|\le q<1\), using the actual accretive constant and upper operator norm, and use the finite polynomials
\[
 P_N=\lambda^{-1}\sum_{n=0}^{N}S^n,
 \qquad L_N=\lambda^{-1/2}\sum_{n=0}^{N}
                 \frac{\binom{2n}{n}}{4^n} S^n .
\]
They are charge symmetric, supported in a fixed range \(O(N)\), and
\(M_*P_N-I=O(q^{N+1})\),
\(L_NM_*L_N-I=O(q^{N+1})\) in operator norm. Thus \(L_N\) is invertible at sufficiently large fixed \(N\). Implement the exact finite-dimensional Berezin change
\[
                         x=L_N\xi+h,\qquad h=P_N b .
\]
In the two forest gauges both \(Q_j\) in \(b\) are fixed, and the original elementary source frame map depends on the original independent orbit rotations. It is kept inside this shift. Its path and label supports are finite in terminal cells.

The Berezin Jacobian is \(\det L_N^{-1}\) with the original charge orientation. The even scalar/source term evaluated on the reference is exactly
\(A(\chi)-\tfrac12h^TC_J M_*h+h^TC_J b\).
The exact residual internal linear term on the reference is
\(\xi^T L_N^TC_J(b-M_*h)\);
the residual precision about the independent onsite precision \(C_J\) is \(C_J(L_NM_*L_N-I)\).
The full remaining insertion at any compact history is exactly
\[
              -\tfrac12(L_N\xi+h)^T C_J (M(U)-M_*)
                                            (L_N\xi+h).       \tag{12}
\]
Every occurrence of \(M(U)\) in (12) is polynomial and bounded on all compact histories. The shift, the constant term and the Jacobian remain exact. No actual rough eigenvalue is inverted, including on histories for which the full joint precision is singular. Independent onsite Majorana evaluation factors on disjoint sites. Its functional on a canonical monomial has absolute norm at most one since all principal covariance submatrices of \(C_J^{-1}\) are contractions, and their Pfaffians have absolute value at most one. This is also true for the product over original fine and intermediate sites. Thus its complete coefficient norm is bounded by one at internal radius at least one. Square-root polynomials, their residual matrices and the local transformed powers are estimated in absolute row/column norm by polynomial range counts times the exponential \(q^n\). This gives a finite uniform reference constant and exponentially small finite residual once \(N\) is chosen large.

### A rough joint pin may actually be singular

At \(m=0\) the absence of a rough inverse in (12) is necessary for an all-history argument. Set \(U_1=I\). In each layer-zero cell with root label \(X\) let \(R_X=\exp(i\pi(X_1\bmod3)\sigma_3/3)\). Take the fine gauge site frame \(R_{c(y)}\), and use its pure gauge links \(R_{c(y)}R_{c(y+e_\mu)}^{-1}\) except across the temporal seam, where insert the common diagonal holonomy \(\Omega=\exp(i\pi\sigma_3/2)\) between the two frames. The frames are periodic because the intermediate periods are multiples of three. The field is compact and flat, with a nontrivial temporal holonomy. Intra-cell forest links at both layers stay identity. If a real adjoint vector \(\xi\) is perpendicular to the third color axis, then \(\operatorname{Ad}\Omega\,\xi=-\xi\). For any fixed spinor \(s\) all actual covariant fine shifts, including their antiperiodic temporal sign, therefore fix the fine field
\[
                     x_0(y)=\operatorname{Ad}(R_{c(y)})\xi\otimes s .
\]
In particular \(D_W(U_0,0)x_0=0\). The first coisometry gives \(Q_0x_0(X)=9\operatorname{Ad}(R_X)\xi\otimes s\). In every terminal cell \(Q_1\) averages exactly \(27\) copies of each of the three rotations by \(0,2\pi/3,4\pi/3\) in this color plane. Their sum vanishes. Setting \(x_1=Q_0x_0/\sqrt3\) gives \(Q_1x_1=0\) and a zero first pin residual. Both rows of (10) annihilate this nonzero pair. At negative mass the same test pair has negative real quadratic form by \(m\|x_0\|^2\). The actual joint compact history thus has no all-compact accretive gap at the required signed masses, even though the smooth reference used in the proof has one.

## 4. Exact all-degree connected two-level output

Use a finite real positive polynomial in the actual smooth gauge Hessian at \(v\) to whiten the \(d_2\) gauge angles exactly, \(u=v+gT\phi\). The Jacobian is \(g^{d_2}\det T\). The residual quadratic has finite range and exponentially small operator norm in the polynomial degree, hence an exponentially small row and root budget after its fixed range incidence. Each exact gauge action factor is kept after subtracting its constant, linear, and quadratic Taylor terms at \(v\). The complete linear term vanishes by stationarity, and the exact quadratic is the one just whitened. On a good support of bounded \(|\phi|\le r\) its local remainder divided by \(g^2\) is \(O(g r^3)\). On the full compact principal cycle the omitted contribution is handled by (9), as in the [original one-copy grouping][group]. Keep every hard Haar factor.

At terminal Pauli radius \(s=cg\), apply the external mark only to \(V_2\), with the fine history real and frozen. The exact normalized denominator is unchanged. Extract each last-level gauge price increment at the real reference \(q_1(U_*)\). The remaining coefficient norm before division by \(g^2\) is at most \(C s\|u-v\|_{\rm local}\), by telescoping the actual finite averaged paths, including rough histories. Thus its local scaled exponential costs \(C c\sum|\phi|\). It is weak on good supports at small \(c\), and in a bad collar it spends a fixed Gaussian reserve by Young's inequality. All constants are fixed in terminal units.

Separate the reference source polynomial in Section 3 into its pure retained part and its part with positive original-source degree. Extract the former as a deterministic even quadratic, keeping every exact coefficient of the completed reference polynomial. The latter includes the original frame factors and is a product of globally weak reference factors after choosing \(r_\eta>0\) small, because the full source-mixed poly has a uniformly bounded finite rooted constant at fixed \(N\). The direct terminal factor and extracted pure retained quadratic are included in the displayed output. The two reference errors from \(L_N,P_N\) are weak factors, with support weight paid by their finite polynomial range and their exponentially small endpoints. On good supports the absolute coefficient norm of (12) is \(O(g r)\) at fixed internal radius one, retained radius two and fixed small \(\eta\) radius. This follows from the local smooth link change and the uniformly summable rows of the finite shift polynomials. On every compact history, factor (12) by its original local matrix insertions before expanding. Each affected transformed exponent is a bounded even polynomial with a fixed entire support, including all shifted source labels and cells reached by \(L_N,P_N\). In a bad component the total coefficient norm costs \(e^{C_N|\Gamma_B|}\) by finite rooted incidence. It does not consume a real gauge coercivity coefficient of order \(g^{-2}\). Onsite independent Grassmann evaluation costs at most one in the same product norm.

Join bad centers when their enlarged short-support collars overlap. Every exact short factor touching a bad center is assigned to its one bad component, including the full compact factor and its exact Haar indicator. For bounding such a component extend its auxiliary variables by zero outside the collar. Its omitted short factors then have all-good support. Interpolated Grassmann signs are bounded in coefficient norm, while (9) supplies the unchanged positive real gauge cost. Including the small linear marked tilt, one obtains
\[
           A_B\le
             \exp[-c_3 r^2|B|+C_N|\Gamma_B|] .
\]
The Gaussian normalizations of the good measures and hard constraints are exactly those of the standard one-copy grouping. The product of full bad blocks and good increments is an exact decomposition of the original variables, not an assumed independence of the coarse conditional law. The range and support incidence are fixed in terminal units. Choose the two polynomial degrees sufficiently large, \(r\) polynomially large in their finite range and coefficient bounds to pay the bad collar entropy, and the support exponent sufficiently small at those degrees. The exponentially decaying residuals times the polynomial \(r\) factors meet the weak bounds. For clarity the fixed interval contraction-polynomial row bounds are uniform in degree, so the all-compact insertion costs and other short counts grow only polynomially with the chosen ranges. Choose \(g\), \(c\), and the original source radius sufficiently small afterward so the regular good factors also meet the weak rooted budget. The overlap grouping and the full connected logarithm then converge with the asserted positive rooted exponent and all joint Pauli–Grassmann coefficients. Integrating the finite original Majorana algebra and the independent orbit reference in this exact regrouping preserves (1).

The extracted scalar factors are the exact constants \(3^{-6(V_1+V_2)}k_t^{4(V_1+V_2)}\), the exact stationary negative gauge exponent and last-level static mark tilt, the original Haar densities at \(v\), the gauge whitening Jacobian, the finite Berezin Jacobian and the direct pure-terminal reference factor just described. The Gaussian good-ball normalization in the grouping is also retained once. None is a division by an unpinned physical Pfaffian or by the generated body at rough \(U_1\). A connected logarithm for the remaining factor gives nonvanishing at scalar degree in the marked Pauli chart, with branch fixed by the original oriented finite reference. For genuine real-background support on \(\delta(V_2)\le Ag\), use the [finite local descent][genuine] with the joint \(G_g\). Its actual joint Hessian is finite-range and uniformly gapped by (9). The same support and spectral argument yields a finite local two-level center with force/g as small as desired by choosing its fixed iteration count. Use multiplicative physical angle charts about its independent local relative links. The principal Haar domains remain exact and center-independent in each conditional nonforest multiplication. Keep the centered first derivative as a small linear factor, so (9) continues to give the same charge after subtraction. The gauge and fermion reference polynomials then depend on literal finite real-background boxes. Assign each full box to the corresponding support before tending \(g\) to zero. The uniform anchored perturbation estimates and the disjoint-collar proof apply with those genuine supports. This refinement still has finite depth and the same narrow terminal curvature cone.

[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md
[relative]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/205
[group]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/186
[genuine]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/205
