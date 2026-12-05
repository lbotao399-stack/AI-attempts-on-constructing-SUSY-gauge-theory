# Overlap C07: actual annealed heatbath movement and signed source response

Use the unchanged actual first hard factor-three coarse gauge product, based forest fixing, smooth positive-type compact collar, one full Majorana, and C01–C04 lifted scalar \(F_m(U)=\operatorname{Pf}(C_f(D_m+Q^TQ))\). This is on a fixed **flat coarse gauge output** (arbitrary flat commuting holonomies), real \(m\in[0,1]\), all compatible finite volumes and \(\beta\ge2\); no small chart restriction inside the fiber. It bounds annealed movement and a rooted Dirichlet pairing, not unrestricted quartic covariance.

## 1. Exact actual-partition ratio and extensive exponential energy moment

After exact based forest gauge, with gauge transformations identity on root sites, there are \(M=240V_c\) free \(SU(2)\) links and \(V=81V_c\) fine sites. The forest orbit Haar factors cancel because the original scalar and coarse-root response are unchanged. Wilson's action has convention \(S_W=2\sum_p(2-\operatorname{Tr}U_p)\). Drop only the field-independent Wilson factor \(e^{\beta\#p}\) in the following scalar notation:
\[
 Z(\beta,m,\bar U)=\int_{\operatorname{fiber}} e^{-\beta S_W(U)/4}
                    \prod_p w(U_p)\, F_m(U)\,dH_{\mathrm{free}}(U).
\tag{1}
\]
This is the exact source-free fiber normalizer before retained fermion integration. The original full lifted Pfaffian \(F_m\), not a constant approximation or the unlifted Pfaffian, is present in each integral. The retained Grassmann polynomial stays separate; if one integrates it exactly, the original unlifted \(\operatorname{Pf}(C_fD_m)\) returns on each fine field (including zeros). No bare physical Pfaffian is dropped from that separate representation.

For the flat reference \(U^0_e\) (identity inside cells, \(\bar U_{X,\mu}\) on intercell edges), write \(r_e=d(U_e,U_e^0)\) in the ordinary \(SU(2)\) angle metric. Global on the admitted forest fiber, the previous at-most-18-plaquette path identities and bounded site incidence give
\[
 c\sum_e r_e^2 \le S_W(U).
\tag{2}
\]
The comparison of angle to matrix displacement is uniform in the actual principal chart, and \(\|U_p-1\|^2=2-\operatorname{Tr}U_p\) exactly. Conversely, because \(U^0\) is literally flat, telescoping unitary products around each plaquette gives \(S_W(U)\le C\sum_e r_e^2\) on a fixed sufficiently small product ball (indeed the analogous matrix displacement bound holds globally). This uses genuine hard fixed coarse links; no substitute gauge kernel appears.

The collar satisfies \(w(U)\le w(1)\) by Cauchy–Schwarz on its convolution and \(w(U)\ge w(1)/2\) on a fixed identity neighborhood. By accretivity and the norm upper on the whole admitted domain, \(c_*^{6V}\le F_m(U)\le 2^{6V}\). This comparison follows from singular values of \(L=D_m+Q^TQ\), the identity \(F_m^2=\det(C_f L)\), and the reviewed positive sign. Applying this only as an integrand inequality yields
\[
 e^{-C V}\beta^{-3M/2}
 \ \le\ \frac{Z(\beta,m,\bar U)}{w(1)^{\#p} F_m(U^0)}
 \ \le\ e^{C V}\beta^{-3M/2},
 \qquad\beta\ge1 .
\tag{3}
\]
For the upper bound use (2), extend the nonnegative Gaussian majorant to each full Haar variable and factor. Normalized Haar angle density is \((2/\pi)\sin^2 r\,dr\), so \(\int e^{-c\beta r^2}dH\le C\beta^{-3/2}\). For the lower bound restrict every free link independently to \(r_e\le r_*\beta^{-1/2}\), choosing \(r_*>0\) small enough for all plaquettes to satisfy \(w\ge w(1)/2\) uniformly. There \(\beta S_W\le C M\), and each Haar ball mass is at least \(c'\beta^{-3/2}\) from \(\sin r\ge(2/\pi)r\) on a small angle interval. The same \(3M/2\) power on both sides counts **precisely** the same \(M\) three-dimensional free links; forest constraints, all true Haar fibers, and lifted Pf inequality contribute only the displayed \(e^{O(V)}\). No cancellation against a differently dimensioned chart denominator is required.

For any fixed \(0<\lambda<1\), \(\beta(1-\lambda)\ge1\), exact reweighting of (1) at the same \(m,\bar U\) gives
\[
 \mathbb E_{\beta}\exp\{\lambda\beta S_W/4\}
 = Z((1-\lambda)\beta,m,\bar U)/Z(\beta,m,\bar U)
 \le \exp\{2CV +(3M/2)\log[(1-\lambda)^{-1}]\}.
\tag{4}
\]
Here \(F_m\), collar and coarse fiber are identical at numerator and denominator. Jensen yields \(\mathbb E_\beta S_W\lesssim_\lambda V/\beta\) and an exponential tail for sufficiently large **energy density** \(\beta S_W/V\), of order \(e^{-cV}\) at fixed large threshold. Also \(\mathbb E_\beta e^{\lambda\beta S_W/(4V)}\le e^{C_\lambda}\) uniformly by concavity of the \(V^{-1}\)-th power. For a prescribed subset \(K\) of \(k\) free links, (2) and (4) imply the exact usable bounds
\[
 \mathbb E_\beta\exp\{c_\lambda\beta\,V^{-1}\sum_{e\in K} r_e^2\}\le e^{C_\lambda},\qquad
 \mu_\beta(\forall e\in K:\ r_e>r_0)
 \le \exp\{C_\lambda V-c_\lambda\beta k r_0^2\}.
\tag{5}
\]
Similarly for prescribed plaquettes using their nonnegative energy sum. This controls high-energy positive-density events, **not** uniform \(p^k\) tails when \(k\) is small relative to \(V\). Spatial averaging plus convexity does not reverse Jensen to produce a single-link exponential moment at full \(\beta\).

## 2. AP-covariant translation and genuine single-link/plaquette energy

A flat coarse field is coarse-gauge equivalent to constant commuting torons: use ordered flat transports from a basepoint and choose commuting roots of its commuting period holonomies in their common \(SU(2)\) torus to obtain constant per-direction links. This gauge change extends cellwise to forest gauge on the fine fiber, fixes identity internal links and sends \(U^0\) covariantly to the corresponding constant-toron reference. The relative angle and plaquette defects are unchanged. In that reference all coarse cells are translation-equivalent. A temporal shift by a full cell is conjugation of the original fine and coarse source algebras by their respective AP signed permutations. In the normalized physical \(Q\), all coordinates of one cell acquire the same sign if it passes the seam; hence it intertwines the two signed shifts. The overlap kernel does as well, and the fine positive Pf is unchanged. Gauge paths are periodic and its color holonomies are not removed. Thus each free link type (coordinate in the cell and direction) and each plaquette type have identical moments over translates. Each type occurs \(V_c\) times, and there are only finitely many types per cell.

Combining this with (2) and the energy mean from (4) gives
\[
 \sup_e\mathbb E r_e^2\le C/\beta,\qquad
 \sup_p\mathbb E\|U_p-1\|^2\le C/\beta.
\tag{6}
\]
For any prescribed \(K\), one also has \(\sum_{e\in K}\mathbb E r_e^2\le C|K|/\beta\), but not its complementarily strong exponential version at scale \(\beta\). These are estimates on the full original lifted conditional law, despite the worst-case conditional-center counterexamples.

## 3. Actual annealed heatbath change and full rooted Dirichlet kernel

Draw \(U\) under (1), and obtain \(V\) by resampling only free link \(e\) from its exact conditional. Conditional on the exterior they are iid. By stationarity, triangle inequality to the same \(U_e^0\), and (6),
\[
 \mathbb E d(U_e,V_e)^2 \le 4\mathbb E r_e^2 \le C/\beta.
\tag{7}
\]
This estimate holds in particular along the actual running \(\beta_N=4\log N/K\) at these flat coarse outputs. It is annealed and does not assert a uniform conditional bound.

For \(A_{xy}=3C_c(1-QGQ^T)_{xy}\) take any one exact full spin/color component \(f\), and likewise \(h\) of \(A_{zw}\). C04's anchored derivative theorem and the exact forest variation of one free link give
\[
 \sup_{\rm admitted}|X_e f|\le C e^{-s(d(x,y)+d(e,x))}
\]
for a unit link tangent \(X_e\), and correspondingly for \(h\) anchored at \(z\). The full one-link feasible lens is geodesically convex (intersection of balls of radius \(R<\pi/2\)). Thus these derivative bounds can be integrated along the admitted minimizing geodesic joining \(U_e,V_e\) with the exterior fixed. Equation (7) then gives a **signed/full source** jump estimate:
\[
 \left|\mathbb E[B(U)(f(V)-f(U))(h(V)-h(U))]\right|
 \le \frac{C\|B\|_\infty}{\beta}
 e^{-s[d(x,y)+d(z,w)+d(e,x)+d(e,z)]}
\tag{8}
\]
for every bounded gauge factor \(B\); phases and full complex entries are included. If \(B\) is exterior-measurable, the left side without modulus is twice the expectation of \(B\) times the exact bilinear one-link conditional covariance. For \(B=1\), it is also the bilinear Dirichlet pairing of \(I-P_e\) for the exact heatbath operator. Summing \(e\) retains exponential decay from \(x\) to \(z\) by the convolution of the two exponential rooted factors. Applying to each of the three quartic response pairs gives bounded full spin/color rooted **Dirichlet** quartic at order \(\beta^{-1}\), not the rooted static quartic interaction.

For clarity there is no converse lower bound on the heatbath generator gap in this argument. Even ordinary two-spin ferromagnetic Ising heatbath has \(\mathbb E[(s_i'-s_i)^2]=8p(1-p)\to0\) for \(p=(1+e^{2J})^{-1}\), while static covariance tends to 1 and the generator has eigenfunction \(s_1+s_2\) with decay rate \(1-\tanh J\to0\). Small stationary jump energy alone can mean slow mixing. Equation (8) does not bound the required inverse generator or rule out correlations from rare or slow exterior modes.

## 4. Signed actual collar contribution in the lifted law

For any fixed invariant derivative \(X_e\) at one free link, smooth Haar integration by parts in the actual fiber gives
\[
 \mathbb E[f\sum_{p\ni e}X_e\log w(U_p)]
 =
 -\mathbb E[X_e f+f X_e\log F_m]+\frac\beta4\,\mathbb E[f X_e S_W].
\tag{9}
\]
Interpret the LHS via the smooth weighted derivative of the entire product, not by dividing at collar zeros. The fine lifted scalar is smooth on a neighborhood of the closed admitted region by the C02/C03 gap chart; the collar zero extension legitimizes integration by parts on the full free Haar group. For smooth \(f\), or bounded exterior-measurable \(B\) multiplying such an \(f\), the derivative does not act on \(B\). The C03 one-link logPf derivative is uniformly bounded. The plaquette derivative in the exact Wilson action is bounded in magnitude by a constant times \(\sum_{p\ni e}\|U_p-1\|\) because the compact generator is traceless, so its expectation is \(O(\beta^{-1/2})\) by (6). With \(g^2=4/\beta\),
\[
 |g^2\mathbb E[f\sum X_e\log w]|
 \le C\beta^{-1/2}\|f\|_\infty+(4/\beta)\|X_e f\|_\infty
\tag{10}
\]
(after absorbing the fixed \(\beta^{-1}\|f\|_\infty\) term). This is a signed/source-weighted collar force estimate, not a bound on its absolute moment near the pinching support boundary.

A spatially summable unrestricted covariance still requires actual annealed multi-defect control, an inverse-generator/transport estimate, or another nonconvex-fiber method. No C07 score change.
