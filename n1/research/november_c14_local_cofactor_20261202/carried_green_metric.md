# A carried Green metric across one exact Wilson–Majorana block

C14 / #145 and #153 interface, with C15 admission implications only. Input main 2bc49aaff6fcbe8e9540c05a3938772989327073. Internal ChatGPT saturation lane, Li Botao project owner. No changes to the active generalized source transport PR #280 or conditional endpoint PR #278. This gives a proved no-loss linear source supplier and a sharp pressure boundary, not a new official milestone.

## 1. The actual conditional block and its carried defect

Use the ratio-three centered gauge-covariant average Q and actual Gaussian kernel of the Wilson route: B=Q/sqrt(3), c=I/3, ||Q||<=1. For the literal collapsed kernels B and c are those of the full ordered-composed average and full accumulated contact, as in main n1/research/cliff40_20261126/01/composed_kernel_and_gap.md Eqs. (4)–(13). Work on the real compact gauge cycle, including the original thermal seams and all four spin components and three adjoint colors. General incoming D may be the actual generated quadratic, not replaced by a bare Wilson stencil. Assume charge compatibility, and assume invertibility of M=D+B* c^(-1)B on the stipulated real conditional domain. Define

    R=M^(-1) B* c^(-1),
    D_c=c^(-1)-c^(-1) B R.

In exact compact Wilson Grassmann coordinates B* is the real transpose and the prescribed charge matrices remain. At a fixed fine history let E>=0 be a positive-semidefinite **metric defect**, not an action modification, and assume H=Re D+E>0. For a negative bare m one example is H=W+u with u>0 and E=(u-m)I. Define E'=R* E R and H'=Re D_c+E'. The exact joint block identity is

    H' = R* H R + (I-BR)* c^(-1)(I-BR).                              (1)

Proof: evaluate the block matrix with quadratic form [D+B*c^-1 B, -B*c^-1; -c^-1 B, c^-1] on the column (R v,v). Its upper product is zero by MR=B*c^-1, and its lower product is D_c v. Taking the real part gives Eq. (1) after adding R*ER. This works without positive or invertible original D, including exact physical Pfaffian zeros. The right side of (1) is positive definite: simultaneous zero terms force Rv=0 and v=BRv, hence v=0.

With all external labels and factor rho_a for each original source radius unchanged (put the diagonal rho factor on F), the source bridge F_c=F R satisfies the Loewner and Gram inequalities

    F_c H'^(-1) F_c* <= F H^(-1) F*,                               (2)
    det((F_c)_J H'^(-1) (F_c)_J*) <= det(F_J H^(-1) F_J*)

for every row subset J. This follows from ||H^(1/2) R H'^(-1/2)||<=1. It controls the whole row operator even if its unweighted coordinate norm grows. Keeping E' matters: Re D_c alone can be negative, while the carried metric is positive. This is a source-radius supplier, not an assertion of matrix-gap admission.

Eq. (1) additionally gives the Green comparison

    H' >= (c+B H^(-1) B*)^(-1).                                  (3)

Indeed minimize x* H x+(v-Bx)* c^(-1)(v-Bx) over arbitrary fine x; its minimum is v*(c+B H^-1 B*)^-1 v, and Rv is one admissible x. For ratio three, writing t=||H^(-1)|| gives ||H'^(-1)|| <= (1+t)/3 at a fixed admitted history. For an actual prescribed family of local test vectors the right side of (3) retains the supported B and previous Green kernel: one need not replace them by the scalar worst-case bound.

## 2. An exact real gauge-average supplier and the generated quadratic loss

After the fine Grassmann fluctuation, write the exact conditional integrand before the gauge average as a scalar body rho(U,V) times exp ell_U(chi,eta,J), with ell_U(0,0,0)=0. Here U is the fine integration variable and V the prescribed retained gauge field. rho is the complete zero-field zero-source body, including gauge weights, the oriented lifted Pfaffian, both Gaussian normalization factors, and the full zero-source expectation of the *incoming* interaction. It is not the physical terminal Pfaffian. Assume it is nonnegative and has positive conditional integral at this V. For example, a sufficient condition on a compact real conditional domain is accretivity/orientation of the lifted fluctuation and the actual connected-log smallness q<1 with its reality condition (main n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md, Eqs. (19)–(25)). If the admissible branch is only part of the compact law, the other histories must be treated separately; this theorem does not delete them.

Assume the displayed metric expectations are finite in the indicated retained sector. Let pi_V(dU)=rho(U,V) dnu_V(U)/integral rho dnu_V be the exact normalized body law for the step. The whole effective source functional is exactly

    (integral rho dnu_V) * exp[ log E_pi exp ell_U(chi,eta,J) ].

The logarithm is well-defined formally about the constant body 1; an analytic norm lower margin is an additional hypothesis. It keeps every external tag, every degree of incoming/generated interaction, and all collision terms. The physical signed partition is still obtained by original coarse Berezin integration and normalized gauge kernel. In particular its coefficientwise equality to the previous physical partition is Fubini with the normalized kernels, not division by a pointwise original Pfaffian or replacement of the signed law.

At J=0 joint parity forbids degree-one terms. Consequently the exact coefficients of chi^2 and eta chi in the effective **logarithm** are averages of their per-U coefficients, even though all higher connected cumulants are generated. For ell_U built from (13), let Dbar=E_pi D_c, Fbar=E_pi (F R), Hbar=E_pi H', Ebar=E_pi E'. Then D_actual=Dbar+DeltaD and F_actual=Fbar+DeltaF, where the corrections are **exact** quadratic and mixed coefficients of the fluctuation-interaction logarithm, averaged with this same exact body. Linear commuting sources can introduce degree-one terms in J; if kept, the full degree-two log also contains 1/2 Cov_pi(ell_1,ell_1). These terms are pure commuting source here and are retained in the exact generating functional; they do not alter these two coefficients at J=0.

Block-PSD averaging followed by its Schur complement proves

    Fbar Hbar^(-1) Fbar* <= E_pi[(F R) H'^(-1) (F R)*]
                        <= E_pi[F H^(-1) F*],                    (4)
    Hbar^(-1) <= E_pi H'^(-1) <= E_pi[c+B H^(-1) B*].             (5)

For (4) average the positive block Gram with diagonal H', cross F R, lower diagonal (FR)H'^-1(FR)*. For (5) use F R replaced by the identity in that block-convexity statement before using (3). No convex step of this proof applies to signed conditional body weights or complex gauge dependence.

Use the **carried** Ebar at the actual output, H_next=Re D_actual+Ebar. If the actual generated coefficients satisfy

    Re DeltaD >= -delta Hbar,       0<=delta<1,
    ||rho DeltaF Hbar^(-1/2)|| <= d,  (rho denotes the external radius diagonal in these inequalities, not the vacuum density),

then the exact one-step radius and metric bounds are

    g_next <= (g+d)/sqrt(1-delta),
    H_next^(-1) <= (1-delta)^(-1) E_pi[c+B H^(-1) B*],             (6)

where g may be the uniform incoming ||rho F H^-1/2|| on the actual conditional domain. A repeated ratio-three chain obeys t_next <= (1+t)/(3(1-delta)), with t=||H^-1|| (uniform envelope over admitted histories). Uniform delta<=delta0<2/3 makes this scalar recurrence stable; summability of delta_k,d_k makes the row-radius recurrence bounded. These are numerical criteria for actual outputs, not verified estimates for the interacting trajectory.

A sufficient budget conversion is explicit when the fluctuation log has a complete rooted coefficient norm K (e.g. K<=epsilon_W/(1-q) under the cited forest hypotheses after paying all shifts) at retained internal coefficient radius h and unchanged odd source radii. If every term's support contains the sites of both participating labels, then the mixed eta/chi and chi/chi coefficient matrices have controlled row and column sums separately by rooting at either label. Thus ||DeltaD||<=K/h^2, ||rho DeltaF||<=K/h, with orientation signs irrelevant for these bounds. Here chi coefficients of -chi^T C DeltaD chi/2 are counted once for each unordered pair, hence no artificial factor 2; C is unitary. With Hbar>=h_* I, one can take delta=K/(h^2 h_*), d=K/(h sqrt(h_*)). Uniform fixed-U K propagates through the real normalized-body average by the triangle inequality; any genuinely different norm with gauge suprema inside sums must reprove that conversion. None of this bounds the higher conditional gauge cumulants, rooted metric tails, generated input geometry or jets by itself. For gauge derivatives the derivative of pi contributes Cov_pi(X,partial log rho) in addition to E_pi(partial X); it cannot be omitted.

## 3. Contacts are exact and are not paid by the radius slack

The original odd-source contact in (13) is -eta^T F M^(-1) C_f^(-1) F^T eta/2 when the source is on the left. For a positive H let H^#=C_f^(-1) H^T C_f; it is the charge-dual positive metric and need not equal H after carrying E'. When Re M>=theta H and Re M>=theta H^# for theta>0, factor M through Re M to obtain

    ||H^(1/2) M^(-1) (H^#)^(1/2)|| <= theta^(-1).

This implies the contact Gram bound in the same row metric. For the bare fluctuation with Re M>=gamma and |m|<=gamma as in composed_kernel_and_gap.md (18), H=W+gamma I meets this condition with theta=1/3 because H=Re M-B*c^-1 B+(gamma-m)I<=3 Re M and H commutes with charge transpose. It is not an all-depth interacting margin.

One cannot derive a better bound by automatically charging the covariance to the unused row radius from (2). Exact charge-compatible counterexample: in normalized H=I units, take D=diag(D0,D0^T), D0=[[1,-1],[1,1]], paired charge [[0,I],[-I,0]], and penalty p on the first coordinate of each block. The retained field has one pair, with B selecting the penalized coordinates and c=I. Put row l=(1,-1) in the first block and r=(1,1) in the second. Each has radius slack 4/(p+2), but the magnitude of the cross contact in A^-1, A=C M, is |p-2|/(p+2). Their ratio (p-2)/4 is arbitrarily large. This is purely finite charge-compatible block algebra, not an asserted physical Wilson gauge configuration. To use the actual ratio-three numerical c=1/3 and a contraction Q one can rescale physical D to h D with h=1/(3p) and choose B=1/3 on the same components, which leaves identical normalized comparisons.

Along a fixed exact Gaussian chain there is a different repair: **the contacts telescope as an identity of the complete original source polynomial.** Compose normalized kernels before fine integration. The new B is B_last ... B_first and c is the full ordered recursive contact (main literal block, Eqs. (4)–(9)). Integrating first step by step gives contact sum of the transported F_k M_k^-1 C_k^-1 F_k^T, with exactly one factor per path-level. Integrating the composed kernel gives the single collapsed contact F_0 M_coll^-1 C_0^-1 F_0^T. They agree by finite Grassmann Fubini, with no physical D inverse. Uniformity can instead be proved on its positive comparison metric if an admitted collapsed fluctuation exists. Contacts generated by interactions and conditional gauge cumulants are not assumed to telescope.

## 4. Actual naked-block gap obstruction and remaining acceptance

On the already established flat thermal toron with seam Ad holonomy diag(-1,-1,1), the two charged constant color sectors survive the AP seam. On every normalized transported constant section the literal ratio-three kernel yields the scalar map d -> 3d/(1+d). After L=3^j, the previously published value is d_L=Lm/[1+(L-1)m/2] (literal block Eq. (10)). Set L=3^7 and m=-2/(3L-1)=-1/3280, inside the declared compact interval |m|<=1/2592, on a torus compatible with all eight block ratios. Until stage seven the constant component itself has positive lifted mass d+1>0. At stage seven the retained value is -1, so the next uncorrected actual ratio-three fluctuation has a zero lifted mass on that channel **if the previous full matrices were invertible**. If one failed earlier, the all-background naked quadratic induction already failed. This is an actual regulator channel, not an assertion that this mass or gauge history realizes the physical tuned trajectory; the real gauge integral, generated interactions and matching may change its behavior. It shows why E>0 as a metric is no replacement for the next original lift gap.

The November QCD donor proof/YM/Massive/Reservoir/Pixels.lean at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, visible_ratio/active_step/state_health (lines 46,68,74), requires actual normalized transport on one history. Equations (1)–(6) identify a concrete sufficient real body/Green supplier for part of that transfer. They do not verify the full-radius physical source norm, all conditional compact histories, repeated gauge Ursell controls and same-history signed pressure at the Ward root. No C14/C15 score is earned. Exact replay verifies the algebraic tests only; no fresh Lean build.


## Independent analytic review

A distinct ChatGPT RG lane independently checked (1)–(6), the ordered charged-contact contraction and exact contact telescope. Its charge-paired check gives slack 4/(p+2) versus signed contact (2−p)/(p+2), and it checked the rescaling to the physical c=1/3 convention. The root reran `node replay_carried_green.js`. These are analytic and finite-algebra checks; no interacting all-depth criterion or score is asserted.


## Two actual ratio-three gauge steps generate a finite original-source quartic

Wilson–Majorana; original centered fermion blocks and actual October tagged gauge kernels. Canonical input 2bc49aaff6fcbe8e9540c05a3938772989327073. C14/C15 source interface, not milestone closure. No Lean verification.

### 1. Exact full-law two-step polynomial

Fix a finite thermal geometry with periodic gauge fields, antiperiodic time and periodic spatial fermions, and fine sides divisible by 9 with allowed final periods. Write \(U,V,W\) for the fine, first retained, and final retained compact SU(2) gauge fields. Use the two actual \(K_1^\beta(U,V),K_2^\beta(V,W)\), including all site/bond tags and original normalized noise; assume the two original Branches inputs. The penalties \(k_i>0\) can be fixed or in a positive compact interval. Distinct step temperatures \(\beta_i\) are allowed if \(\beta_i/\beta\) lie in a positive compact interval.

At fixed \(U,V\) the two centered fermionic Gaussians compose exactly as polynomials (the full retained-source version of #157 (5)–(6)):
\[
 L=9,\quad B=Q_2(V)Q_1(U)/3,\quad c=I/3+Q_2(V)Q_2(V)^T/9.
\]
Each \(Q_i\) is evaluated on its actual gauge input, with thermal signs. The first retained gauge field \(V\) is still independently integrated. No direct ratio-nine contact or intermediate Wilson inverse is substituted.

Let \(G_m(U,V;\chi,\eta)\) be the exact finite polynomial obtained after integrating the fine and first retained fermions, starting from bare Wilson–Majorana and all original independent source rows \(\eta\) (the original \(F=I\)). Retain the complete final \(\chi\), original Berezin orientation and scalar factors. The coefficients are continuous and bounded on the full compact gauge domain and a compact mass interval, even when a rough-field Gaussian pivot vanishes: use polynomial Berezin integration, and \(c\ge I/3\) in the normalized Gaussian. Write \(f_m=G_m(U,V;0,0)\). The actual normalized retained polynomial is
\[
 {\cal F}_{\beta,m,W}(\chi,\eta)=
 \frac{\int e^{-\beta S_W(U)}K_1^\beta(U,V)K_2^\beta(V,W)
               G_m(U,V;\chi,\eta)\,dU\,dV}
      {\int e^{-\beta S_W(U)}K_1^\beta(U,V)K_2^\beta(V,W)
               f_m(U,V)\,dU\,dV}.                                 \tag{1}
\]
Its denominator is the actual same signed retained body, not the terminal partition with \(\chi\) integrated. It will be shown positive on the family below for all sufficiently large finite \(\beta\), not for arbitrary compact histories.

### 2. At fixed geometry, the full law selects one root-fixed orbit

Take \(U_*\) flat, with all links identity except a temporal seam with link \(i\sigma_3\). Let \(V_*={\rm str}^3(U_*)\), \(W_*={\rm str}^3(V_*)\), where \({\rm str}^3\) is the straight coarse-link product in SU(2). Fix terminal \(W=W_*\) in (1) but keep independent \(U,V\) integration.

Both known noise Haar normalizers are link-independent and cancel from (1). The remaining positive gauge factor is a sum over tags \(t,s\), with nonnegative masses \(L_{1,t}(U)L_{2,s}(V)\) summing to one and exponent \(-\beta E_{t,s}\), where
\[
 E_{t,s}=S_W(U)+k_1\sum_e{\rm price}\big(V_eP_{1,t}(U)_e^{-1}\big)
                 +k_2\sum_e{\rm price}\big(W_{*,e}P_{2,s}(V)_e^{-1}\big). \tag{2}
\]
The price vanishes only at the SU(2) identity. Fundamental rather than just adjoint link data are essential.

On a flat input \(A\), all tag predictions equal \({\rm str}^3(A)\) exactly in SU(2); their approach to this value is uniform over all tags as the input approaches a specified flat field. Indeed, all patch routes are read on the periodic lift. There the flat connection is path-independent; a minimizing frame is pinned to 1 at the center and has score zero, so every one of its entries is the rooted transporter. Every explicit fallback is that same frame. Consequently every connector and every best/fallback prediction is the straight-three transporter. For \(A_n\to A\) flat, every limit point of any branch's minimizing frames has score zero by comparison with the exact flat rooted frame and continuity of the score. All these limit points agree. The explicit axial fallback and connector products converge as well. The same compactness argument applies to the minimizing predictor on a connector converging to a constant. There are finitely many tags, so no assumption of continuity of the branch choice away from flat is needed. This argument also applies to winding reads on the lift.

Any sequence with some \(E_{t,s}\to0\) therefore has accumulation points with \(U\) flat, \(V={\rm str}^3(U)\), and \(W_*={\rm str}^3(V)\). Conversely each such pair has zero energy for every tag. This compact set is a **single orbit** \({\cal O}\) of \((U_*,V_*)\) under \(\mathcal H\), the original site gauge transformations fixing each final root, acting on \(V\) via their restrictions to first-stage roots. To see transitivity, fix a final root \(r\). Equality of the final straight-link field gives identical based SU(2) winding holonomies. For any fine site \(x\), compare the two transports along a fine path \(r\to x\); their ratio gives the transforming \(g_x\) independent of path, because a path change inserts the same based loop holonomy. At each final root choose a concatenation of final coarse paths, making \(g_x=1\). Straight transport covariance then transports \(V_*\) to \(V\). A stabilizer fixed at \(r\) must be 1 everywhere by connected parallel transport, including its center. Other torons cannot occur: the final coarse links fix the complete based holonomies in SU(2), not merely their conjugacy classes or adjoint images.

Normalize the exact gauge factor in (2) by its own mass only to formulate concentration, and call the probability \(\lambda_\beta\). This common positive normalization cancels identically in (1). Outside any open neighborhood \(\mathcal N\) of \(\mathcal O\), all tag energies have a common positive infimum \(\epsilon_{\mathcal N}\) by the sequence argument. In an open ball around \((U_*,V_*)\) of Haar volume \(v_{\mathcal N}>0\), all tag energies are at most \(\epsilon_{\mathcal N}/2\) by all-tag convergence. Hence
\[
  \lambda_\beta(\mathcal N^c)\le v_{\mathcal N}^{-1}e^{-\beta\epsilon_{\mathcal N}/2}.
\]
This uses only the total tag masses, never a lower bound on an individual tag likelihood. Exact root covariance of the **complete tag-summed** kernels makes \(\lambda_\beta\) invariant under \(\mathcal H\). Any weak limit is supported on \(\mathcal O\) and invariant, thus equals the unique pushforward of product SU(2) Haar at the nonfinal sites. No uniformity in the fine geometry is asserted.

On \(\mathcal O\), \(M=D_W(m)+B^Tc^{-1}B\) is gauge-equivalent to the actual linked composed Gaussian at the flat reference. Its Hermitian part is strictly positive on \(|m|\le1/839808\) by the #157 gap (17), with \(j=2,L=9\). The charge-reality homotopy to identity gives the positive oriented lifted Pfaffian. The contact scalar \(\det(c)^{1/2}\) is also positive. Their product \(f_*(m)>0\) is constant along \(\mathcal O\) and bounded below at fixed geometry on this mass interval. Continuous coefficients and compactness show that the denominator of (1), after the above common gauge normalization, converges to \(f_*(m)\), uniformly on this compact mass interval. It is real by the original reality symmetry and positive for large finite \(\beta\). Exact same reasoning for the numerator shows that (1) converges uniformly coefficientwise to the Haar orbit average of the full Gaussian with the original contacts. Rough signed contributions were kept throughout (1), using bounded division-free polynomial coefficients; no inversion or absolute-weight substitution on its complement.

### 3. A nonvanishing rooted quartic on the full two-step law

Choose a discarded fine site \(x\) (e.g. a nonroot of the first block), two independent coordinate-spin source generators \(\eta_1,\eta_2\) at \(x\) with the same color \(a\), and two constant unit-amplitude retained sections with the respective spins and color \(e_1\), with odd parameters \(\theta_1,\theta_2\). In the reference seam gauge these sections are constant: the adjoint seam acting on \(e_1\) cancels the fermionic AP sign. This is only a coefficient test of the actual polynomial, not a restriction of the physical field. Each component of the substitution has modulus at most one.

For a test section \(w\) with fine lift \(\widetilde w\), at the reference
\[
 B^T w=L^{-5/2}\widetilde w,\qquad
 M\widetilde w=(m+1/(Lc_*))\widetilde w,\qquad c_*=(1-L^{-1})/2 .
\]
Consequently the mixed Schur row for the original source,
\[
 M^{-1}B^Tc^{-1}w=k(m)\widetilde w,\qquad
 k(m)=\frac{L^{-3/2}}{1+(L-1)m/2}=\frac1{27(1+4m)},             \tag{3}
\]
has exactly this transfer factor, not \(L^{-5/2}\). At an orbit point, the four mixed coefficients in these probes equal \(k(m) R_{a1} I_2\), where \(R={\rm Ad}(g_x)\). The retained \(\chi^2\) coefficient is invariant along the orbit; the original source contact need not be. In the degree-four logarithm its covariance with the constant retained coefficient is zero. The mixed mean vanishes and the square of the mixed term contributes the negative determinant in the order \(\eta_1\eta_2\theta_1\theta_2\). The exact Haar moment is \(\mathbb E R_{a1}^2=1/3\). Thus
\[
 \lim_{\beta\to\infty}
 [\eta_1\eta_2\theta_1\theta_2]\log{\cal F}_{\beta,m,W_*}
 =-\frac1{2187(1+4m)^2}.                                      \tag{4}
\]
The result is uniform in the fixed compact mass interval, not only generic in mass. The sign test makes no spin isotropy assumption because the retained quadratic is constant on the orbit.

The coefficient is bounded by the endpoint-weighted rooted coefficient norm at \(x\) divided by \(\rho_x^2 h^2\), for the positive original source radius \(\rho_x\) (two same-site generators) and the retained radius \(h\). It gives, for large enough \(\beta\) at each fixed geometry, a full summed sourced-quartic lower bound \(\rho_x^2h^2/[4374(1+4/839808)^2]\). In particular an \(O(\beta^{-1})\) estimate for that **raw** quartic with fixed radii on this family cannot hold, even with a geometry-dependent prefactor. It does not exclude methods that explicitly carry the Haar contacts, justified exclusions of this family, or canonical scale weights absent from these norms. No threshold bound for the simultaneous physically running \(N\to\infty,\ \beta(N)\sim\log N\) was proved.

### 4. Uniform endpoint-rooted Haar upper bound on an admitted collar

On a real invariant collar at fixed \(W\) where the actual two-pivot \(M\) has a fixed accretive gap \(\gamma>0\), take the exact positive normalized retained-body law on that collar, with every Gaussian factor. This is a local conditional estimate, not a replacement of (1) or a complement estimate. Disintegrate over \(\mathcal H\)-orbits. The complete quadratic exponent \(q=q_{02}+q_{11}+q_{20}\) uses the \((\eta,\chi)\) degrees, and yields exactly the quartic
\[
 \tfrac12\mathbb E_{\rm quotient}\operatorname{Cov}_{\mathcal H}(q,q)
 +\tfrac12\operatorname{Cov}_{\rm quotient}
       (\mathbb E_{\mathcal H}q,\mathbb E_{\mathcal H}q).          \tag{5}
\]
Covariance is bilinear in the even exterior algebra. This is the law of total covariance, with no approximation of quotient correlations.

Let \(a_{ij}\) be the supremum, over the collar and an endpoint root, of the sum of absolute quadratic degree-\((i,j)\) coefficients touching that root, with assigned radii and endpoint weight \(e^{\kappa\tau(I)}\), where \(\tau(I)\) is the endpoint connecting-tree length in final-cell graph units. The first term in (5) has degree-\((2,2),(3,1),(4,0)\) rooted norms bounded respectively by
\[
                     2a_{11}^2,\qquad 6a_{11}a_{20},\qquad4a_{20}^2. \tag{6}
\]
It has no other source degree. Indeed \(q_{02}\) is root-gauge invariant. Each coefficient in \(q_{11}\), respectively \(q_{20}\), responds only to the at most one, respectively two, discarded orbit sites appearing among its source endpoints. It has zero covariance with any coefficient with disjoint such sites. Root an ordered pair on one coefficient, sum over its possible overlap sites, and sum the partner rooted at that overlap. Their endpoint exponential weights dominate the union weight since the endpoints meet. The two covariance terms cost 2, and anchors in either coefficient yield (6), including the mixed factor 2 from cross-orderings. This uses suprema of rooted sums rather than sums of individual suprema. The Haar term can be stored as an exact source-contact correction, with no \(\eta=0\) effect. Equation (4) explains why weak coupling does not by itself make it small.

For a cutoff-independent endpoint majorant for \(a_{ij}\), assume \(\|M\|_2<10\), as in the compact bare stencil, and set \(T=I-\gamma M/100\), \(\varrho=1-\gamma^2/200\). Real accretivity gives \(\|T\|_2\le\varrho\). Propagation is at most one final-cell step. For \(\kappa\ge0\) and \(s=e^\kappa\varrho<1\), the two-sided weighted row/column \(\ell^1\) norm satisfies
\[
 \|M^{-1}\|_{\kappa,1}
 \le\frac{\gamma}{100}\sqrt{12}L^2\sum_{j\ge0}(2j+1)^2 s^j
 =\frac{\gamma}{100}\sqrt{12}L^2\frac{1+6s+s^2}{(1-s)^3}.       \tag{7}
\]
A row or column of \(T^j\) has Euclidean norm at most \(\varrho^j\) and at most \(12 L^4(2j+1)^4\) entries; Cauchy–Schwarz applies to each grouped power. Local \(B,B^T,c^{-1}\) and the spin \(C\) have bounded weighted row/column norm, so multiplication and the fixed radii give the required finite \(a_{ij}\). Equations (5)–(7) concern the admitted **bare two-step** Gaussian and the endpoint-weighted \(\ell^1\) norm only. They do not establish the full W5 supported gauge-derivative norm, higher connected cumulants of an interacting incoming soul, or the remaining quotient term. That term needs a proved connected-derivative/mixing estimate in the exact gauge law; pointwise small-field closeness is not a substitute.

#### Immutable inputs and evidence

- [Composed original Gaussian and charge orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md), formulas (5)–(8), (13), (17).
- [Actual compact noise positivity on Branches](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/review/october_kernel_positivity.md).
- [Actual October Patch score and fallback](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L94-L164).
- [Actual October StepData connector, tags and kernel](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean#L19-L71).
- The accompanying exact arithmetic replay checks the first and second adjoint Haar moments by the 24 signed proper coordinate rotations, four masses, the exterior sign with a nonconstant pure-source contact, normalization factor \(k\), and the row/column geometric series. It is not numerical gauge integration.

The seam assignment is on the entire temporal seam slice. Distinct step rates are allowed only with uniformly positive lower and upper ratios to the common rate. The localized collar statements condition on a gauge-invariant collar of positive Haar mass at the common final gauge field.

Independent internal review checked the pinned route, the fixed-geometry limit, the endpoint constants, and the exact arithmetic replay. It is not a uniform running-coupling bound.

```js
// Run with Node.js (standard library only) or a V8 isolated JS tool.
// Exact arithmetic replay, not a numerical gauge integral.
const fail = m => {throw Error(m)};
const gcd = (a,b)=> b===0n ? (a<0n ? -a:a) : gcd(b,a%b);
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d); const g=gcd(n,d); return d<0n?[-n/g,-d/g]:[n/g,d/g];};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>Q(-a,b);
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const eq=([a,b],[c,d])=>a*d===b*c;
const seq=[0,1,2], perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const parity=(p)=>p.reduce((s,x,i)=>s*p.slice(i+1).reduce((t,y)=>t*(x>y?-1:1),1),1);
const orbit=[];
for(const p of perms) for(const a of [-1,1])for(const b of [-1,1])for(const c of [-1,1]){
  if(a*b*c*parity(p)!==1)continue;
  const sign=[a,b,c];
  orbit.push(seq.map(i=>seq.map(j=>p[i]===j?sign[i]:0)));
}
if(orbit.length!==24)fail("octahedral orbit size");
for(const a of seq)for(const i of seq){
 if(orbit.reduce((s,R)=>s+R[a][i],0)!==0)fail("mean");
 for(const b of seq)for(const j of seq)
  if(orbit.reduce((s,R)=>s+R[a][i]*R[b][j],0)!==(a===b&&i===j?8:0))fail("second moment");
}
const qzero=Q(0);
const sumPoly=(p,q)=>p.map((v,i)=>plus(v,q[i]));
const scalePoly=(p,a)=>p.map(v=>mul(v,a));
const E=()=>Array(16).fill(qzero);
const poly=(p)=>{const a=E(); for(const [i,x] of p)a[i]=x;return a;};
const prod=(p,q)=>{
 const r=E();
 for(let i=0;i<16;i++)for(let j=0;j<16;j++){
  if(i&j)continue;
  let sign=1;
  for(let a=0;a<4;a++)if(i&(1<<a))for(let b=0;b<a;b++)if(j&(1<<b))sign=-sign;
  const t=mul(p[i],q[j]); r[i|j]=plus(r[i|j],sign===1?t:neg(t));
 }
 return r;
};
// Ordered eta_1,eta_2,theta_1,theta_2; use q with an arbitrary orbit-dependent source contact Y.
for(const [n,d] of [[0,1],[1,839808],[-1,839808],[4,19]]){
 const m=Q(n,d), L=Q(9), cp=Q(4,9);
 const Btw=Q(1,243), Mp=plus(m,div(Q(1),mul(L,cp)));
 const k=div(Btw,mul(cp,Mp));
 const expected=div(Q(1,27),plus(Q(1),mul(Q(4),m)));
 if(!eq(k,expected)) fail("physical transfer scale");
 let mean=E(), meanSq=E();
 for(const R of orbit){
  const r=R[0][0];
  const q=poly([[3,plus(Q(11,19),Q(r*r,5))],[12,Q(8,21)],
    [5,mul(k,Q(r))],[10,mul(k,Q(r))]]);
  mean=sumPoly(mean,scalePoly(q,Q(1,24)));
  meanSq=sumPoly(meanSq,scalePoly(prod(q,q),Q(1,24)));
 }
 const quartic=scalePoly(sumPoly(meanSq,scalePoly(prod(mean,mean),Q(-1))),Q(1,2))[15];
 if(!eq(quartic,neg(div(mul(k,k),Q(3)))))fail("quartic sign or gauge covariance");
 if(!eq(mean[5],qzero)||!eq(mean[10],qzero))fail("mixed mean");
 if(n===0&&!eq(quartic,Q(-1,2187)))fail("two-block constant");
}
// Verify closed generating-function coefficient identity exactly.
for(let n=0;n<=32;n++){
 const f=(j)=>j<0?0:(2*j+1)**2;
 if(f(n)-3*f(n-1)+3*f(n-2)-f(n-3)!==[1,6,1][n] && n<=2)fail("S initial coefficients");
 if(n>2 && f(n)-3*f(n-1)+3*f(n-2)-f(n-3)!==0)fail("S tail");
}
console.log("PASS: 24 rotations, 90 exact Haar first/second moment checks, four rational masses, complete exterior log sign, two-block scale, and weighted row/column series.");

```

## Signed pressure at each carried Wilson–Majorana stop

**Scope and provenance.** Analytic finite-cutoff result; original Wilson–Majorana regulator, no altered acceptance criterion, and no score. Scientific main input 2bc49aaff6fcbe8e9540c05a3938772989327073. This note treats the complete **unmarked** Grassmann density at physical original sources zero. It never drops any interaction degree. The supported original-source tests and all-direction reflection/Healing needed for a construction are separate.

### 1. Exact reference and source pins

- [Literal averaged-path October kernel, PR #157, formulas (1), (4)–(7), (13)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md): actual normalized physical fermion block, spin-trivial matrix contact and distinction between setting a retained field to zero and integrating it. The fixed-original-link hierarchy in this reference is not a substitution for independently sampled coarse gauge states.
- [Main C10 exact reference transport (4)–(10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage35_followup_20261124/kernel_normalization/exact_reference_transport.md): coisometric reference theorem, original canonical density at (6), full equality (10), and explicit nonclaim about fresh pressure. In the literal averaged-path history the coisometry is unavailable; use the adaptation below.
- [W2 Majorana reality, (1)–(7) and §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md): exact quaternionic J and Berezin convention; existing counterexample to an extensive global near-one inference. Our two distinct counterexamples instead separate *pinned positive scalar vs. full physical denominator* and *fixed-history local control vs. post-average connected locality*.
- [W5 connected logarithm, especially §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md) already proves positivity and an extensive connected logarithm for a small complete interaction by assuming the full gapped Schur covariance, Gram radius, and weighted propagator row sum. Its [gauge-algebra supplier §10](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md) keeps the actual gauge history and modified body in equation (41). [PR #275 regular body](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e1e26e637a68967da5d358c9b44a571ab8e81c67/n1/research/cliff40_20261126/07/regular_majorana_body_activities.md) additionally routes the small-field determinant and higher-body cumulants under its H-02/H-04/H-06, not all rough histories.
- November donor OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7: [RG/History.lean L86–99](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/RG/History.lean#L86-L99) transports exact joint normalization; [Reservoir/Pixels.lean L41–77](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Pixels.lean#L41-L77) uses normalized current Pixels on their original denominator and separately propagates Healing; [Reservoir/Norm.lean L15–25](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L15-L25) defines Stated as an **integral** of the normalized current density's algebra norm against the actual current product Haar, not its pointwise sup, and requires a fresh current-volume bound and independently supported test. [Pressure/Runs.lean L87–99, 122–135](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Runs.lean#L87-L135) assumes common-real lower and complex upper prices after extraction; its selector does not prove those prices at the Ward mass.

On each actual real compact gauge history, use the normalized contact A_0=I/2 and A_(s+1)=(I+Q_s A_s Q_s^T)/3. Each Q_s is a contraction, spin-trivial, with disjoint cell supports. Hence I/3≤A_s≤I/2 and A_s is diagonal over sites (matrix in colour). Whiten to ξ_s=(2A_s)^(-1/2)λ_s. In these coordinates the full reference Gaussian has covariance C^-1/2. If

    M=A_(s+1)^(-1/2) Q_s A_s^(1/2)/√3,

then MM^T≤I/3 and the exact backward conditional law is

    ξ_s=M^T χ+ζ,       Cov ζ=(I-M^T M) C^-1/2.                            (1)

This equality is of Gaussian source polynomials, not Grassmann probabilities. Both the complete current Gaussian on ξ_s and the pinned backward ζ Gaussian factor across the current disjoint ratio-three cells; in the second case this follows because M^TM is block diagonal across those cells. The Gaussian functional's absolute value on a wedge of 2m unit rows is at most (1/2)^m by the Pfaffian Gram bound. Thus it has absolute functional norm at most one for the projective exterior norm |·|_r for any r≥1/√2, where a row f has cost r||f||_2. Use positive compact gauge-history integration separately; there is no physical Pfaffian division in (1).

### 2. Signed subset-deletion pressure bound

At a fixed history assume the full residual has the form exp(Σ_X V_X), where X is its nonempty finite cell-support label and each V_X is even with no scalar coefficient (all scalar pieces are retained separately). Multiple terms with the same support may have distinct labels. Fix α>0, r≥1/√2, and B_X=e^{V_X}−1. The algebra is submultiplicative and all factors commute. A sufficient current-stop budget is

    b_X = exp(|V_X|_r)−1,
    sup_c Σ_(X∋c) b_X exp(2α|X|) ≤ α.                                  (2)

The raw exact expansion is Σ_F E∏_(X∈F) B_X, over all distinct finite label subsets F. Group F by overlap-connected components of support, and define w(P) for each nonempty cell subset P as Σ E∏B_X over overlap-connected families of union P. Disjoint components factor by (1); this is the exact signed hard-core polymer partition, with no replacement of any coefficient by its absolute value inside the partition. Moreover |w(P)| is bounded by the sum of products ∏ b_X over those families. For either Gaussian, realness at real links follows if V_X is J-invariant; that invariant hypothesis is required only for positive real ratios, not the complex disk inequality.

Prove the root sum bound by putting u_X=b_X exp(α|X|). For a starting cell c, order labels and cells once. Visit starting at c. At each first-visited cell attach all as-yet unassigned incident labels of the family and give each label one child node per cell of its support, while later visits to a previously processed cell are leaves. Breadth-first order and fixed child order give a canonical labeled rooted tree for each finite connected family through c. This encoding is injective because the family is the union of the edge labels. Allowing repetitions and all such trees only increases the positive sum. With T_c^(0)=1, the overcount through depth d+1 is

    T_c^(d+1)= ∏_(X∋c)(1+u_X ∏_(i∈X) T_i^(d)) ≤ exp(α),

by induction and (2). Monotone passage in depth and e^{α|∪X|}≤∏e^{α|X|} thus give

    sup_c Σ_(P∋c) |w(P)| exp(α|P|) ≤ exp(α)−1.                         (3)

For every subset Λ of cells let Z_Λ be the polymer partition restricted to supports in Λ (equivalently, before expectation omit the V_X not contained in Λ). For each c∈Λ,

    Z_Λ/Z_(Λ\{c})=1+Σ_(P∋c, P⊂Λ) w(P) Z_(Λ\P)/Z_(Λ\{c}).             (4)

Induct on |Λ| from Z_empty=1. The rightmost ratio factors into |P|−1 inverse smaller-set single-deletion ratios; each inverse is at most e^α in modulus once the disk condition is established at smaller subsets. Equations (3)–(4) give |Z_Λ/Z_(Λ\{c})−1|≤1−e^-α, close the induction and prove nonvanishing. Moduli lie between e^-α and 2−e^-α≤e^α; for real activities the ratios themselves are strictly positive. Thus

    exp(−α|Λ|) ≤ Z_Λ ≤ exp(α|Λ|)   at real links.                       (5)

The criterion works for the pinned scalar under ζ and for the fully integrated residual under the complete current reference, since both have cell factorization and the same Gram co-bound. Moreover |exp(Σ V_X)|_r≤exp(Σ |V_X|_r)≤exp(α|Λ|). It is not a pressure factor at most one. Applying (5) to pins along the run yields a possible total cost Σ_s α_s V_(s+1), which can itself be fine-volume-sized. It is the **new current residual** that must satisfy a fresh bound after pressure extraction. Equations (2)–(5) are an independent-cell specialization, not a replacement for W5's more general Schur-covariance theorem.

The bare Wilson relative quadratic in the C10 formula (6) does not pass (2): an onsite canonical pair has coefficient |2+m|, about 2 on the physical mass interval. Any decomposition satisfying (2) has per-cell sum of coefficient norms ≤ α e^(-2α) ≤1/(2e), whereas the absolute pair coefficient times r² is no greater than this same per-cell sum, and r²≥1/2. Taking out a large quadratic exactly generally loses strict cell factorization and requires W5 at the fluctuation pin, or another estimate for the full current integration. This limitation prevents application of (2) to the physical bare density as it stands.

### 3. Current-volume estimate after the actual compact gauge average

Let π_s be the original positive normalized carried **reference** history measure. Fix a positive, π_s-integrable measurable scalar a_s(h) with mass Z_a>0, and set the full residual F_s=ρ_s/a_s and dμ_s=a_s dπ_s/Z_a. This is a change of bookkeeping, not removal of the full physical denominator. Put 

    z(h)=E_{γ_s}F_s(h),     B(h)=|F_s(h)|_(√6),    Z_phys=Z_a∫z dμ_s.  (6)

Assume that for the **same** μ_s the good set G has nonzero mass, B≤e^{b V_s} and real z≥e^{−p V_s} on G, and the entire bad price satisfies

    D=∫_(G^c) B dμ_s ≤ θ μ_s(G) exp(−p V_s),       0≤θ<1.               (7)

On G^c the real signed z is allowed to be negative or zero, and no pointwise division by it is made. Since |z|≤B,

    (Z_phys/Z_a) ≥ (1−θ) μ_s(G) e^{−pV_s} >0,
    [∫ B dμ_s]/(Z_phys/Z_a) ≤ [exp((b+p)V_s)+θ]/(1−θ).                (8)

The dependence on μ_s(G) cancels in the normalized price, not in the lower bound on Z_phys/Z_a. For example, (2) at r=√6 provides b,p on the good histories with the *complete current* Gaussian, not merely its pinned scalar. Condition (7) is still an actual rough-body price.

To pass to common endpoint Haar and canonical contact covariance I/2, write the exact Radon factor for the oriented Grassmann density in the common coordinates λ_s:

    L_A(λ)=det(2A)^(1/2) exp[−λ^T C(A^-1−2I)λ/2].

For each canonical pair with A eigenvalue t, its radius-2 factor is ≤2t[1+4|t^-1−2|]=1+14(1/2−t)≤10/3. There are 6 V_s such pairs. Also λ→(2A)^(-1/2)λ costs at most √(3/2) in the linear row norm, so a canonical radius 2 uses √6 in (6). Let π_s(U) be the density of the reference endpoint relative to product Haar (existence follows from the normalized positive compact kernel). The endpoint density relative to that Haar and canonical Gaussian is precisely

    ρ_s^can(U,λ) = π_s(U) E_{π_s(h|U)} [
      a_s(h) L_{A_s(h)}(λ) F_s(h,(2A_s(h))^(-1/2)λ) ] .               (9)

Integration of the norm and triangle inequality, with **no supremum over U**, give

    ∫ Haar(dU) |ρ_s^can(U,·)/Z_phys|_2
      ≤ (10/3)^(6 V_s) [exp((b+p)V_s)+θ]/(1−θ).                     (10)

This is a true current-volume integrated density bound in this norm, of the form called Stated by the donor; it is not a claim to have identified their Grassmann, reflection, continuity, or marked-test structure with ours. If one instead uses density directly against oriented Berezin measure, multiply by the fixed canonical Gaussian polynomial; its norm costs another explicit exp(O(V_s)). No fine-volume bound from earlier pressure factors is required for (10); they enter the **same** a_s and μ_s. Positivity of the physical antiperiodic partition by itself does not give (7).

### 4. Exact counterexamples

**Pinned body versus physical denominator.** On a flat cell, use the actual normalized constant-cell transmission, raw Q row 1/9 at 81 sites, in one chosen colour and all four spin coordinates. The orthogonal real change to a single transmitted spin column makes (1) exactly ξ=χ/√3+ζ on this column, with covariance C^-1/3. Use W2's C=σ_1⊗ε, so for any spin column of covariance κC^-1 the pairs P_1=−ξ_1ξ_4 and P_2=ξ_2ξ_3 have Wick means κ and product mean κ². The four-form T=P_1P_2=−ξ_1ξ_2ξ_3ξ_4 is J-invariant by det B=1. In the retained coordinates write P_i(χ) for the same pairs. For 0<e≤1 take the real even interaction V=−4(1−e)T. T²=0, and each noise pair is independent in the skew pair basis. Direct expansion gives

    F(χ)=E_ζ exp(V(χ/√3+ζ))
         =1−[4(1−e)/9] (1+P_1(χ))(1+P_2(χ)),
    p_pin=F(0)=5/9+4e/9,        E_χ F=e.                             (11)

The full current χ Gaussian has contact I/2. Independent copies multiply p_pin/e without changing the local bound on p_pin. At e=0 the pinned pressure remains strictly positive but the full partition vanishes. This is compatible with Majorana reality; chosen colour makes (11) a diagnostic at a fixed background, not a claimed gauge-invariant Wilson vertex. If gauge invariance is imposed on the test, use the degree-12 top form T_all=∏ colours T on the entire transmitted spin-color column. It is invariant under adjoint colour rotations (det Ad^4=1), and J-invariant. V=−2^6(1−e)T_all gives p_pin=1−(2/3)^6(1−e) and E_χF=e. Both examples use literal flat conditional modes; neither asserts this coefficient is present in generated Wilson bodies.

An orthogonal detail column with Q=0 yields the independent zero-pinned diagnostic: contact 1/2 and V=−4T give p_pin=0; V=+4T gives p_pin=2. So neither strict positivity nor a factor at most one follows from exact backward transport and evenness alone.

**Locality after averaging.** Let two equally weighted histories carry a shared sign σ=±1. Use disjoint normalized on-site degree-four forms T_x with T_x²=0 and set V_σ=σ ηΣ_x T_x with real η. Both histories satisfy (2) for sufficiently small η with constants independent of volume. Their positive averaging gives exactly cosh(ηΣ_x T_x). The homogeneous degree-eight logarithm is

    (η²/2)(Σ_x T_x)² = η² Σ_(x<y) T_x T_y.                           (12)

No separation decay holds, and its rooted norm grows with V_s. This is a finite positive averaging control, not a claim that the actual Wilson conditional gauge law contains this global sign. It proves a history-wise local bound plus successful integrated pressure does not give the next-stop local activity invoice. That still requires actual gauge conditional mixing/connected support and the rough signed-body price.

### 5. Standalone exact JavaScript replay (Node)

No filesystem or internet required. The loop exhausts seven nonempty polymer supports on three cells with signed rational activities. The degree-four and degree-12 controls use the exact product Wick rule in canonical pair order; no numerical or physical Haar integration is asserted.

~~~javascript
"use strict";
const assert=(b,m)=>{if(!b)throw Error(m)};
const supports=[1,2,3,4,5,6,7], cells=[1,2,4];
const pop=x=>x.toString(2).replaceAll("0","").length, base=128n;
let cases=0, checked=0;
for(let q=0;q<5**7;q++){
  let x=q;
  const vals=supports.map(()=>{const r=x%5;x=Math.floor(x/5);return BigInt([-32,-1,0,1,32][r]);});
  if(cells.some(c=>supports.reduce((z,p,j)=>z+((p&c)?(vals[j]<0n?-vals[j]:vals[j])*2n**BigInt(pop(p)):0n),0n)>base))continue;
  // Z[s] here means physical polymer Z(s) multiplied by base^|s|.
  const Z=[1n];
  for(const s of supports){
    const c=s&(-s); let z=base*Z[s^c];
    for(const p of supports)if((p&c)&&(p&s)===p)z+=vals[p-1]*base**BigInt(pop(p)-1)*Z[s^p];
    Z[s]=z;
  }
  cases++;
  for(const s of supports)for(const c of cells)if(s&c){
    const n=Z[s],d=base*Z[s^c];
    assert(2n*n>=d&&2n*n<=3n*d,"deletion interval at alpha=log 2");
    checked++;
  }
}
assert(cases===10155&&checked===121860,"enumeration count");
// Exact boundary w({c})=±1/2 at alpha=log 2.
assert(128n-64n===64n&&128n+64n===192n,"sharp deletion endpoints");
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const F=(a,b=1n)=>{let g=gcd(a,b);return [(a/g)*(b<0n?-1n:1n),b/g*(b<0n?-1n:1n)]};
const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
const pow=(a,n)=>Array.from({length:n}).reduce(v=>mul(v,a),F(1n));
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const one=F(1n), half=F(1n,2n), third=F(1n,3n);
let wick=0;
for(const pairs of [2,6])for(const d of [1n,2n,3n,100n,1000000n]){
  const e=F(1n,d), a=mul(F(-(2n**BigInt(pairs))),add(one,F(-1n,d)));
  // Coefficients of the product of independent skew pair outputs:
  // per pair E_ζ[P] = (1+P_retained)/3.
  let all=F(0n), pin=one;
  for(let m=0;m<(1<<pairs);m++){
    const coeff=mul(a,pow(third,pairs));
    if(m===0)pin=add(pin,coeff);
    all=add(all,mul(coeff,pow(half,pop(m))));
    wick++;
  }
  assert(eq(add(one,all),e),"full quartic or degree-12 expectation");
  assert(eq(pin,add(one,mul(a,pow(third,pairs)))),"pin");
  if(pairs===2)assert(eq(pin,add(F(5n,9n),mul(F(4n,9n),e))),"quartic closed form");
}
assert(eq(add(one,mul(F(-4n),pow(half,2))),F(0n)),"detail zero");
assert(eq(add(one,mul(F(4n),pow(half,2))),F(2n)),"detail increase");
// Two-histories log: paired site variables have square zero and commute.
for(let V=2;V<=10;V++){
  const vals=[-1n,1n], mu=F(1n,2n), eta=F(1n,17n);
  for(let i=0;i<V;i++)for(let j=i+1;j<V;j++){
    const oneSite=vals.reduce((z,s)=>add(z,mul(mu,mul(F(s),eta))),F(0n));
    const twoSite=vals.reduce((z,s)=>add(z,mul(mu,pow(mul(F(s),eta),2))),F(0n));
    assert(eq(oneSite,F(0n))&&eq(twoSite,F(1n,289n)),"nondecaying log cross cumulant");
  }
}
console.log(JSON.stringify({cases,checked,wickTerms:wick,controls:"all pass"}));
~~~

Independent internal review checked the deletion disks, same-law denominator conditions and the two diagnostic counterexamples, and reran the exact signed-polymer and Wick coefficient replay. The hypotheses on the physical Ward trajectory are not established.

For the backward pinned reference, a deletion vertex is an entire ratio-three block: its contact (M^T M) is not site diagonal inside that block. Site volume in the bound remains valid as a conservative upper bound on the number of deletion vertices.


## Actual conditioned two-step quotient: a volume-uniform connected quartic estimate

Companion to the full-law obstruction and Haar splitting in the preceding two-step sections. This proves a positive supplier for the residual quotient part, at the bare two-step fixed-ratio interface. It uses the literal October gauge kernels and literal centered Wilson–Majorana fermion kernels, with their Branches input, not a model likelihood. No unconditioned complement, arbitrary generated input, ordered coarse-derivative hierarchy, Lean result, milestone, or score is claimed.

### 1. Gauge-fixed actual chart

Use the notation and compact geometry of the companion. Fix \(W=W_*\) or a sufficiently small sup-link neighborhood of \(W_*\); the neighborhood radius will be independent of the torus volume. The two penalties are in a positive compact interval and their inverse temperatures scale comparably with \(\beta\). Both gauge kernel ratios are three. In each centered final cell of side 9, choose a rooted fine spanning tree, entirely inside its cell, using the cell's canonical lifted box. Gauge transform \(U\) to make all these tree links the identity, fixing each final root. Denote the resulting transform of \(V\) by the restriction of the same site transformation to the first-stage roots. No gauge fixing is imposed independently on \(V\).

This is an **exact measure coordinate change**. Choose leafwise tree transport coordinates, given the preceding ancestors. Haar invariance at each step gives product Haar for the tree coordinates (the product site group fixing final roots), all remaining fine links, and all the transformed intermediate links. Conditional on the gauge-fixed quotient links, the orbit coordinate therefore has the product Haar law. Uniqueness follows by propagation from the final roots. This change and conclusion do not need a toron-free assumption. After the change, fix the reference in tree gauge too, and call \(u,v\) the logarithm coordinates centered on its remaining fine links and intermediate links. Use a fixed sufficiently small open rectangular product box in their three real Lie coordinates, with closure in the coordinate chart. Its preimage including all orbit coordinates is the invariant conditioning event. Neither a global gauge-fixing tube nor its weight along the running path is asserted.

At a flat patch the pinned score's Hessian in frame variables is a positive definite multiple of
\[
       \sum_{x,y}|h_x-h_y|^2,\qquad h_{\rm center}=0
\]
after locally trivializing the flat lifted connection. This follows directly from the score's average of \({\rm price}(\exp(h_x-h_y+\cdots))\), whose quadratic term is positive definite on SU(2). The Hessian is uniformly invertible because the patch contains a fixed finite number of sites. The frame minimizer is analytic in near-reference patch links by the finite-dimensional implicit function theorem. It is the global minimizing branch there: any other sequence of minimizers at fields approaching the reference would have a convergent subsequence with the same pinned flat minimizer, contradicting local uniqueness. The strict positive cutoff implies usesMin holds throughout a sufficiently small patch tube. At a constant connector the predictor Hessian in its one link is positive definite, since the weights sum to one. The same argument proves usesBest and its unique analytic minimizer near the reference. In both branches actual tag masses are uniform, and all their predictions coincide. Hence on our box the complete gauge marginal (with only its two link-independent noise constants dropped) is exactly \(e^{-\beta E(u,v)}\), with the actual local analytic predictor in each of the terms of (2). There is no tag-derivative error on the box. All local derivative bounds and radii can be chosen uniformly: patch sizes and paths are fixed, before periodization by the torus; each flat patch is related by pointwise unitary trivialization to the same identity patch. Solid box neighborhoods can be chosen small enough for both patch levels and all links.

### 2. Uniform gauge Hessian at the flat reference

Use Euclidean \(\ell^2\) of Lie coordinates. Identify the tangent link variations with flat-covariant one-cochains, using adjoint transport at the reference. Let \(d_0\) and \(d_1\) map fine and intermediate tangent link variations to their linearized plaquette curvatures. Let \(S_i'\) be the derivative of the straight length-three coarse-link read at its reference and \(P_i'\) the actual analytic predictor derivative. The following are local bounds with constants depending on the fixed finite patches and ratio, not the torus:
\[
 \|(P_i'-S_i')a\|_2\le C_i\|d_{i-1}a\|_2,\qquad
 \|d_1 S_1'a\|_2\le C_0\|d_0a\|_2.                         \tag{8}
\]
For the first inequality, each output bond examines a fixed lifted rectangle that contains both patches and their connector paths. In that rectangle trivialize the flat connection by unitary transports. The derivative of \(P_i-S_i\) vanishes on discrete gradients, since on the exact pure gauge perturbations both predictors are exactly straight. On a finite rectangle all curl-free one-cochains are gradients: integrate the one-cochain along a path from the base of the rectangle and use elementary face commutations to check path independence. Thus the finite linear map factors through the rectangle's plaquette-curl map and has finite norm on its range. Transport back is unitary. Sum the squared inequalities over outputs; each input plaquette occurs in a bounded number of these rectangles, including with multiplicity on the periodic lift. This proves the first estimate uniformly. For the second, the boundary of a coarse plaquette is the perimeter of a three-by-three fine square, so its linearized sum is the sum of its nine transported fine curvatures. The finite range estimates also give uniformly bounded \(\ell^2\) norms of \(S_i'\), \(P_i'\), and \(d_i\).

For a fine tangent \(a\) in cell-tree gauge, the following additional estimate holds:
\[
             \|a\|_2\le C_T(\|d_0a\|_2+\|S_2'S_1'a\|_2).     \tag{9}
\]
Indeed, compare each fine oriented bond \(x\to y\) with the routes from its endpoints to their final roots, on whose tree tangent links \(a\) is zero. If both lifts are in one cell compare to the constant path at the common root; otherwise use the straight length-nine bond between the adjacent final roots. The difference is a closed lifted loop of bounded length inside a bounded rectangle. Decompose it into elementary plaquette boundary moves (permute the signed coordinate steps and cancel inverse pairs). Its linearized loop sum is a bounded number of transported curvatures. Thus each fine bond is bounded by nearby fine plaquette variations and at most one final straight variation, and every term occurs in a uniformly bounded number of bond estimates. Summing squares proves (9). For winding bonds classify the two cells on the lift, even if their final root labels coincide on a small periodic torus; the same counting then includes finite multiplicity.

At the compatible flat reference pair and fixed \(W_*\), the exact quadratic Hessian of the gauge energy is bounded below by a fixed positive multiple of
\[
   \|d_0a\|_2^2+\|b-P_1'a\|_2^2+\|P_2'b\|_2^2,              \tag{10}
\]
where \(a,b\) are arbitrary quotient fine/intermediate tangent vectors. Both the Wilson and noise prices have strictly positive Lie Hessian at identity, the \(k_i\) are positive, and all zeroth-order defects vanish. To see coercivity, put \(r=b-P_1'a\). Then
\[
 \begin{aligned}
 \|d_1 b\|_2 &\le C(\|r\|_2+\|d_0a\|_2),\\
 \|S_2'S_1'a\|_2
     &\le \|P_2'b\|_2+C(\|r\|_2+\|d_0a\|_2),
 \end{aligned}
\]
using (8), \(b-S_1'a=r+(P_1'-S_1')a\), and bounded local maps. By (9), this controls \(\|a\|_2\), and then \(b=r+P_1'a\) controls \(\|b\|_2\). Thus \({\rm Hess}\,E(0)\succeq\lambda I\) for some \(\lambda>0\) uniform in volume. The matrix is finite range in final-cell coordinates and all derivatives up to order three needed here have uniformly bounded rooted row sums (fixed local map and bounded overlap). The same is true after small shifts of \(W\). A coordinate sup radius small enough therefore gives \({\rm Hess}\,E(u,v)\succeq \lambda I/2\) throughout the box and chosen \(W\)-neighborhood, by the uniform Schur estimate on the entrywise Hessian difference.

### 3. The actual fermion body and weighted connected covariance

The actual collapsed \(M=D_W+B^Tc^{-1}B\) is uniformly accretive at the flat pair on \(|m|\le1/839808\) by #157 gap (17); finite-range perturbation in the sup coordinates gives a uniformly accretive box after shrinking its fixed radius. All source-free body factors are retained:
\[
 f_m=\det(c)^{1/2}\frac{\operatorname{Pf}(C_f M)}{\operatorname{Pf}(C_f)}>0
\]
by the original charge and orientation. Thus the **actual conditioned quotient** has scalar potential
\[
             H=\beta E-\log f_m-\log J ,
\]
with \(J\) the original product Haar chart density. The smooth Jacobian log has uniformly bounded diagonal Hessian.

The complete \(\log f_m\) Hessian has a uniform exponentially weighted Schur bound. In fact its nonlocal part is the Hessian of the log Pfaffian:
\[
 \partial_i\partial_j\log\operatorname{Pf}(C_fM)
 =\tfrac12\operatorname{Tr}\big(M^{-1}M_{ij}-M^{-1}M_jM^{-1}M_i\big).
\]
Each \(M_i\) is confined to a fixed cell neighborhood of the link \(i\), with uniformly bounded entries; \(M_{ij}=0\) unless those local neighborhoods overlap. From (7) in the companion, \(M^{-1}_{xy}\) has exponential pointwise decay with uniform constants. Each trace in the second term connects both local neighborhoods with two such kernels, giving exponential decay in their separation. \(\log\det(c)\) itself is fixed-range because \(c\) is a site block matrix. These estimates give the uniform weighted row/column sums by polynomial lattice growth. They hold for the actual body, not an independent reference measure.

Let \(\Delta_\alpha\) be the uniform operator norm of the change \(W_\alpha({\rm Hess}\,H)W_\alpha^{-1}-{\rm Hess}\,H\) for diagonal weights \(W_{\alpha,ii}=e^{\alpha d(i,j_0)}\), uniformly for arbitrary anchor coordinate \(j_0\) (here weight \(W_\alpha\) is unrelated to terminal gauge \(W\)). Finite range and bounded rows give an \(O(\alpha \beta)\) bound for the change in the energy Hessian as \(\alpha\downarrow0\). The body and Haar contributions are uniformly bounded with these weights for small \(\alpha\). First fix \(\alpha>0\) small enough, then \(\beta\) large enough, both independent of volume. The results are \({\rm Hess}\,H\succeq \beta\lambda I/4\) and \(\Delta_\alpha<\beta\lambda/8\).

On this box with reflecting boundary, the weighted differentiated Neumann-generator identity yields
\[
 |\operatorname{Cov}(f,g)|
 \le \frac{8}{\beta\lambda}
      \sum_{i,j}e^{-\alpha d(i,j)}\sup_{\rm box}|\partial_i f|\,
                                                 \sup_{\rm box}|\partial_jg|. \tag{11}
\]
For clarity: solve \((-\Delta+\nabla H\cdot\nabla)u=f-\mathbb Ef\) with Neumann boundary, then \((\mathcal L^{(1)}+\operatorname{Hess}H)\nabla u=\nabla f\). For vector component \(i\), \(\mathcal L^{(1)}\) has Dirichlet boundary on its two coordinate-normal faces and Neumann on the others; it is nonnegative, and conjugation by the constant coordinate weights \(W_\alpha\) changes only the Hessian as above. The inverse has weighted \(L^2\) norm at most \(8/(\beta\lambda)\) by accretivity. Anchoring the weight at each input component gives each inverse coordinate block norm at most \(8 e^{-\alpha d(i,j)}/(\beta\lambda)\). Then \(\operatorname{Cov}(f,g)=\langle\nabla u,\nabla g\rangle\) proves (11). This argument can be stated weakly on the product rectangle (normal and tangential trace conditions are applied per face); smooth functions in a neighborhood of the closed box suffice for the applications. Complex bilinear covariances obey the same absolute bounds.

### 4. Rooted sum for the quotient quartic

Write \(\bar q_I\) for a quadratic coefficient of the exact Haar-projected full Gaussian exponent at two endpoints \(I=(x,y)\), after the exact quotient-coordinate change. A derivative at link coordinate \(i\) satisfies
\[
       |\partial_i\bar q_I|
       \le C e^{-\mu(d(x,i)+d(y,i))}                           \tag{12}
\]
for a fixed \(\mu>0\). Indeed \(\partial_iM^{-1}=-M^{-1}M_iM^{-1}\) has precisely two decaying factors from the bounded neighborhood of \(i\). The derivative of any \(B,c^{-1}\) endpoint factor is supported in a bounded neighborhood and obeys the same bound after weakening the constant. Pure contact terms without \(M^{-1}\) are local. The fixed local orbit factors are color rotations at the original source endpoints, independent of chart coordinates; Haar averaging their entries preserves the bound with uniform dimensional constants. Thus for every fixed positive source radii \(\rho_x\) and \(h\) with uniform upper bounds, and \(\kappa<\min(\mu,\alpha)\), both
\[
 \sup_i\sum_I \rho_I e^{\kappa\tau(I\cup\{i\})}
                              \sup|\partial_i\bar q_I|,\qquad
 \sup_x\sum_{I\ni x}\sum_i \rho_I e^{\kappa\tau(I\cup\{i\})}
                              \sup|\partial_i\bar q_I|
\]
are uniformly finite by (12) and polynomial volume growth; \(\rho_I\) includes the assigned \(\rho\) or \(h\) at each endpoint. At a fixed root in \(I\cup J\), expand (11) for the pair \(\bar q_I,\bar q_J\) and use
\[
 \tau(I\cup J)\le \tau(I\cup\{i\})+d(i,j)+\tau(J\cup\{j\}).
\]
Sum first at the second link using the summable \(e^{-(\alpha-\kappa)d(i,j)}\), then use the first-root derivative norm. Interchange \(I,J\) if the root is in the second coefficient. Therefore in the actual conditioned quotient law
\[
  \left\|\tfrac12\operatorname{Cov}_{\rm quotient}(\bar q,\bar q)
            \right\|_{\rm endpoint\;rooted,\kappa}
                            \le C_\kappa/\beta,                \tag{13}
\]
uniformly in the torus geometry. This includes every \(\eta,\chi\) degree at total degree four of the bare blocked Gaussian; complete original and generated source contacts are not discarded. Its companion Haar correction is exactly the part bounded by (6) in the other note, and demonstrably does not vanish at weak coupling. The present argument does not bound the mass or complement of the box for a physical growing-volume trajectory, or the higher cumulant and ordered coarse-derivative conditions needed for universal W5 iteration.

Independent internal review checked the exact product Haar chart, uniform local Stokes coercivity, reflecting mixed form domain and rooted endpoint sum. The covariance identity is interpreted in the weak form with normal-zero boundary; corners create no integration-by-parts term.
