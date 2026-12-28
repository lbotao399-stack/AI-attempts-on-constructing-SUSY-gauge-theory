# P09: local weighted transport with the complete contact, and a thermal reset obstruction

Human operator: Guo Shaoyang. Authors: OpenAI ChatGPT, GPT-6 Astra Pro, primary agent and separately tasked thermal_contact and local_intake agents. Independent internal AI reviewer: scope_review, identified in the companion review. This is not external human or cross-family review.

Task: bounded companion to #143 (cliff40-09), #119 and PRs #243/#235; Wilson–Majorana, unchanged C15. Existing owners Renko6626 and Li Botao retain their tasks. Branch: shaoyang-susy-pro-20261201-p09. Scientific edits are restricted to new shaoyang_p09-prefixed files in the declared task directory, plus its required generated research-index row because that directory is not yet on input main. No score, ownership, shared coordination file or other author's proof is changed.

## 1. Inputs, exact contribution and boundary

The input main is e071c72aa4c73ff5faa50a160e38365ca1f70cc9. Read-only open inputs are PR #243 at abf5b2098c5330b456ee9c666d705f27b8fcaca4, PR #235 at 2130484b4ffcb66a13801dd4f1ea8966e6c2182e, and the latest #208 at d8b4dd8430cbbebfbaece117da1ca0e9651dc38e. These are evidence pins, not an assertion of merged acceptance. The frozen criterion is n1/milestones/catalog.md at b1ad828db63243a62941cc7416fe970710ffc654, C15: the complete physical step, all next-input hypotheses and original source normalization in the same regulator.

Specific source conventions:

- Main n1/research/october_recovery_20261125/15_majorana_block.md and verify_majorana_block.py: centered all-shortest-path \(Q\), coefficient \(L^{-2}\) on \(L^4\) sites, actual thermal seam; ordering \(((x\,3+c)\,4+s)\), \(\gamma _0=\operatorname{diag}(1,1,-1,-1)\), \(C_{03}=1,\ C_{12}=-1,\ C^{-1}=-C\).
- Main conditional_measure/odd_ratio_and_complex_tube.md, equations (2), (6), (7), (10), at a901387556ac578738baa8c5e0c5360bcc865656: physical kernel and complete source/interaction identity.
- W5 gauge/complete_grassmann_cluster_bounds.md, equations (2), (4), (41), at 8014eea95b68db9e201be6f1b2e8929e86e68a15: original complete coefficient norm, ordered jets and the still conditional physical supplier.
- #243 shaoyang_marked_tower.md: the full unnormalized two-step mark and all denominator responses. We use its identity, rather than claiming a new convolution theorem.
- #208 marked_pfaffian_chart.md and root_fixed_source_slice.md: original primitive supports, chart guards, covers and joint warning prices. Their complete-source admission is not assumed proved by the bare scalar result.
- Original October source yang-mills-group/OpenAI-YM-20261028 at 3456e5e75cf8d4cd558955a5c7638fba2d68f464, actually read: YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Intake.lean and Weaving.lean; YM/Push/ABSOLUTE_SUMS/Mixed.lean and Buy.lean.

The first attempted route, admitting the missing contact as an unchanged small regular activity, fails at fixed physical radii (§7). The second route keeps it as an exact local linear operator. Its full matrix, exact induced coefficient norm, ordered-jet price and conditional support payment are proved below. The thermal calculation supplies an actual Wilson counterexample to resetting this contact, including original fine-source, mixed-source and scalar factors.

This proves a **local contact part of a marked Intake test**, not the original scalar Intake instance or the complete W5 supplier (41). The interacting mark, actual rough normalized denominator and connected summation remain separate inputs. In particular #144 remains separately owned.

## 2. Exact two-step kernel with its matrix contact

Let the successive odd ratios be \(L_1,L_2\ge3\), and \(n_j=12V_j\). Keep the actual compact fields, all path averages and thermal signs. Write \(Q_1:0\to1,\ Q_2:1\to2\). The original physically normalized kernels are
\[
B_j(\chi_j,\chi_{j-1})
=L_j^{-n_j/2}
\exp\!\left[-\frac{L_j}{2}
 \left(\chi_j-\frac{Q_j\chi_{j-1}}{\sqrt{L_j}}\right)^T
 C_j\left(\chi_j-\frac{Q_j\chi_{j-1}}{\sqrt{L_j}}\right)\right].
\tag{1}
\]
Each integrates to one in its retained variable under the original \(d_{C_j}\). Every \(Q_j\) is spin trivial, so it intertwines the corresponding \(C_j\).

Set
\[
P=\frac{Q_2Q_1}{\sqrt{L_1L_2}},\qquad
R=\frac1{L_2}I+\frac1{L_1L_2}Q_2Q_2^T,\qquad A=R^{-1}.
\]
Direct Berezin convolution gives
\[
\int d_{C_1}\chi\, B_2(\xi,\chi)B_1(\chi,\lambda)
=\frac{\operatorname{Pf}(C_2)}{\operatorname{Pf}(C_2A)}
 \exp[-(\xi-P\lambda)^TC_2A(\xi-P\lambda)/2].
\tag{2}
\]
The prefactor in (2) is required. It follows either by completing the intermediate square and its Pfaffian, or by the finite Berezin transform: the means compose and the covariances add as \(L_2^{-1}I+(Q_2/\sqrt{L_2})L_1^{-1}(Q_2^T/\sqrt{L_2})\). Both sides integrate to one, fixing the scalar. The positive real matrix \(R\) is invertible on every compact field; no inverse of the incoming fermion precision or body is used.

Define a comparison kernel with the **same mean \(P\)** but reset covariance \(R_0=(L_1L_2)^{-1}I\). Its omitted matrix is
\[
\Delta=R-R_0=\frac{(L_1-1)I+Q_2Q_2^T}{L_1L_2}.
\tag{3}
\]
At curved fields this comparator is not silently identified with the actual fresh all-shortest-path \(Q_{L_1L_2}\). At flat fields the two path averages agree, including the thermal signs (§6).

### Actual locality on compact fields

Distinct centered \(Q_2\) rows read disjoint intermediate cells. Therefore
\[
Q_2Q_2^T=\bigoplus_x(\Gamma_x\otimes I_{\rm spin}),\quad
\Gamma_x=L_2^{-4}\sum_{y\in B_2(x)}
\Pi(x\leftarrow y)\Pi(x\leftarrow y)^T.
\]
Every \(\Pi\) is the literal average of signed orthogonal transports on all shortest paths. The center term is \(I_3\), and each average has norm at most one. Hence, even at rough compact fields,
\[
L_2^{-4}I_3\preceq\Gamma_x\preceq I_3,\qquad
c_*I_3\preceq\Delta_x\preceq L_2^{-1}I_3,\quad
c_*=\frac{L_1-1+L_2^{-4}}{L_1L_2}.
\tag{4}
\]
This is a local **color matrix**, not its trace or a scalar. Its support includes every link on every path read by \(Q_{2,x}\), in both orientations, including seam signs. Under a root gauge transformation it conjugates in color, so the full contact operator below is gauge covariant in the original basis.

## 3. Complete marks and the actual conditional law

Keep the lawful pure-gauge density \(r_0\), original October kernels \(K_1^g,K_2^g\), and their \(r_1,r_2,P_1,P_2\) as in #243. The entire incoming factor is \(\Psi_0(U,\lambda;\eta,J)\), with every interaction, odd source, commuting source and contact. The exact physical output is
\[
H_2(W,\xi;\eta,J)
=\int P_2(dV|W)P_1(dU|V)
   \int d_{C_0}\lambda\, B_{21}(\xi,\lambda;U,V)\Psi_0(U,\lambda;\eta,J).
\tag{5}
\]
Multiplication by \(r_2(W)\) recovers the original two gauge integrations because the intermediate \(r_1\) cancels. No Pfaffian-modified density is asserted to satisfy the unchanged Rep; G36 is respected.

Introduce a final diagnostic probe \(\zeta\), distinct from the original \(\eta,J\), solely as an invertible encoding of all retained coefficients:
\[
\mathcal F F(\zeta;\eta,J)=\int d_{C_2}\xi\,e^{\zeta^T\xi}F(\xi;\eta,J).
\]
At each fixed \(U,V\), the complete output with covariance \(R\) satisfies
\[
\mathcal FH_R
=e^{-\zeta^TRC_2^{-1}\zeta/2}
\int d_{C_0}\lambda\,e^{\zeta^TP\lambda}\Psi_0.
\]
Consequently, with \(\kappa_\Delta=e^{-\zeta^T\Delta C_2^{-1}\zeta/2}\),
\[
H_R=\mathcal C_\Delta H_{R_0},\qquad
\mathcal C_\Delta=\mathcal F^{-1}M_{\kappa_\Delta}\mathcal F .
\tag{6}
\]
This is division free and valid coefficientwise in saturated sectors. It is **not** multiplication of the field polynomial \(H\) by \(\kappa_\Delta(\xi)\). The original fine-source contacts and shifted interaction remain inside \(H_{R_0}\). Since \(\Delta\) depends on \(V\), (6) stays inside the outer integral (5).

The intermediate scalar \(h_1(V)\) must accompany its normalized full polynomial \(E_1=H_1/h_1\). The value of a Berezin transform at zero is the integral over the retained field, not its body at \(\xi=0\). Thus \((\mathcal FH)(0)\) cannot replace the body used in #243. Normalized kernels preserve the integrated partition; they need not preserve \(H(0;0,0)\).

For clarity, when the incoming Gaussian completion is nonsingular, its full source formula has
\[
M_A=D+P^TAP,\quad D_A=A-APM_A^{-1}P^TA,\quad
a_A=\frac{\operatorname{Pf}(C_2)}{\operatorname{Pf}(C_2A)}
\frac{\operatorname{Pf}(C_0M_A)}{\operatorname{Pf}(C_0)},
\]
\[
H_A=a_A e^{-\xi^TC_2D_A\xi/2
 +\eta^TFM_A^{-1}P^TA\xi
 -\eta^TFM_A^{-1}C_0^{-1}F^T\eta/2}
\left\langle e^{-W(\lambda'+M_A^{-1}P^TA\xi-M_A^{-1}C_0^{-1}F^T\eta;\eta,J)}
\right\rangle_{M_A}.
\tag{7}
\]
Equation (6), unlike (7), needs no inverse \(M_A\) or nonzero body.

## 4. Exact local weighted operator price in the original norm

Retain the W5 coefficient norm (2), with prescribed field weights \(h_i>0\) and all original source radii. At one output site write \(u=\zeta_0,\ v=\zeta_3,\ w=\zeta_1,\ z=\zeta_2\), each with its three colors. The physical \(C\) gives
\[
\kappa_{\Delta,x}=\exp(u^T\Delta_xv-w^T\Delta_xz).
\]
For arbitrary positive probe weights \(r_i\), define
\[
S_{ab}(\Delta_x;r)=
\sum_{\substack{I,J\subseteq\{0,1,2\}\\|I|=|J|}}
|\det(\Delta_x)_{I,J}|
\prod_{i\in I}r_{ia}\prod_{j\in J}r_{jb}.
\]
There are \(1+9+9+1=20\) minors in each sum. Exterior determinant expansion in the two disjoint spin pairs proves the exact identity
\[
|\kappa_{\Delta,x}|_r=S_{03}(\Delta_x;r)S_{12}(\Delta_x;r).
\tag{8}
\]
No color diagonalization, source deletion, radius adjustment or triangle estimate is used in (8).

In the original \(C\) convention the finite transform sends each retained monomial to its complementary probe monomial, up to a sign of modulus one. Thus
\[
|\mathcal FF|_r=\left(\prod_i r_i\right)|F|_{1/r}.
\]
Choosing the **exact dual weights** \(r_i=h_i^{-1}\) cancels this factor between input and output in (6). Therefore
\[
\|\mathcal C_{\Delta,x}\|_{h\to h}
=\tau_x(h):=S_{03}(\Delta_x;1/h)S_{12}(\Delta_x;1/h).
\tag{9}
\]
The upper inequality follows from the coefficient algebra multiplication bound. Equality is attained by the saturated twelve-variable retained monomial, whose transform is a nonzero constant. The spectator \(\eta,J\) coefficients are unchanged, so the same bound applies to the complete original source norm, including saturation.

For uniform \(h\), positivity (4), principal minors and column exterior products give
\[
(1+c_*/h^2)^6\le\tau_x(h)
\le(1+\sqrt3/(L_2h^2))^6.
\tag{10}
\]
For the upper bound, for each column subset \(J\),
\(\sum_I|\det\Delta_{I,J}|\le\prod_{j\in J}\sum_i|\Delta_{ij}|\);
then use \(\sum_i|\Delta_{ij}|\le\sqrt3\|\Delta\|_2\).
For the lower bound retain only principal minors in each sum:
\(S\ge\det(I+\Delta/h^2)\ge(1+c_*/h^2)^3\).

At flat fields, thermal signs included, \(\Gamma_x=I_3\) and \(\Delta_x=I_3/L_2\). The sharp price is
\[
\tau_x(h)=\prod_{c=0}^2
 \left(1+\frac1{L_2h_{c0}h_{c3}}\right)
 \left(1+\frac1{L_2h_{c1}h_{c2}}\right)
=(1+1/(L_2h^2))^6
\tag{11}
\]
in the equal-weight case. This positive price is unavoidable for an unrestricted complete coefficient input.

### Coefficientwise suprema and ordered jets

The sharper upper bound (10) is pointwise, or a supremum of the whole norm. W5 (4) instead sums coefficients **outside** the Healthy/direction supremum. For that convention use the safe minorwise bound
\[
\bar\tau_0=P(1/(L_2h^2))^2,\qquad P(t)=1+9t+9t^2+t^3.
\tag{12}
\]
This distinction prevents exchanging separate suprema with a matrix norm.

There is also an explicit ordered-jet invoice without differentiating any hard flag. A raw path in \(Q_2\) has length at most \(\ell=2(L_2-1)\); a term in \(\Gamma_x\) has at most \(2\ell\) link factors. If each actual left tangent in the adjoint representation on those reads has norm at most \(a\), the derivative in any ordered list of \(r\ge1\) tangents obeys
\[
\|\partial_{A_r}\cdots\partial_{A_1}\Delta_x\|_2
\le (2\ell a)^r/(L_1L_2).
\tag{13}
\]
Expand the derivatives over the link-factor positions, preserving every order within each factor; at most \((2\ell)^r\) terms occur, and all undifferentiated compact transports have norm one. A reverse link is differentiated as its actual inverse. This proof includes repeated links and noncommuting tangents.

For the factorial-normalized W5 jet convention, set
\[
d(t)=L_2^{-1}+\frac{e^{2\ell a t}-1}{L_1L_2}.
\]
Multilinearity of a \(k\)-column determinant and Hadamard imply that its \(r\)-th ordered derivative divided by \(r!\) is bounded by \([t^r]d(t)^k\). Assign each labelled derivative to one column, preserving its sublist order; there is no additional \(k!\). Consequently a sufficient complete coefficientwise jet price through order \(q\) is
\[
\bar\tau_q
=\sum_{r=0}^q[t^r]P(d(t)/h^2)^2
\le P(d(1)/h^2)^2.
\tag{14}
\]
The variable \(t\) only books the derivative majorant. It changes no physical source radius. If one uses #243's distinct squarefree jet labels instead, their coefficients have no \(1/r!\); the corresponding matrix majorant uses
\(L_2^{-1}+[\prod_j(1+2\ell a_j t_j)-1]/(L_1L_2)\).
The two conventions must not be mixed.

For the actual polynomial direction bound in the original fundamental/colorMat norm, a safe choice is \(a=2\,\mathrm{threshold}(1+d_x)^{\mathrm{power}}\), using \(\|\operatorname{ad}A\|\le2\|\operatorname{colorMat}A\|\); \(d_x\) is the maximum distance from the common anchor to a read edge. If an application has already quoted adjoint tangent norms, no second conversion is applied. The proof needs the same common unmasked germ for the other input coefficients. Smoothness of these contact polynomials does not certify that germ or any moving hard-flag derivative for the entire marked activity.

For the contact's own analytic extension, if every oriented complexified link on its paths has norm at most \(1+\epsilon\), then \(\|\Gamma_x(z)\|\le(1+\epsilon)^{2\ell}\). In (12)–(14) one may replace \(d(t)\) by
\[
d_\epsilon(t)=\frac{L_1-1+(1+\epsilon)^{2\ell}e^{2\ell a t}}{L_1L_2}.
\]
Transpose and algebraic reverse links are retained; no positive-semidefinite statement is asserted at complex fields. This is a contact-only common analytic germ, not admission of the other marked coefficients.

## 5. A local marked Intake test, with explicit support payment

Let a complete supported marked polynomial \(F_\Omega\) be given **before** conditional integration, on an actual original chart. Keep all its gauge reads, root tensor data, hard flags, original source supports and existing coverage constraints. Let \(S\) be its retained sites. Applying \(\mathcal C_\Delta\) only requires the factors at \(x\in S\); factors at other sites act as the identity on a polynomial independent of those fields. Enlarge \(\Omega\) to \(\Omega^+\) by every actual \(Q_{2,x}\) path read, and by whatever primitive/seed collars its original chart locality proof requires. No endpoint-only support is substituted.

The proved local estimate is
\[
|\mathcal C_\Delta F_\Omega|_{h,\rho}
\le\left(\prod_{x\in S}\tau_x(h)\right)|F_\Omega|_{h,\rho},
\tag{15}
\]
with (12)–(14) providing coefficientwise uniform/jet versions. At a common anchor the original factorial-normalized Leibniz rule also bounds the product with the input jet norm.

Write \(n_B=(2B+1)^4\), \(c_B(\Omega^+)\) for the original connected \(B\)-ball cover number. Since \(S\subseteq\Omega^+\), \(|S|\le n_Bc_B(\Omega^+)\). For a uniform valid price \(\tau\), a sufficient value-level support reserve is
\[
\delta_{\rm contact}=n_B\log\tau,\qquad
e^{b c_B(\Omega^+)}|\mathcal C_\Delta F_\Omega|
\le e^{(b+\delta_{\rm contact})c_B(\Omega^+)}|F_\Omega|.
\tag{16}
\]
For original coefficientwise jets replace \(\tau\) by the appropriate \(\bar\tau_q\). The incoming estimate must already use the enlarged support and common anchor; (16) does not pay the enlargement for free.

This supplies a concrete extra clause for a marked Intake attached to the original lawful pure-gauge Rep:

1. The actual complete chart expansion and its old scalar weights/flags remain exact.
2. Apply \(\mathcal C_\Delta\) to the **entire product in each merged support component**, before integrating its primitive variables. Then use (15) or its jet version on that component.
3. Pay all \(\Omega^+\) reads, the new \(\delta_{\rm contact}\), and the input activity price at the stronger exponent. Mixed.Accounts.pays uses the original head exponent \(b+2\,\mathrm{reservePoly}+\mathrm{reserveTree}\); contact reserve is additional, not a reuse of either existing reserve.
4. Retain the actual common joint-warning event and original compulsory covers. The contact estimate is pointwise on compact fields and introduces no independent alarm probability. Integrating it against the original joint primitive measure uses only the norm triangle inequality. Only genuinely disjoint complete primitive supports justify the original factorization.
5. Form the actual normalized ratio afterwards, with its original augmented denominator and all its jets.

These are sufficient tests conditional on the old complete marked suppliers. No claim is made that their actual calendar allocation satisfies (16). In particular, a bare scalar chart result alone does not supply clause 1 for the full interacting polynomial.

The order in clause 2 is essential. Take two individually even marks \(F=\chi_i\eta_1,\ G=\chi_j\eta_2\), with \(i,j\) a contact pair. Each has zero internal contraction, but \(\mathcal C_\Delta(FG)\) contains a nonzero \(\eta_1\eta_2\) term. Thus
\[
\mathcal C_\Delta(FG)\ne(\mathcal C_\Delta F)(\mathcal C_\Delta G).
\tag{17}
\]
The verifier retains all exterior signs. Assigning the contact separately to each mark misses this term even when neither mark is discarded.

For ordered output jets, #243's exact quotient recurrence still applies after all these operations. With \(N_I\) the complete numerator coefficients and \(D_I=\operatorname{body}N_I\),
\[
R_\varnothing=N_\varnothing/D_\varnothing,\qquad
R_I=\bigl(N_I-\sum_{\varnothing\ne J\subseteq I}D_JR_{I\setminus J}\bigr)/D_\varnothing.
\tag{18}
\]
This requires \(D_\varnothing\ne0\); the unnormalized identities (5),(6) do not. At rough fields neither a reference-cover inverse nor a uniform relative denominator bound follows from (15). Correlated score sums and forced restoration are not replaced by this local estimate.

## 6. Exact thermal and non-scalar Wilson witnesses

### 6.1 Thermal retained, fine-source and scalar differences

Use actual flat links on \(36^4\), spatially periodic and temporally antiperiodic, with two centered \(L=3\) blocks \(36^4\to12^4\to4^4\). These sizes have the period-four divisibility; they are not claimed to meet the large-\(B\) October calendar.

The spatially constant subspace reduces \(D,Q,Q^T\). Keep all time sites, all spin and color coordinates; use normalized spatial constants. Then \(Q=E/\sqrt L\), where \(E\) is the signed incidence of \(t=LX+r,\ |r|\le(L-1)/2\). Centered base-\(L\) expansion gives \(E_2E_1=E_9\), including every winding sign. In four dimensions \(Q_2Q_1=Q_9\) and \(Q_2Q_2^T=I\).

Let \(T_N\) be the forward signed shift, \(T_N^N=-I\). The \(\gamma_0=+1\) precision is \(D_+=(1+m)I-T_N^T\), and \(D_-=D_+^T\). The exact rational block map is
\[
D_{\rm out}=LI-E[D+E^TE/L]^{-1}E^T.
\tag{19}
\]
At \(m=0\), antiperiodicity makes \(D\) invertible. Writing \(S_N=(I-T_N)^{-1}\), direct summation gives
\(QS_NQ^T=LS_{N/L}-(L-1)I/2\).
Thus, for the actual two steps and fresh ratio-nine kernel,
\[
D_{\rm seq,+}=I-T_4^T,\quad
D_{\rm reset,+}
=\frac{21I-36T_4^T+18(T_4^T)^2-9(T_4^T)^3}{17}.
\tag{20}
\]
Their diagonal precisions are \(1\) and \(21/17\). The normalized retained Gaussian coefficient of \(\xi_{t,c,0}\xi_{t,c,3}\) is minus that precision. The sequential-minus-reset coefficient is therefore exactly \(4/17\). These \(\xi\)'s are the normalized spatial-constant sector variables, not a single original spatial-site coefficient.

Independently, (3) gives an on-site difference \(+1/3\) in the new final-probe \((c,0),(c,3)\) coefficient on the **full** flat thermal lattice. The covariance identity
\[
D_{\rm seq}^{-1}-D_{\rm reset}^{-1}=\tfrac13 I
\tag{21}
\]
holds wherever the free inverses exist. The verifier checks the full rational temporal matrices also at \(m=1/58320\), inside both the ratio-three \(1/108\) and ratio-nine \(1/29160\) sufficient bare signed windows.

At \(m=0\), in the complete 4-spin/3-color spatial-constant sector:

| Quantity, with the original convention | Two physical steps | Fresh reset kernel |
|---|---:|---:|
| Retained diagonal precision | \(1\) | \(21/17\) |
| Scalar Pfaffian prefactor | \(1\) | \((17/81)^6\) |
| Original fine-source center contact at zero retained field | \(56/81\) | \(248/459\) |
| Original mixed fine-center/retained-center coefficient | \(5/9\) | \(44/51\) |

The scalar is a reducing-sector factor, not the full lattice Pfaffian. These different original-source coefficients verify that the result is not solely an artefact of adding the diagnostic probe.

### 6.2 Actual color contact that no scalar can represent

In a centered ratio-three cell, keep the AP seam and set all links to identity except \(0\to e_0\), with adjoint rotation
\[
R_{\rm link}=
\begin{pmatrix}
29/45&-4/9&28/45\\
28/45&7/9&-4/45\\
-4/9&4/9&7/9
\end{pmatrix}.
\]
It is an actual \(SO(3)\) adjoint of an \(SU(2)\) link, with axis \(v=(1,2,2)/3\), cosine \(3/5\) and sine \(4/5\). For an endpoint with temporal offset \(+1\) and \(k\) nonzero spatial offsets, the fraction of shortest paths using this link is \(u=1/(k+1)\), with multiplicity \(\binom3k2^k\). Since \(\sum_k\binom3k2^ku(1-u)=17/3\),
\[
\Gamma_x=I-\frac{68}{1215}(I-vv^T),\quad
(\Gamma_x)_{01}=\frac{136}{10935},\quad
(\Delta_x)_{01}=\frac{136}{98415}.
\tag{22}
\]
The exact original-basis coefficient in the contact factor \(\kappa_{\Delta,x}\) of
\(\zeta_{x,0,0}\zeta_{x,1,3}\) is \(136/98415\).
Any scalar multiple of the identity contact predicts zero. The verifier computes all 81 signed shortest-path averages directly, and all 400 nonzero coefficients of this actual local contact polynomial. This compact one-link example is not asserted to satisfy a specific shrinking Healthy threshold.

## 7. Two interface failures, and what the alternative still costs

**Unchanged small regular allowance.** Literal October Intake.cap requires its original scalar Rep and regular allowance \(\mathrm{incomingE}=\beta_F^{-11/10}\). Suppose a proposed complete-source extension puts \(\kappa_{\Delta,x}-1\) into that same vanishing allowance, at fixed \(L_1,L_2\) and prescribed nonzero radii. Already at flat thermal fields its exact probe norm is
\[
\prod_c(1+r_{c0}r_{c3}/L_2)(1+r_{c1}r_{c2}/L_2)-1>0.
\]
In original field-operator norm the residual has the same formula with \(r_i=1/h_i\); its norm is \(\tau_x(h)-1\). It cannot be bounded by \(C\beta_F^{-11/10}\) with fixed \(C\) as \(\beta_F\to\infty\). This refutes that proposed small-activity embedding, not original scalar Intake or full C15. Keeping the exact operator (6) is the independent alternative.

**A fixed support reserve is not automatically enough.** At flat fields take a nonwrapping native \(B\)-ball \(Y\) and its saturated monomial \(F_Y=\prod_{x\in Y,c,s}\xi_{xcs}\). It is even and gauge invariant. Every local norm bound is attained, so
\[
\frac{|\mathcal C_\Delta F_Y|_h}{|F_Y|_h}
=\tau(h)^{(2B+1)^4}.
\tag{23}
\]
In the supported-activity convention retaining label \(Y\), \(c_B(Y)=1\). Any universal same-\(h\) estimate using only an extra support exponent \(\delta\) must pay
\(\delta\ge(2B+1)^4\log\tau(h)\).
Thus (16)'s volume-per-ball cost cannot be silently replaced by a \(B\)-independent constant on the unrestricted complete coefficient class. This is an operator-class counterexample; it does not claim that the actual interacting trajectory generates the saturated coefficient with arbitrary size. Special structure or an exactly retained contact reference might reduce the cost for that trajectory, but needs its own estimate.

The remaining useful quantitative question is now explicit: for the actual changing \(L_1,L_2,B,h\), original direction weights and full merged source activities, can a permissible fresh reserve pay (14)–(16), or can an exact contact reference be coupled to a better relative interaction bound? The actual rough denominator and the joint forced/score sums must still be supplied under the same physical law. No choice of a new smaller auxiliary probe radius is allowed to answer this question.

## 8. Verification, reproducibility and handoff

The companion verifier uses only Python standard-library rational arithmetic. It checks thermal seams and centered composition, exact Schur matrices at zero and positive mass, scalar Pfaffian normalization, original fine and mixed sources, the actual 81-offset colored cell, full twelve-variable contacts, exact weighted minor/dual norms, cross-mark contraction and the negative reset/scalar shortcuts. The receipt records the actually executed commands and outputs. An independent reviewer separately derives the thermal recurrence and replays the final verifier.

No GPU, Haar quadrature, Lean build or continuum extrapolation is used. Analytic statements are the displayed finite-algebra identities, compact matrix/derivative bounds and conditional support inequality; program passes only certify the finite examples they execute.

The original owners, regulator, source normalization and frozen criterion are unchanged. This branch asks for review of the bounded contact result and thermal obstruction. It does not close #143/#119, replace #144's connected proof, or request a scientific score change. The draft PR records full input/output SHAs and any remaining integration gates.
