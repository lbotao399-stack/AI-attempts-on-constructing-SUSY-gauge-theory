# Independent scope review of signed transport and local variation

**Reviewer** — independent GPT-6.3 Astra AI reviewer, separate from proof writer, same model family, no maintainer or grading authority.

**Frozen object** — PR #1589, commit `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_signed_transport_and_local_variation_20261229`, tree `daf56f277eadd0d247704f720c088a2d54c92790`. All relative paths below refer to that tree. A module name abbreviates `XuGap/<name>.lean`. Prefixes G and F in source keys refer to the rows of `Gaussian/SOURCES.tsv` and `Field/SOURCES.tsv`, respectively. I used only files at the frozen commit for the content checks.

**Verdict** — ACCEPT within the stated finite and conditional scope. No blocking mathematical error found within those limits. The two documentation fixes in §6 do not change the mathematics.

**Method** — static review, with no independent Lean compilation or axiom replay. I checked the statements, hypotheses and proof arguments against their intended uses. I distinguish the available Lean statements, additional written arguments and physical inputs. Earlier reviews and reported runs do not establish the mathematical judgments here.

## 1. Finite signed windows

**Accept** the finite real estimates of `19/README.md:9–168` and the analytic refinements of `Gaussian/README.md:7–113` for the specified fixed data.

* **What is frozen.** Fix $K\ge0$ for the indicated inverse column bounds and $k,u>0$ for the common band $k^{-1}I\preceq C_s\preceq u I$. Fix the selection, common active projection, embedded distinct real reads, patches and channel-weighted affine data before integrating. In `Sprint19FiniteColumns:19–60,122–155,177–193` the sum over rows includes crossings, and only inactive diagonal coordinates receive the identity. The mean pairs the unsymmetrized column with the source. Write the zero-extended column error as $e_i^{\rm col}$. The resolvent in the order $D_P^{-1}(D_P-D_A)D_A^{-1}$ needs just the center A column and all P columns. It gives $\|e_i^{\rm col}\|_1\le K^2\epsilon_i$. Pair with $j_P$ and use the A column on $j_P-j_A$. Symmetrization contracts the Frobenius norm, since the restricted row sum of squares is bounded by $\|e_i^{\rm col}\|_1^2$ by injectivity. This proves the two squared bounds $c,m$. Expanding the Gram change as $P^T(P-A)+(P-A)^T A$ for the projected arrays gives $2Ld_i$ in the notation of `Sprint19AffineRows:19–39,66–109`. The offset decomposition uses the P coefficient on the offset change, so the A offset bound is needed precisely where the linear coefficient changes. Invertibility and the joint spectral band remain inputs. Positivity of individual patch matrices alone does not prove this band.
* **Scale and joint law.** G.Gaussian 30–37, 51–59, 106–137, 162–207 gives $g=y^{-1/2}$, the innovation covariance $yC/a$ for the positive reference, and the complex residual factors. Thus a common relative $x$ entails $Z_A-Z_P=-\sqrt y(m_A-m_P)$ and covariance $C/a$, where here $a=\operatorname{Re}\beta>0$. A physical displacement is multiplied by $\sqrt a$ before whitening. `Sprint19WindowPrice:19–34,66–98` and `Sprint19RegisteredWindow:56–95` rescale the budget only. As a check, with $a=y$, $C=1$ and displacement $1/\sqrt y$, on the negative half-line the ratio to the zero-mean law is at most $e^{-1/2}$. Also opposite off-diagonals $\pm1/2$ give the same individual marginals by a coordinate flip but opposite order of the two densities on the two sign regions (`Sprint19ScaleWitness:65–97`, `Sprint19JointWitness:38–54,75–104`). Neither example needs a lattice realization.
* **Divergence and signed change.** Let $p,q$ denote the two positive normalized densities pulled back to a common history with Lebesgue coordinate marginal. The translated Gaussian MGF yields the full second moment about an arbitrary center. Subtracting the two cross-log readings cancels both log masses, leaving $2J=\langle Q_P-Q_A,C_A-C_P\rangle+a\Delta m^T(Q_A+Q_P)\Delta m$. Both inverse factors together cost $k^2$ and the mean term costs $2akm$. Cauchy–Schwarz with $2(p-q)^2/(p+q)\le(p-q)\log(p/q)$ gives $\|p-q\|_1\le\sqrt J$, with no extra factor of two (`Sprint19Gaussian:23–44,98–144`, `Sprint19JointEntropy:41–72,95–120`, `Sprint19Precision:31–36,95–129`). Off disagreement, subtract $2pq(F-G)/(p+q)$ from $pF-qG$ to obtain $(p-q)(pF+qG)/(p+q)$. On disagreement use the two native norms. The cost outside the retained overlap integral is at most $\sqrt{(J/2+p(D)+q(D))(\int p\|F\|^2+\int q\|G\|^2)}$. This also covers zero moments (`Sprint19SignedTransport:36–48,68–114`, `Sprint19History:19–47,71–83,111–124`, `Sprint19HardDecisions:31–44`).
* **Same record.** `Sprint19SignedRoster:19–30,57–77,91–116` restores an accepted value and zero on rejection. Even absence tests enter $D$. Distinct occurrence indices must encode multiplicity and the raw values must encode the ordered word. The finset of tests and commutative sum cannot infer that encoding. `Sprint19WeightedWindow:21–35,50–78` explicitly supplies the same physical record and tags to both maps. The quantitative roster wrappers ask for measurable answers per query. The more general `compare_hard` needs only measurable $D$. `Sprint19PhysicalWindow:32–58` and `Sprint19RegisteredWindow:22–48` take arbitrary maps on one history. Matching compressions can even use different row spaces, and the exact-equality test additionally assumes almost-everywhere agreement of decisions and accepted values. For instance an extra offset on a zero row changes the action constant without changing either compression or source. Use exact identities as physical integrals only with positive coupling, genuine inverses, integrability and complete target spaces.
* **Conditioning.** With $H_s=U^TQ_sU$ the free mean solves $H_s\mu_s=U^TQ_s(m_s-s_0)$. The residual is $Q_s$-orthogonal to all free increments. Its energy remains in the held density and its phase. The positive normalized density formula at every $s_0$ supplies no conditional law for tags at exceptional slices. For example with unit variances, correlation $r$ and one held value $h$, the free mean is $rh$ even when both full means vanish. This tests the sign and necessity of the residual term in `Sprint19HeldSlice:83–100,111–141`, `Sprint19HeldPrice:54–85,101–144` and `Sprint19HeldRead:23–40,58–85`. The second inversion gives the stated $u^4 k^4 c$ bound, and applying the free covariance to the difference equation costs $u^2$ in the squared drift.
* **Growth.** For the main theorem let $0<b\le a$, $d$ be the free dimension and $w_s=\exp(-(a-b)E'_s/2)$. The whole maps must satisfy $w_A\|F\|,w_P\|G\|\le M$ almost everywhere and $\min(w_A,w_P)\|F-G\|\le N$ off $D$ almost everywhere, with $M,N\ge0$. For second moments, squaring the envelope shifts $a$ to $b$ at exponent $(a-b)/4$. For first moments the exponent is $(a-b)/2$. Dilation costs $(a/b)^{d/2}$ in either integral. The first-moment comparison uses both disagreement probabilities at $b$, the second-moment comparison at $a$. The centered cross-log estimate and Frobenius pairing bound the real log mass difference. Splitting first at the smaller density, then at the smaller damping factor, controls the signed accepted difference even when only its damped norm is bounded (`Sprint19QuadraticWeight:25–50,69–74`, `Sprint19LogMass:36–37,58–73`, `Sprint19TiltedPrice:43–46,73–90,111–117`, `Sprint19TiltedHistory:18–21,43–54`). The range $\alpha<1/2$ requires the other stated hypotheses. At equality an envelope saturated on a positive-dimensional free space can have infinite integral.

**Paper only.** In `Gaussian/README.md:48–78`, $W_s=Q_s^{1/2}UH_s^{-1/2}$ is an isometry. Thus $H_P^{-1/2}(H_P-H_A)H_A^{-1/2}$ has Frobenius norm at most $k\sqrt c$. Its squared norm equals the sum of $\lambda+1/\lambda-2$ over relative eigenvalues. This dominates the sum of squared logs and proves $\Lambda_*=k\sqrt{dc}/2$, also in dimension zero. Subtraction using $r_A-r_P=U(\mu_A-\mu_P)-(m_A-m_P)$ gives the **plus** covariance corrections in both normal equations. Each energy then costs at most $k(\sqrt m+\sqrt c\|Q_s r_s\|)^2$ with the opposite residual. For lines 80–113, use one right-half-plane branch and the same $\beta$ for both normalized free factors. Along the real interval between the two $t_s$, the modulus of the exponential is bounded by that at the larger endpoint. Multiply its difference by the map at that endpoint and charge the other term at the smaller weight. This proves the $|\lambda|$ cost even for $b=a$ with nonzero imaginary part. Include the complex free factor exactly once. Fixed positive growth can cost exponentially in the free dimension.

**Physical boundary.** G.Functional 93–100, 124–154, G.F3 5–11, 41–43 and G.Gaussian 210–235 require a shared numerical A trial, frames, actual oriented link arguments, paths, hard tests, supports, histories and tails. Equal relative coordinates do not equate links with different base fields. Uniform estimates over the selected records, any change of kernel or held law, denominator and ordered limits remain external. I checked the affine formulas as stated against the frozen Spin Gaussian interface. The linked November PDF itself is outside this frozen source check (G.NovPin 14–17).

## 2. Ordered CAR, moving columns and repair

**Accept** the per-history algebra of `28/README.md:3–22`, `28/PROOF.md:5–79` and `Contacts/README.md:5–50`. Its physical interpretation uses the following qualifications.

1. The reference is filled on plus. In the two-slot check $X_1=a_2^\dagger$ and $D_1|12\rangle=-|1\rangle$. Hence $X_i\Omega_+=0$ and the vanishing rule is on the **bra** for $D_i$. This agrees with G.Words 55–75, 134–139 as corrected by G.Erratum 1–8. The canonical removal has an antilinear vector argument, so the linear pairing uses a dual row (`28/SOURCES.tsv:22–23`, CarBasis 46–64 and CarFields 17–35). In `Sprint28ChiralSlots:15–39,87–115,122–156` the canonical CAR, filled/empty bra laws and the block, skew and diagonal conditions are supplied. The rotated plus basis and the actual spin-blind action are physical identifications. No nonzero overlap is required.
2. Moving $D_j$ left through two ordered rows produces $x_{2j}X(x_1)-x_{1j}X(x_2)+D_jX(x_1)X(x_2)$. In general the deletion sign is $(-1)^{m-r}$ by suffix length, and moving the surviving $X(k)$ back to that position cancels the sign. Reversing the incoming pair retains its internal scalar. For the uncentered source the contraction is $-(C^{-1})_{ji}$ before the field phases. The coefficient calculation is unphased. Any conversion to physical fields must follow G.Words 77–99 and G.Chain 74–111, 118–155, including the odd intermediate convention and unequal births. The reversed probe in `Sprint28IncomingCAR:32–53,59–75,89–94` yields right multiplication. The external marks come first in G.Retained 16–37 and G.Moving 90–109. Interchanging the blocks at one letter in each gives a minus sign, consistent with `Sprint28MovingColumn:58–91` and `Sprint28MarkedOrder:17–43,56–77`.
3. A conjugate imaginary pair has zero trace. For the real skew frame, plus reordering leaves the negative transpose, equal to the same matrix as on minus. Neither observation disposes of general off-diagonal chirality blocks (`Sprint28FrameBlocks:16–48,74–83`). With fixed waves, simultaneous endpoint transformations and compatible root frames, the pullback has derivative $bR-Gb$. In the product rule the two intermediate actions cancel. In `Sprint28ChainResidual:14–33,57–72`, arbitrary supplied tangents leave the measured action, root action, column defect and ket defect. `Sprint28MarkedOrder:87–90` requires the drift to vanish on each measured occurrence. In the three-slot test in Contacts 26–27 the constant rows still give $\langle0|a_1a_3a_1^\dagger a_3^\dagger|0\rangle=-1$. Thus fixing labels alone fails. Varying weights, profiles and one-link changes with fixed later data have separate terms.
4. The full product at positive support can be varied by changing every corresponding hybrid copy while keeping the decisions fixed. The open neighborhood follows from finitely many admitted hybrids and local rank constancy. G.Startup 51–85, 216–250, G.Rotation 76–96 and G.Words 197–213 give the wedge identity and its derivative, without unitarity of the projected rotation. This identifies a contribution to the restored vector. It gives no estimate for a derivative of an individual exceptional entry. For column covariance I used the simultaneous frame law and the raw fine tree-gauge convention (G.Repair 127–150, 174–206, G.Integrand 35–60, G.Bands 50–59).
5. For one projection, $H(1-H)=0$ kills the output mixed scalar. Two interchanges commute the even graph through arbitrary projected words (`Sprint28ProjectedPair:13–30,43–65`). Two distinct projections can fail already at $H_1=0,H_2=1$. The graph subtraction lemma alone cannot select the sign. G.Determinant 107–147, G.Stationary 64–91 and G.Integrand 63–96 give $Y,C_s:(\operatorname{ran}H)\to\ker H$, zero on the complement, on the compatible invertible branch. Their pairwise products vanish, so $(1+Y-C_s)(1+C_s)=1+Y$. A matrix sending the first occupied basis vector to the second gives $e_1+e_2$ in particle-hole order and $e_1-e_2$ in reverse. This is a paper check using the physical exterior representation. The ordered incoming $M,1-M$ contractions, scalar and singular undivided branch remain.

**Accept conditionally** the A-history estimates in `28/PROOF.md:81–105` and `Contacts/README.md:52–95`.

* `Sprint28RepairWindow:16–20,30–37,64–73` requires the unchanged-link implication, integrability, support and deterministic envelope and price data. It supplies the finite union bound. G.Repair 14–33 and G.Startup 26–30, 216–229 justify the implication with $t_N\le t_{\rm rep,N}$. For a failed ordinary square, each of its four distinct vertices is a flagged **site**. G.Startup 290–304 budgets one failure per four sites. G.Sites 29–36, 92–116 marks distinct sites in a shared group. G.Retained 89–106 and G.Variation 58–120, 230–253 allow four prescribed site probes on this A ensemble. The intersection can be larger than the failure event, which is the correct direction. Repeated site or seed probes must be merged. No independence or selection of a free random witness is used.
* Keep every possible square in the deterministic window. Radius growth requires the actual schedule (G.Bands 323–334, G.Step 213–230, G.Variation 144–166). The $q_0^n+nq_0^{n-1}$ derivative bound from G.Rotation 103–120 survives the two endpoint counts and a sufficiently small exponential weight. This permits a deterministic bound before probing. Fixing the first measured hit removes the bond sum by exponential summability. A surviving adjoint costs the **individual** column bound of G.Variation 403–434. With $j$ survivors, the no-hit word length is $m+2-j$, and a unit-volume count of order $M^4$ leaves the respective powers $4,3/2+\delta,-1+2\delta$ for $j=0,1,2$. The first-hit term instead uses $mA_\infty$. At fixed period, level and list lengths, the four-site factor $e^{-4S_N^{3/2}}$ beats fixed powers of $y$ but is $M^{-o(1)}$. For a delayed polylogarithmic window this proves decay for the two survivors with $\delta<1/2$ and for the bounded first-hit term. The one-adjoint and two-$X$ bounds remain insufficient at unit weights. These are upper bounds for repair-supported terms. They supply neither a lower bound nor an estimate under P or a tilted Gaussian law.

## 3. Two hits and one untouched axial bilinear

**Accept at the stated microscopic start**, with the common fitted massless adjoint SU(2) half-overlap, four antiperiodic spin axes, periodic links, trivial imposed center, fixed selected period and observing level, fixed lists and the analytic hypotheses of the sources. Here $a=a_N$ denotes **spacing**, and $O_*(a^q)$ allows $a^{-\epsilon}$ loss for every $\epsilon>0$. Write $K=C^{-1}$ for the inverse charge matrix in the contact formulas and $A=KB_N(v)$ in the fixed-link calculation. The bounds apply before projecting the common history. Overlap of the two physical supports is allowed.

### The square and the means

In `30/README.md:9–48` and `Field/README.md:84–104` the complete-line $p=\|T\|$ weights the variance, while the microscopic mean uses the **empty** coordinate. This distinction follows from F.Squares 37–76, F.Variation 50–96 and F.Local 59–73, 97–109. Each plus-minus block may be treated separately since the four neutral skew blocks span that sector, and the color-summed empty mean vanishes sitewise by symmetry (F.Spin 81–91, F.Matching 117–136, F.Bilinear 60–72). This does not give a vanishing reading on every history.

For opposite chirality the sign in F.Squares 161–197 gives $F_iG_j\le pH_{ij}$ for **all** $i,j$. The product of the two weighted single sums bounds the square of the weighted diagonal by Cauchy–Schwarz. It is at most $pJ$, with no factor counting sites. Substituting in F.Squares 218–275 and squaring gives
$$
 \|T_B\|^2\le 2p\big(\operatorname{Re}p_{B\bar B}+(2+C^2)J\big).
$$
The partner word keeps its order. At $p=0$ the same inequality forces zero without division. F.Variation 305–348 estimates the **integral** of the signed reading and the double sum, with color sums taken for both complete pairs, including coincidences. Taking its absolute value inside the integral would lose precisely the cancellation needed here.

`Sprint30AxialSquare:14–38,44–46,75–86`, `Sprint30HistoryTransfer:16–18,52–77,95–119` and `Sprint30AxialRegister:19–50` prove the finite implications. The cross identity, positivity and field bound of Squares and the two signed and joint budgets enter as data. The register links the weight and vacuum norm but does not construct the physical history or those estimates. Integrating the weighted Young inequality at $r=a^3$ gives the stated factor $a/2$ after division by the single positive $\mathcal Z$. Equivalently the paper Cauchy–Schwarz bound costs $O_*(a^{q/2-1})$ for a weighted second moment $O_*(a^q)$. The two correlated signs at $q=2$ give product one (`Sprint30TwoContacts:90–95`). Separate centering cannot improve this threshold.

### Equation assignments

**Accept** `30/README.md:50–81` and `Field/README.md:106–113`. The combined equation correction removes the self form (F.Contacts 45–85, F.LocalPairs 58–79). F.Bilinear 110–130 and F.Hits 76–126 supply the positive half form. Swapping two distinct odd tags and transposing the skew $K^TB_NK$ produce two minus signs. Thus the half disappears with a transpose color pairing and the site power is $a^{1+3/2+3/2}=a^4$. Only the remaining field receives the centered two-letter minus. See `Sprint30OrderedRows:15–20,32–64,79–83`.

The same-site dot product of the two equivariant local columns is a fixed-stencil singlet with polynomial value bound, including the rank convention. Extract the bounded deterministic profiles and subpower factors. F.Local 192–251, 474–525 bounds the extracted mixed number by $O(Q^3a^4)$ and each single remainder by $O(Qa^{14/5})$. Together with the mixed remainder this gives $O(Q^3(a^4+a^{28/5}))$ with subpower $Q$. This intermediate estimate yields $O_*(a)$ for $(R_A-m_A)T_B$. The weaker headline $a^{5/2}$ would give only $O_*(a^{1/4})$. In `Sprint30AxialRegister:63–71` and `Sprint30TwoContacts:21–33` the variance bound is a premise and $m$ is supplied. For the same unit frame the dot product is one almost everywhere by F.Frame 50–66. The fluctuation vanishes but the mean can survive with the additional selection and profiles of F.Bilinear 232–251 and F.Unit 20–40. Nothing here removes $m_AT_B$ against a general history test.

For **exactly two axial fields, two local equations, no ordinary labels and empty auxiliary output**, F.Comparison 75–115 gives weight two and hence only a number for the joint correction. It has no hit slot. There is no remaining source for the two equation tags except the two same-field assignments and the distinct-hit assignment. The two proper-sublist subtractions cannot multiply because they reuse the same tags. Each distinct hit leaves a centered row with weight $a^{5/2}$. F.Local 88–96, 465–472 at $l=2$, $j'=0$ applies to the whole ordered row sums. This proves $O_*(a^{4/5})$ after subtraction. The addition in `Sprint30TwoContacts:66–76` assumes the three component budgets. The unsubtracted estimate concerns the modulus of the integrated empty reading **without** a history test. The means then multiply zero vacuum readings. This argument does not bound the absolute history integral of the unsubtracted coefficient.

### A local equation and a raw auxiliary hit

**Accept** the assignment in `30/README.md:83–114` and `Field/README.md:115–135` under the stated step hypotheses. By F.Raw 56–84, 130–141, 157–180 and F.Transport 62–82, 106–131 the raw factor has a separate exterior copy until identification, with the same draws. Multiplying an already occupied slot can give zero while multiplication by its independent copy survives. For a clover, $e/a$ has site size $a^{1/2}/g$ up to the allowed weights and spin rotation. Use F.Paired 50–101, 109–161 with one external label, empty active list and both copies on the same draw. Its **second** estimate directly yields $\mathcal I(|e|^2p)=a^2 O_*(M^{-2})=O_*(a^4)$. The outer $a$ then gives $O_*(a^2)$ for $aeT_B$. This only estimates the specified assignment. At fixed output dimension the additional pure auxiliary half form has entries of order $O_*(a^{-4}a^5)$ by F.Column 403–434.

The extension beyond clovers is a **written first-step argument**. F.Stencil 20–70 lists ordinary letters, bilinears and singlets. The external adjoint slot needs an extra check. The contracted color is invariant before output extraction. On the union of protected regular non-tree arguments in the original link variables the Borel factors are constant under the derivatives. The Jacobian cancels on returning, leaving the degree-twelve score estimate. Shared smooth calls use these same variables. Frozen and forced arguments keep their actual tests. F.Stencil 77–178, F.Local 192–251 and F.Transport 192–322 allow the enlargement by the path windows and the second moment on either of two paths, with the other summed at order zero. There is no extra ordinary send or pairing of the external copies. At fixed degree these costs enter once in the first-step subpower constant, with the prescribed delays of F.Step 127–164. This use would fail for unbounded-range stencils, a lost protector, a differentiated rank choice or a newly selected schedule lacking those bounds.

After the first step, positive external degree excludes an extracted number. The even ordinary parity singleton needs the singlet cancellation **before** taking absolute values. The identity value is an invariant adjoint vector and a constant infinitesimal one-form is pure gauge on the lift (F.Transport 133–177, 374–434). With one child count per root the powers are $4-9/2+1/2=0$ and $4-5+1=0$. The sole joining already includes children. Divide the single recurrence by $K_i=\prod_{r<i}c_r$ and the double one by $K_i^2$ to get the allowance $K_i^2[v_0+(iq+1)u_0^2]$. F.Paired 196–249, 293–345, 365–380 supplies the pre-ratio condition, subpower products and fixed-level terminal argument. The restored squared unit is $a^3 H_t^{-1}=a^4/a_t$. `Sprint30ExternalCopies:13–35,40–61,81–95`, `Sprint30AxialRegister:82–90` and `Sprint30TwoContacts:42–55` check the powers, recursion and transfer **given** the initial, propagation and restoration bounds. In particular the hypothesis `he` still carries the terminal physical estimate. Neither the overlapping first push nor the full physical reconstruction follows from the discrete recursion alone.

## 4. Spectators and the fixed-link obstruction

**Accept** `30/README.md:116–146` and `Field/README.md:5–82,137` as a restriction on the stated identity and a test of its variation. A complementary physical insertion in a summand and a separated spectator in FE (18) play different roles.

* F.FE 178–191, 216–231, 420–444, 494–546, 572–582, 620–630 requires separation of $W$ from both supports, including read margins. The variation acts on the full corrected product. Each nonempty contact subset leaves its prescribed complement, and the even-row mean from (14b) is distinct from the elementary double-hit mean. The measured-word transfer occurs after the limit. F.Gluino 115–138 allows link-dependent tests to meet the fixed-link gluino row because it differentiates only the letters. It still deletes physical letters. For the odd current and $b\ge1$ bilinears in the local subset, the scalar is forbidden and $7/2\le w'\le w'+n'\le9/2-b$ by F.Columns 47–68 and FE (18). Equality forces $b=1,n'=0,w'=7/2$ and no other deficit. `Sprint30OrderedRows:90–93` proves the integer implication. The complementary list is unrestricted by this counting argument.
* F.FE 125–151, 335–346, 357–365, 494–510 and F.Gluino 97–106 allow the literal weight-four row after nonzero rescaling. Its own deletion is already subtracted. The odd multiplier sign cancels the field-to-operator minus. The skew derivative produces $B_{k\delta}$, hence the on-site coefficient $g\lambda(KB)_{\beta\delta}$ for $\alpha\ne\delta$. A nonzero entry of $K^TBK$ in row $\beta$ forces that row of $KB$ nonzero by skewness of $K$. `Sprint30FreeDiagonal:13–53,64–96` and `Sprint30FieldEquation:12–34,51–69` cover the grid and coefficient implication for $n>1$ with the stated matrix and nonzero hypotheses. They do not evaluate the occupied reading. Indeed its same-site pair vanishes at identity, by reflection.
* **Paper check of (C).** On the even antiperiodic grid, F.AP 31–37, 102–106, F.Symbol 78–92 and F.Words 77–99, 123–133 give the centered pair $\operatorname{Pf}(CD)G$, $G=(D^{-1}-1)K$. For the interior neighbor, the sine term of the $e^{-ik_\nu}$ transform gives $-d_\nu\gamma_\nu$ in $(1-D)_{xy}$, while the opposite displacement gives $+e_\nu\gamma_\nu K$ in $G_{yx}$. The spin transpose contributes $G_{xy}^T=-G_{yx}$. The scalar part drops out in opposite chirality. The two minus signs leave $+d_\nu e_\nu\gamma_\nu A\gamma_\nu K$, with three colors and the factor two in (16). An appropriate spin entry exists since $A$ reverses chirality and the other matrices are invertible. The two-site bumps here depend on the cutoff.
* **Paper check of (C1)–(C2).** On a reference axial axis $A=z_N\gamma_\mu\gamma_5$ by F.Bilinear 232–241, F.Matching 77–115, 145–162 and the charge and permutation hypotheses of F.Spin 81–113. This uses the cited symmetry assumption, including the qualification at F.Spin 93–96. At constant second profile, independent reflections remove odd and mixed directions. The four equal coefficients sum to $\lambda$ since $|s|^2=(R-w)(R+w)$, and $\sum_\nu\gamma_\nu A\gamma_\nu=2A$. Thus the factor is $\lambda/2$. For even $n\ge4$, $\langle|s|^2\rangle=2$ and $2R(R+w)\le196$ give $\lambda\ge1/98$. The AP mesh bounds $\|G\|$ by $O(n)$. F.Wilson 24–54 gives the geometric ratio $48/49$. A term of degree $j$ after multiplication by the Wilson matrix has range at most $2j+1$. A fixed positive margin to $h-1$ leaves an exponentially small tail, so $n e^{-c/a}$ tends to zero. F.U01 75–85 permits one fixed nonzero spin entry. The resulting variation is nonzero with the same compact profiles at each sufficiently fine cutoff. Continuity and F.Gauge 22–50 give a positive absolute integral there. This proves no uniform lower bound, signed average, separate convergence or survival after the contacts.

F.JointLimits 86–108 places the general joint prescription at a retained start. The bounds above give no general transfer to that start, to several untouched fields or to separate continuum Ward and anomaly coefficients.

## 5. Frozen inventory and reproducibility

The tree contains 57 regular files. I checked all nine Markdown files, six source registers, the lock, declaration table, verifier and 39 Lean files (38 proof modules and one import). I recomputed the Git blob and directory IDs, checked the frozen tree listing and compared the source hashes and project imports with `sources.json:1–313`. All 39 are reachable from `XuGap/SignedTransportAndVariation.lean:1–5`. The 323 distinct literal axiom queries match `declarations.tsv:2–324` as name and **query module** pairs. There are 218, 64 and 41 queries in the three groups. A separate scan of explicit top-level statements found 243 theorems, all queried. The remaining 80 queries are for other declarations. The 32 explicit Sprint30 definitions, structures and abbreviations without their own query are outside that count. The table is not an enumeration of every generated declaration.

The digests of the source lock, verifier and sibling Lake manifest match `REPLAY.md:20–28`. The reported 39/323 run and 323-name reimport in `REPLAY.md:3–18` are **reported evidence**. The directory contains no raw public check log or archived run receipt to compare with the corresponding hashes. `verify.py:59–111,138–177,189–204` checks the locked files, project closure, diagnostic output and the three allowed axioms during a full run. Its explicit-library branch at lines 121–135 relies on externally established dependency provenance. A recorded executable digest is not enforced by the version test. I made no independent binary or dependency attestation.

The companion review inventory records frozen paths, line ranges, Git blob IDs and SHA-256 digests. Rows marked as digest checks carry no mathematical judgment. The six upstream inventories contain 166 entries on 79 distinct paths. I compared their blob and SHA-256 fields against the matching paths **at this frozen commit**. All but two paths match, including the mathematical sources used above. The six references to the progress scorecard and `Field/SOURCES.tsv:32` to the milestone ledger are pinned to the earlier revision printed in the inventories and differ from this snapshot. That is a version distinction. It does not establish an incorrect historical digest. I made no historical checkout or historical revalidation. Neither file supplies a mathematical premise.

Static reproduction from the repository root uses these read-only commands.

```sh
repo=.
c=5fa31f37472214c21bc8ca203415ab587ebfae4b
p=n1/research/mass_gap_signed_transport_and_local_variation_20261229
git -C "$repo" show --no-patch --format='%H %T' "$c"
git -C "$repo" show --format='' --raw -t -r --no-abbrev -m "$c" -- "$p"
git -C "$repo" show "$c:$p/30/README.md" | nl -ba
git -C "$repo" show "$c:$p/XuGap/Sprint30AxialRegister.lean" | nl -ba
python3 -I -B - "$repo" "$c" "$p" <<'PY'
import csv, hashlib, io, json, re, subprocess, sys
repo, c, p = sys.argv[1:]
def read(f):
    return subprocess.check_output(["git", "-C", repo, "show", c + ":" + f])
def oid(kind, b):
    header = kind + b" " + str(len(b)).encode() + bytes([0])
    return hashlib.sha1(header + b).digest()
files = set()
def tree(path):
    entries = []
    for name in read(path).decode().splitlines()[2:]:
        child = path + "/" + name.rstrip("/")
        if name.endswith("/"):
            mode, key = b"40000", tree(child)
        else:
            files.add(child)
            mode, key = b"100644", oid(b"blob", read(child))
        entries.append(mode + b" " + name.rstrip("/").encode() + bytes([0]) + key)
    return oid(b"tree", b"".join(entries))
assert tree(p).hex() == "daf56f277eadd0d247704f720c088a2d54c92790" and len(files) == 57
def sha(f):
    return hashlib.sha256(read(f)).hexdigest()
def rows(f):
    return csv.DictReader(io.StringIO(read(p + "/" + f).decode()), delimiter="\t")
assert sha(p + "/sources.json") == "e938db220e761561420e84b127d3695f19c53efe22b55b52c522e07d339abc92"
spec = json.loads(read(p + "/sources.json"))
assert {v["path"] for v in spec.values()} == {f for f in files if f.endswith(".lean")}
checks, seen, todo = [], set(), ["XuGap.SignedTransportAndVariation"]
decl = {}
kinds = {}
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    s = spec[m]
    b = read(s["path"])
    assert hashlib.sha256(b).hexdigest() == s["sha256"]
    lines = b.decode().splitlines()
    deps = [x.split()[1] for x in lines if x.startswith("import XuGap.")]
    assert deps == s["imports"]
    todo.extend(deps)
    names = [x.split()[2] for x in lines if x.startswith("#print axioms ")]
    assert len(names) == s["prints"]
    checks.extend((x, m) for x in names)
    scope = []
    for line in lines:
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        if line.startswith("end ") and scope and scope[-1] == line.split()[1]:
            scope.pop()
        hit = re.match(r"^(?:noncomputable )?(def|abbrev|theorem|lemma|structure) (\S+)", line)
        if hit:
            key = ".".join(scope + [hit[2]])
            assert key not in decl
            decl[key], kinds[key] = m, hit[1]
assert seen == set(spec) and len(seen) == 39
assert sorted(checks) == sorted((r["declaration"], r["module"]) for r in rows("declarations.tsv"))
assert len(checks) == len(set(x for x, m in checks)) == 323
queried = dict(checks)
thms = {k for k in decl if kinds[k] in ("theorem", "lemma")}
assert len(thms) == 243 and thms <= queried.keys() <= decl.keys()
assert len(decl) == 355 and sum(decl[k] != m for k, m in checks) == 51
refs = [r for d in ("19","28","30","Gaussian","Contacts","Field") for r in rows(d + "/SOURCES.tsv")]
assert len(refs) == 166 and len({r["path"] for r in refs}) == 79
diff = set()
for r in refs:
    blob = read(r["path"])
    if oid(b"blob", blob).hex() != r["blob"] or hashlib.sha256(blob).hexdigest() != r["sha256"]:
        diff.add(r["path"])
assert diff == {"n1/milestones/ledger.json", "n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md"}
print(len(files), len(seen), len(checks), len(thms), sha(p + "/verify.py"))
print(sha("n1/research/mass_gap_formal_20261227/lake-manifest.json"))
PY
```

## 6. Decision and corrections

**No blocking issue within scope.** The U16 application still requires complete same-record A/P registration, matching of all held and negative tests, the P estimates, control of the remaining signed motions, normalization and long tails on one selected trajectory. The U12 application still requires the untouched mean against general tests, the other output assignments and the full local Ward, mixing and anomaly estimates. No assertion of failure of those stronger results follows from this review. Independent compilation remains a separate check.

Two editorial fixes can be applied directly.

1. In `README.md:20` use “The declaration list maps each checked name to the module issuing its axiom query.” In 51 cases `Sprint19PhysicalWindow:81–131` queries a name defined elsewhere. For instance `Band` is defined in `Sprint19Precision:31–36` and queried in `Sprint19PhysicalWindow:81`.
2. In `Field/README.md:40,135` replace the three undefined register keys `FieldLean`, `RegisterLean` and `CopiesLean` with `../XuGap/Sprint30FieldEquation.lean:12–69`, `../XuGap/Sprint30AxialRegister.lean:79–102` and `../XuGap/Sprint30ExternalCopies.lean:25–100`, respectively, relative to the Field note.
