# Original low singleton fit and transport: explicit algorithm and the remaining selection issue

December 28 research only. This follows the signed finite lower Ward comparator and undivided finite gauge assay. Its purpose is to separate three questions: the finite fit, the singleton numerical transport, and the non-effective subsequence/physical-source selection. It does not change the actual Common physical trajectory or evaluate its interacting ratio.

## 1. Literal finite original scalar fit; no new Common target

Use the original AP trajectory overlap_antiperiodic_common_dec25.md, blob 7b906167516995dad0b39bbe0d74309ae5ea4eb4 §1(1), and its exact AP adaptation in overlap_antiperiodic_hierarchy_dec25.md, d952bce1348f10fc89a440d6ccea41c82a26e0b8 §3 (wave, trajectory, periods and target). Use the actual fixed-ratio overlap_occupied_trajectory_dec24.md, 861e6c03a5bd8857304e336f339076d1115f7b58 (3)–(6). This requires the original actual \(L,h,x,n_0,x_*\), period and depth, including the chosen collar slope \(\kappa\). At finite cutoff the equations are
\[
 \beta_j=\beta_{j+1}+m_j-\Delta_j(\boldsymbol\beta),\qquad
 m_j=u_{g,j}+u_{f,j},\qquad
 \beta_t=\Phi_\delta(\boldsymbol\beta)_t
       =c_t+\delta+\sum_{j<t}\Delta_j(\boldsymbol\beta),
 \quad c_t=x-\sum_{j<t}m_j,\quad\delta=x_*-x .
\]
Here \(m_j\) is the stationary increment, not a fermion mass. The physical bare parameter is \(\beta_{\rm bare}=\beta_N-2\kappa\) with zero mass. The trial updates compute \(\Delta_j\) at the trial vector and on precisely the actual stationary histories, fixed choices, signed masks and fitted wave rules, before forcing adjacent coupling equations. The trial updates are not individually the consecutively fitted physical integrations until the fixed-point equation is solved.

The original theorem gives \(|\delta|<r_0/8\), \(r_j=x_j/(1+\log x_j)^{30}\), the map into the declared closed disks, and sup-norm contraction \(k\le1/400\) (Trajectory (5),(6)). This is already an explicit algorithm if the actual reset/one-step operator can be numerically evaluated:
\[
 \hat b^{\,0}=\boldsymbol c,\qquad
 \hat b^{\,n+1}=\widehat{\Phi_\delta}(\hat b^{\,n}).
\]
At each trial compute the signed \(\Delta_j\) array intervals using the genuine original finite-history unmarked integrator, the actual trial coupling and wave solve, not a leading-order \(\Delta_j=0\) approximation. If \(\hat b^{\,n}\) is in the prescribed disks and \(\|\Phi_\delta(\hat b^{\,n})-\hat b^{\,n}\|_\infty\le e\) is certified, the actual fixed point lies within
\[
                   \frac{e}{1-k}
\]
in sup norm. This follows directly by inserting the true fixed point into the contraction inequality. The inner range margin \(r_t-[r_0/8+(r_t-r_0)/4]\ge3r_t/4\) permits interval errors small enough to keep the numeric iterates strictly in the prescribed domain. A certified error in the input \(\delta\) is included in the same residual interval, or in the exact response bound of (6). If one uses approximate iteration with uniform errors \(e_n\) the usual telescoping bound is \(k^n\|\hat b^0-b\|+\sum_{i<n}k^{n-1-i}e_i\); it does not amplify by the number of omitted fine levels without control.

Now use overlap_schedule_common_dec26.md, c07cdcd69795530093b3566ba10ce8640ca61923 (1)–(3),(12)–(13) and overlap_schedule_step_dec26.md, 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 (5),(8)–(10). The new increasing Common schedule is chosen in that theorem with \(L(j)=L_1^{k(j)}\), matched original bare spacing and exact same bare \(\beta_N^1\). Its terminal value at the coarse reference is not stipulated to equal a separately chosen \(x_*\). The algorithm must therefore feed the certified *same original bare* value into the actual Common decreasing integration and record the resulting fitted \(\beta_s,z_s\), unmarked arrays and normalized steps. Do not rerun a second independent target fit or substitute a leading perturbative scalar. Step (10) is an equivalent certificate if started from the actual terminal value produced by this common history; it is not authorization to impose a new finite normalization.

The wave parameter is the scalar fit with the original AP momenta and fixed test (AP Hierarchy §3). For the actual numerical finite program the wave zero must be evaluated with its own analytic error interval, not set by the flat leading response. Its original uniqueness/strict response bounds permit a certified scalar root solve once the interval derivative and actual sign bracket are supplied. The exact mask/graph/scalar history must be that of the admissible step, as in Integrand (1) and Step (5); no derivative of a hard test or retuning of the physical gauge law is involved.

## 2. Bare low singleton initializations and exact finite reading structure

Use Fields 62a24320746e84e9a011578754baed6f9886bbbd §1(1)–(5) and Columns 0af3494e8e99bbc22130965f8848da43fbe0af50 §§1–4(1)–(10). For the weights needed here the literal invariant radial-jet dimensions are
\[
          V_3:6,\qquad V_{7/2}:24,\qquad V_4:85=21+64 .
\]
Indeed \(V_3\) is a same-site color-contracted exterior spin pair (antisymmetric 4 by 4 slots), \(V_{7/2}\) curvature times spin (6 two-form components times 4 spin components), and \(V_4\) the symmetric square of the six curvature components (21) and the two spin slots with one derivative (4 choices of derivative times 4 times 4). Gauge-invariant color contraction at these weights is the unique adjoint color bilinear. The ordered spin derivative slot includes all 64 components, with the other derivative placement obtained by the literal odd swap of the two factors. There is no EOM quotient imposed in constructing any of these readings. The complete even profile space through order four has \(85+6\cdot4=109\) coordinates; the odd through \(7/2\) has 24. Keep all of them (charge and inversion optionally split whole invariant blocks). No higher singleton field or new multiple-label source reading is required to compute these low columns. The unmarked map still contains its full originally admitted field/graph/packing degree orders.

At the actual bare start use exactly the raw Fields (4) stencils with no mask (Columns §1): color-contracted \(h_N^{-2}XX\), \(h_N^{-1}t_N^{-1} FX\), \(t_N^{-2}FF\), and \(h_N^{-2}X\nabla X\), including the prescribed clover, covariant centered difference and literal source order. These are finite stencils, not new nonlinear fits. Choose the actual fixed Fields Lemma 2 right inverse in the originally specified invariant coordinate conventions. It can be instantiated by evaluating its required finite radial Taylor tests (3) on these stencils, solving the finite onto linear map by certified row reduction, and applying the literal signed-group average of (5). The diagonal radial principal evaluations are the multilinear coefficients stated in the original proof; lower readings vanish exactly. At these weights, the displayed degrees and invariant color tensors reduce the top map to the explicit canonical clover/slot/derivative jet coordinates, independent of unknown interacting expectation values. For the present O and Y full isotypic blocks there is no lower field/profile alias: O is entirely curvature quadratic, Y entirely two-spin derivative, the vector profile block is orthogonal. This does not justify replacing an unspecified earlier raw right-inverse choice by a different prescribed operator scheme. Use either the actually frozen right inverse or separately prove equality under a zero-reading start change, as in §5. The observation here identifies the concrete raw stencil initialization, not the continuous physical chirality of those bare columns.

For a weight \(w\) and fixed level the original numerical reading pairs \((w',\alpha)\) are \(P_{w'}(\ell^{[\alpha]})\) through \(w'+|\alpha|\le w\), with \(\rho_s=b_s^2a_s\) exactly as Columns (1), not a physical smearing width. The singleton raw \(D_N^{(w)}\) is the prescribed single-label column with these identity/zero readings. It acts on the original smooth profile at its center. At a retained start the actual measured raw stencils and masks must be used instead, never the bare initialization on a nonbare interacting ket.

## 3. Explicit numerical downward column construction

Let \(T_s\) be the original *per-child linear one-distinguished-occurrence map* of Columns (2), including the appropriate extracted scalar \(u_s\); its source is integrated on the already fitted unmarked density of §1. In the original full connected scheme it is the coefficient with a single auxiliary label carrying the parity of the field; take the joint ordered coefficient, align all original placements/indicators, and extract through the specified regular/forced program. Do not apply a logarithm to a singular physical Pfaffian or to an arbitrary retained ket. The actual nonlinear unmarked map and the one-occurrence linear map are the different operations already defined by the primary integration.

For each weight in increasing order and then each eligible level backwards from N:

1. Form the actual
\[
       B_s^{(w)}(f)=L^{-4}\sum_{u\ {\rm child\ of}\ o}
                       T_s D_{s+1}^{(w),u}(f).
\]
Each actual child offset, source frame, spin seam, mask and original signed support is retained; use the sum over all children before the reading. No translation replacement of an individual child.

2. At fixed weight w, subtract strict lower field/profile column terms in exact increasing \(w'+|\alpha|\) reading order:
\[
 B_s^{(w)}=\sum_{w'+|\gamma|\le w}
       D_s^{(w')}(\rho_s^{|\gamma|}\partial^\gamma f)
          M_s^{(w;w',\gamma)} .
\]
All strict-lower \(w'<w\) columns are already computed. The readings on a term are zero unless \(\gamma\le\alpha\); for equal pair order the coefficient is the identity, and earlier terms are the known reading multipliers of Columns §3. Reading at \((w',\alpha)\) and subtracting the earlier solved terms gives the next matrix by a triangular solve. Keep even the potentially small lower profile terms; they are not a new adjustable normalization. The sole remaining top unknown is \(M_s^{(w;w,0)}\).

3. Let C_s be the residual column-valued array after subtracting the known lower terms. Its top constant reading \(P_w C_s\) is precisely \(M_s^{(w;w,0)}\) (on the original reference frame). Invert its column-scaled version
\[
       A_s=L^w M_s^{(w;w,0)},\qquad
       D_s^{(w)} = L^w C_s A_s^{-1}.
\]
This follows from (4) and its normalized identity read. Check against all prescribed profile zeros and the top identity by certified intervals. A failed numerical interval check is not fixed by fitting a different source or ignoring an original mask.

Here is the explicit inverse certificate. The primary bound (5) is \(\|A_s-H_w\|\le L^{-9/10}\), with
\[
 H_w|_{n,k}=(t_s/t_{s+1})^n(h_s/h_{s+1})^k .
\]
For the low fields \(k\le2\), \(\|H_w^{-1}\|\le4\) in the type maximum norm (since \(t_s\ge t_{s+1},h_{s+1}/h_s\le2\)). Other fixed finite basis norms have an explicit change-of-basis constant. If \(\widehat A_s\) is the actual numerically evaluated top reading with certified error e_A, require
\[
 \|H_w^{-1}\|\left(\|\widehat A_s-H_w\|+e_A\right)<1 .
\]
Then the exact A_s is invertible and its norm bound follows by Neumann series. This test can be executed directly with the actual entries rather than requiring a numerical estimate of every unspecified proof constant in the sufficient analytical ratio choice. For sharper evaluation take the numerical inverse \(\widehat A_s^{-1}\) and require \(\|\widehat A_s^{-1}\|e_A<1\); the exact inverse error is bounded by \(\|\widehat A_s^{-1}\|^2 e_A/(1-\|\widehat A_s^{-1}\|e_A)\). All matrix interval products remain in the displayed order. The top inverse certificate is independent of physical Pfaffian positivity.

4. Assemble the full coefficient action \(\mathcal M_s\) for the given singleton through order four (or odd \(7/2\)) from Columns (6), with literal profile scaling
\[
 (\mathcal M_s v)_{w',\alpha}
   =\sum_{\gamma\le\alpha,\; w'+|\alpha-\gamma|\le w}
     (\rho_{s+1}/\rho_s)^{|\gamma|}
      \frac{\pi(\alpha-\gamma)!}{(\alpha-\gamma)!}
      M_s^{(w;w',\pi(\alpha-\gamma))}v_{w,\gamma}.
\]
For a singleton \(\pi\) is the identity; its factorial factor is one. Invert the matrix by extracting the exact column factor \(F_s=\operatorname{diag}_{(w,\gamma)}[L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}]\). The scaled matrix is \(\mathcal M_s F_s^{-1}\), close to the block \(H_w\) as proved in Columns §4. The exact inverse is
\[
         \mathcal M_s^{-1}=F_s^{-1}(\mathcal M_s F_s^{-1})^{-1}.
\]
The inverse column factors act on the LEFT, important for the noncommuting mixed/profile matrices. Certify the scaled inverse as in step 3, then restore these known geometric factors with directed errors.

Finally for each original reference level \(r=r_w\) convert the independently specified field v according to Products (1) \(a_r^{-w}t_r^{n_F}h_r^k\) after writing out the original local field and coupling factors. From \(v_r=v\) compute, for \(s=r,\ldots,N-1\),
\[
              v_{s+1}=L^{-4}\mathcal M_s^{-1}v_s .
\]
The resulting actual physical singleton source at N is \(a_r^4\mathcal D_N^o v_N\) with all profile slots. This is exactly \(\mathcal L_{N,r}\) in Columns (7), not an inverse product with reversed order. Use the current's actual source coefficients and relative phase; physical K/O/Y sources likewise retain their exact independent normalizations. No arbitrary scalar fit to \(\rho/u\) is performed.

For a fixed finite product error certificate let \(U_s=L^{-4}\mathcal M_s^{-1}\), numerical approximation \(\hat U_s\) with errors \(e_s\). The error of the ordered product is bounded by
\[
 \|U_{N-1}\cdots U_r-\hat U_{N-1}\cdots\hat U_r\|
 \le\prod_{s=r}^{N-1}(\|\hat U_s\|+e_s)
              -\prod_{s=r}^{N-1}\|\hat U_s\| .
\]
Expand \(U_s=\hat U_s+(U_s-\hat U_s)\) retaining original order. This gives an explicit finite precision budget; one can use the primary sharper scaled product/telescope bound (8)–(10) when available. A finite-step matrix condition number is not by itself a uniform continuum error. Multiply by the actual finite \(\mathcal D_N\), scale \(a_r^4\), and independent original source-vector errors to obtain the literal finite N singleton interval for the previously derived undivided bare-assay kernel, or use the fixed selected local coefficient procedure.

## 4. What a genuine finite primitive evaluator must supply

The above algorithm is fully specified at the level of the exact original maps, but no claim that those maps have been implemented numerically follows from the inverse proof. To instantiate one trial primitive the necessary finite program is the actual Stationary/Kernels gauge law and original shared records, Integrand 2d7533f6e81eb64d8a9b608248764072445d4367 (1) (ordered occupied scalar, graph and word kernel with separate real wave and fixed complex continuation), actual Repair, the physical square-one transfer and Reset (read/subtract/carry all the exact scalar and two-leg discrepancies), followed by the actual Integration  b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9 and Fixed marks 8f15ec7cbb92f9f578b34d0b69d17cec24aed34b one-occurrence operations. Retain all original arguments/signed indicator lists and all source-independent E,K,z rows and corrections. This is a definite program, not a choice of any matrices satisfying the same norm bounds.

The primary connected-sum bound gives a concrete truncation rule once its effective constants are available. Integration §4(7) bounds rooted tree edges by
\[
  B\sum_{j\ge0}\xi^j,\qquad \xi=4(2b+1)^4 B\le\tfrac12
\]
after all prescribed reserves, including those needed for fixed derivatives. Truncating after j=J contributes at most \(B\xi^{J+1}/(1-\xi)\le 2B\,2^{-J-1}\) in that rooted output norm. Apply this at both original connected expansions on their respective increased majorants, including forced restoration and signs. The length and cover reserves also give exponential tails on actual supported rows; use their actual positive rates and prefactors. No replacement of the original small-coupling graph by a mean-field average is needed to make this finite. Raw radial derivatives can be obtained by exact differentiation of the admitted analytic chart or Cauchy enclosures with the prescribed analytic disks; do not differentiate a frozen hard predicate.

For each retained finite graph the compact gauge and finite shared tag integrals, occupied word contractions and numerical derivative rows must actually be evaluated, with their errors in the prescribed coefficient/derivative norm. The previous rank-safe finite Haar quadrature establishes a method for the original bare physical integral with its smooth collar, but not automatically for every interior recorded rough Borel mask, frame selection and Gaussian auxiliary integral. A sufficient constructive condition for finite interval cubature on a branch list is an effective finite description of each real decision predicate, a certified bound on all unresolved branch integrands and derivative readings, and an effective exhaustion of the fixed-measure domain by certified branch interiors (points of equality handled by their original tie rule). If a bounded real-analytic predicate is nonidentically zero on its fixed chart, its zero set has Haar/Lebesgue measure zero there; then refining interval boxes until the total unresolved volume times the bound is below the allotted error terminates for that finite chart. An identically zero predicate needs its exact branch/tie treatment rather than an assumed codimension argument. Noncompact Gaussian auxiliary variables also require the actual fixed positive tail rates to truncate. Do not infer any of these effective properties for arbitrary measurable tests from the theorem allowing bounded Borel coefficients. The finite graph proof gives absolute summability and holomorphic domination on held real tests, not a published universal numerical integration implementation with effective branch/moment intervals.

Thus steps 1–4 of §3 genuinely reduce the missing low singleton calculation to numerical evaluations of the original unmarked reset and one-occurrence rooted coefficient maps, in their exact fixed input domains. The order and inversion are no longer an unspecified fit. The actual primary artifacts inspected have not instantiated those original primitive intervals or supplied the selected scalar/physical source units. A synthetic rational 4 by 4 transport fixture verifies only the algebra, not these dynamical maps.

## 5. What selection is non-effective, and two precise distinctions

The exact original Target blob 6936a3f4221a396b3ca9ba879d862c113940fb99 §1 performs Arzelà–Ascoli and countable diagonal extraction for the bounded holomorphic \(D_{i,N}\) on \(|z|\le9/10\), choosing an unspecified common increasing cutoff sequence \(N_j\). Its §2 uses the integrated log-deficit estimate
\[
 \int_0^{1/8}(M-\log D_i(t)/V_0)\,dt\le 4(M+A)/\log(3/2)
\]
and Fatou on prescribed period sequences. It selects one real t in the full-measure set after removing exceptional analytic zeros, then a subsequence of periods with bounded deficit and onset indices depending on those periods. The AP Hierarchy §3 explicitly extracts one common cutoff sequence and applies Fatou to the sum of AP and thermal deficits; it does not replace this proof by a uniform finite rate. Original AP Common §1 chooses this same \(x_*=x+R_x t\). Common Limits 6cb1cb6755310124994ad9b99596bf95b2c66336 §§1–2 additionally select convergence of all fitted \(\beta_{s+1},z_s\), a countable diagonal for complete fields and auxiliary densities, and then a period subsequence. These passages provide no effective modulus for extracting the selected sequences or numerical t. Existence by compactness plus full measure does not guarantee a computable selection: for instance a full-measure subset of an interval can exclude every computable real. This is only a logical warning, not a claim that this specific selected target or sequence is proven noncomputable. The published proof does not provide an effective choice. For a single finite N,d, once x_* and the actual finite inputs are supplied, the fixed-point algorithm §1 avoids all these limit selections.

There are two different independence questions.

(A) Changing only further cutoff/period subsequences at one already fixed physical target, original seam signs, fixed source/current normalization and identical Common schedule. The earlier reviewed local coefficient cutoff/side note and the finite-prefix unmarked tail/row comparison establish a *conditional* local Cauchy route under the explicit actual fixed-prefix assumptions. To apply it to two candidate subsequences, require the same pairwise local finite-prefix kernel/source alignment and uniform error estimates on their union (or simultaneous estimates directly between them) rather than merely the original selected-state compactness. For a prescribed local coefficient \(v\) (y or o), let \(\widehat v(q,t,K;N,d)\) be the original local two-label estimator. Its error to the selected physical value is bounded as in the reviewed lower Ward note by
\[
   Cr^{1-\eta}+C_q M_{q,t-1}^{-\gamma}
     +C_{q,t}(10^{-(K-t)}+T_K)
     + C_{q,t,K}\,\mathcal E_{\rm local}(K;N,d).
\]
Here q,r specify the local shell approximation, t the retained start and K the shortened unmarked prefix. Choose q first, then t, then K so the first three terms are small at those fixed parameters. If the actual local finite-prefix maps have the same pairwise cutoff/side Cauchy budget on the union for large N,d, their two approximate coefficient values have difference tending to zero for this fixed q,t,K. The triangle inequality then forces equality of the two limiting physical y/o vectors. Since these are in known null-free fixed-reference blocks, equality is of actual numerical coefficient classes, not just a state-dependent reflected norm. Their exact original H/reflection comparator and nonzero projections give the same signed \(\rho/u\). No uniqueness of the whole vacuum state is needed. This is a meaningful way to read the original local coefficient independently of further regulator selection, **conditional on the actual same-reference pairwise finite-prefix supplier and effective local constants**. The original compactness in Limits alone is not such a supplier and does not prove this conclusion unconditionally. The fixed current vector and phase must also be the same; uniqueness of a conserved current line within each selected representation does not identify its numerical reference direction across different representations without a same-source matching argument.

(B) Changing the physical target \(x_*\), the fixed operator reference scales or the independent finite normalizations. The actual selected theory condition fixes \(x_*\) at the specified dimensionless inverse coupling and length; a different target is not merely a further subsequence at fixed coupling. No proof here identifies physical coefficient ratios of different targets in the same reference units. Moreover the exact algebraic ratio changes under a declared change of independent Y normalization \(Y\mapsto cY\), \(\rho\mapsto\rho/c\), or a relative charge phase \(q\mapsto\lambda q,\bar q\mapsto\bar\lambda\bar q\), \(\rho/u\mapsto(\bar\lambda/\lambda)\rho/u\). This leaves the exact physical opposite-handed action in its correspondingly transformed basis consistent. It is not a freedom to alter the actual frozen source, but proves that there is no convention-independent numerical value of this coefficient specified by the physical algebra alone. If all source units/phases and x_* are explicitly supplied, their fixed-scheme ratio may be independent of further regulator choice by (A); its numerical value still requires the actual finite primitive calculations or a new dynamical identity. Neither perturbative leading free normalization nor an abstract universal beta coefficient determines that absolute fixed-scheme number.

A separate raw-birth right-inverse choice with the same normalized finite readings and same bounded stencil norm may be dealt with on a truly common unmarked history: if two admissible initial columns differ by a complete zero-read high array, the same Columns(9) difference recurrence applies with that difference as a bounded terminal seed. On the same fixed N it gives the same geometric rooted bound as a change of start; at a fixed t below N the column and inverse differences vanish as the birth depth tends to infinity. The Products(6) simultaneous source/identity estimates then yield the same separated fields on a fixed period with the inherited original normalizer. This statement is only for the complete actually admitted alternative raw columns with equal readings and identical reference physical prescription, all scalar/profile terms kept. It does not sanction an arbitrary new finite normalization or arbitrary retained-background field replacement. In the present low bare sectors the literal stencil initialization in §2 is already simple; no high-dimensional right-inverse search should be the first numerical bottleneck.

## 6. Bottom line for actual execution

The smallest constructive implementation now has a completely determined fixed-target finite scalar iteration, a finite original low-column/ordered-inverse algorithm with actual numerical checks, plus the rank-safe direct bare integral routines from the preceding packet. It needs an instantiated original finite primitive evaluator on the shared record book, numeric target and physical source data, and actual effective finite-prefix/selected-limit error outputs. Compactness selection cannot be replaced by a freely chosen toy target. No physical signed ratio, independence of different targets, or unrestricted E12 completion is claimed.


## 7. Original inner wave and gauge reset are explicit fixed-point/read operations

For clarity the finite primitive algorithm need not use an unspecified generic root solver for the wave. Exact Wave 98e52052436fd601bd05b5449c38bdfced0c89c0 §3(6), and increasing-schedule Step 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §3(7)–(8), supply the actual map. At a Common step let \(F_s(z)\) be the regular output before the jet subtractions, as produced by the original Integrand and connected sums, and evaluate its prescribed AP two-leg reading \(W^\chi_{q_{f,s}}\). Then use
\[
 \Psi_s(z)=z+W^\chi_{q_{f,s}}(F_s(z)),\qquad
 |\Psi_s(z)|\le3r_z/32\quad(|z|\le r_z),\qquad
 |\Psi_s'(z)|\le3/16\quad(|z|\le r_z/2).
\]
Here \(r_z=32 C_w C_j w_s/(Lh^2)\) is exactly the stated Step radius with its original admissible constants. The fixed point from \(z=0\) is the required \(z_s\) with \(W^\chi_{q_f}(F_s(z_s))=0\). For a numerical value in the half-disk, a certified residual \(e=|W^\chi_{q_f}(F_s(\hat z))|\) bounds its error by \(16e/13\). The wave iteration is inside each original trial update of the scalar Banach algorithm; its numerical error must propagate into the scalar \(\Delta_s\) and marked map enclosures. This is the original AP test and actual normalized row, not a replacement by \(-z\) or an imposed flat kinetic equation.

Subsequently compute the actual short derivative read \(J_<\) at this wave solution, redistribute the two opposite copies at the stated short/long supports with the necessary forced indicator differences (their full kernel sum is unchanged), and perform the literal Reset scalar operations. First remove each local scalar c_i on its indicator to the total scalar and keep \(-(1-\chi_i)c_i\) in the forced array. The short affine Hessian read gives the actual \(d_{\rm loc}\) after the prescribed aligned clover subtractions. With E_1 the resulting normalized correction evaluate the original gauge sine test \(G_q(E_1)\) and known unit clover response \(\kappa_q\), giving
\[
               d_q=-G_q(E_1)/\kappa_q,\qquad
               \Delta_s=d_{\rm loc}-d_q .
\]
The denominator has the actual fixed positive unit response of Step §3; \(\kappa_q\) is not a vacuum Pfaffian or a free fitting variable. Its exact response interval and nonzero lower bound make this division directly checkable. All covariance/read row norms, support conditions, signed clipping differences and scalar constants have to be included before the next actual input. Thus evaluating \(F_s(z)\), its actual low tests and these literal redistribution/packing lists is the central finite executable map not instantiated in the inspected repository, rather than solving an unspecified nonlinear fit curve. The same one-occurrence derivative of this frozen actual row program (zero external source, no retuning) supplies §3's singleton \(T_s\).


## 8. Reduce the missing original current-direction input to one nonzero two-coordinate separated read

A further exact low source simplification is available without setting the bare current equal to S. Read Current phase blob 74ff4c73469dbef9ecc1b11e5e54a8da1c763000 §§4–5, the original separated supercurrent c7243f773b7215c5e43a3654569860108ad099b8 Theorem 4, and the already used physical charge normalization/reflection theorem. Current phase §4 proves that the original fixed-reference two-coordinate conserved line \(\mathbb C u_\infty\) is exactly the kernel of a single nonzero separated divergence functional (6) on \(S,T\), for a suitable sufficiently small fixed profile family and one exterior current tester. Its proof uses the actual original invertible two-coordinate transport and a nonzero free divergence test of T; there is no assumed derivative counterterm or bare field equation. §5 proves that this line is invariant under component conjugation, so \(u_\infty\) equals a real unit vector times one originally chosen common phase. The current \(\bar J\) is its original reflection, not independently rephased.

Consequently instead of separately supplying the numerical reference current direction, one can measure the two complex numbers
\[
                    r_1=\omega(S_\mu(\partial_\mu f) W),
 \qquad             r_2=\omega(T_\mu(\partial_\mu f) W)
\]
in the actual original reference units with a fixed exterior separated tester W for which \((r_1,r_2)\ne0\). The positive scale factor \(a_q\) in the primary test (6) is common and irrelevant to the kernel. Its exterior test can be taken in the original two-current field family: if a nonzero test uses a linear combination of the physical moving current coordinates at a sufficiently small fixed q, its preimage is an exact linear combination of the two original coordinate fields. At least one original tester in that finite basis has a nonzero row. Thus a search of at most the two exterior basis directions for the chosen suitable fixed spin/profile geometry suffices, and no independently known angular or high-field test is needed. Include the original reflected chirality/order for that exterior tester. Every such scalar is an ordinary separated two-current source integral, retaining the same fixed singleton normalization of §3 without coinciding products.

Since the exact complex kernel is the complexification of a real line, the real and imaginary parts of the row are real multiples of one another whenever both are nonzero. Take one nonzero real row \(a=(a_1,a_2)\), either \(\operatorname{Re}r\) or \(\operatorname{Im}r\); choose by certified nonzero norm. Then the real coordinate vector
\[
                           j=(a_2,-a_1)
\]
spans the exact original conserved line. Multiply by the actual prescribed original common phase (and the fixed reflection on the other chirality). This gives the same physical charge up to a nonzero **real** scale. For the signed ratio \(\rho/u\) this scale cancels between the actual q and bar q actions. It would not cancel an arbitrary relative complex phase, nor does it determine the absolute derivative coefficient \(a_Q/u\) or the fixed unit current normalization if requested separately. No rescaling of Y or O has occurred.

If the two measured real entries have a certified Euclidean row error e and \(\|\widehat a\|_2>e\), the oriented unit real representative \(\hat j/\|\hat j\|\) differs from \(j/\|j\|\) by at most \(2e/\|\widehat a\|_2\) (reverse triangle plus rescaling); the common 90-degree real rotation preserves the norm. The arbitrary sign of this representative does not change rho/u. Use the actual prescribed phase, and propagate this finite current-direction interval error linearly into the two projected local shell vectors in the earlier comparator. If only unnormalized finite gauge numerator intervals are used, any common positive physical vacuum division is irrelevant to the real row direction, though its selected-limit error still needs an actual normalized or relative interval. A finite-cutoff row is not presumed exactly conserved; the nonzero selected test and effective cutoff/side convergence must be used before this identification.

In particular one must not infer from Common Breaking blob 0992360b2935d173f30409d694a615f25f76e188 (9) that the raw S column alone is the physical current: its §3 explicitly notes that a vanishing bare T admixture may have a finite physical effect under the original ordered transport. The two-coordinate separated functional is an exact original reference test which retains this effect. This supplements rather than removes the requirement of original low singleton units and effective primitive/side evaluation. It reduces the missing *direction* input to two numbers (or four if the two exterior candidates must both be tested), with original phase declared. There is still no actual measured value or proof of selection independence for a current direction not matched on the two sequences.

## Independent review (944math, December 28)

Narrow ACCEPT singleton/selection algorithm. Independently primary Columns (4) true L^-4 all-child average and strict lower profile solve, top residual C_s gives D_s=L^w C_s (L^w M_top)^−1. (5) closeness, k≤2 and h_{s+1}/h_s≤2 gives H_w^-1≤4 type norm; actual basis change and pre-ratio constants explicit. (6) stated sum with π=id singleton factorial1; scale F_s per COLUMN, exact inverse F_s^-1 on left; (7) L^-4 inverse chronology correct. Same-history raw start at t uses actual measured raw stencils, not bare on interacting ket; restart scope only same fitted trajectory/actual support caps. Fixed original scalar contraction residual bound and same bare Common continuation, not refit x_* independently. Effective interior Borel/aux Gaussian interval evaluator remains separate; primary existence via compactness/Fatou not effective selection, no specific noncomputability proof. Pairwise local Cauchy on union at same target/source/schedule would ensure coefficient equality but not different x_* or phase. Source pins and finite effective constants remain binding.

ACCEPT §7 inner wave/reset exact. Verified current primary Step lines520–524 map z+Wχ(F), 3r_z/32 inside half-disk, derivative3/16 ⇒ residual e/(1−3/16)=16e/13. Step lines580–597 actual positive unit κ_q, d_q=−G_q(E1)/κ_q, Δ=d_loc−d_q. Retain J_< opposite padded supports/full-kernel conservation and forced complement -(1−χ_i)c_i exactly; no unconstrained retuning. Inner solver conditional actual F_s and interval read/primitive domains (as noted).

ACCEPT §8 exact current direction reduction under cited actual unique conserved-line kernel and reality. Complex row with real kernel line implies Re and Im proportional whenever nonzero; pick certified nonzero a and J rotation(a2,−a1). Nonzero tester linear combination in fixed 2D reference at same spin/profile ⇒ one basis row nonzero, no unknown higher fields. Unit direction bound ≤2e/||hat a|| by reverse triangle/rescale, arbitrary real sign/scale cancels only rho/u, prescribed common phase matters and separate derivative a_Q/u not fixed. Raw S alone invalid due finite transported T admixture. Actual measured normalized/relative limit errors and same-source phase fixed across sequences remain binding.
