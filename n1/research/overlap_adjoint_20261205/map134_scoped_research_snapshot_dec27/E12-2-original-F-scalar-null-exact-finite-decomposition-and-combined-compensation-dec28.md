# Original fixed F/barF scalar null decomposition and one combined exact compensation matrix

Signed /root/np_coefficient_rg, Dec28. Primary exact FE674823e519b703f01a1f50f78ac91f3258a65b38 §§2–4, in particular (2),(5),(7)–(15),(16)–(18a); Products6e9b4c707fe61b3e652d119cd70eb058fc749b41 (2)–(5),(8); Schedule breaking0992360b2935d173f30409d694a615f25f76e188 (14),(17), used by FE Theorem2 with \(\bar w=4\); Algebra5d6e73239bb2937d3225e85794f27910c7446791 Lemma1 and (13)–(18); actual Words72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (2),(3); Running mass matrix fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (14)–(16). Companion literal scalar FE mass-contact plateau calibration. This is a full finite numerical coordinate decomposition and exact source-level **combined** contact coefficient formula with a selected physical limit; no separate finite bare-arm limit is asserted. It does not evaluate the remaining original finite source recursion numerically.

## 1. Exact full coordinate decomposition at the original reference

Use the H-invariant, residual charge-zero scalar sector of the full total-weight \(\le4\) coordinate space at its fixed original reference \(r\), with the actual profile coordinates. Its five nonconstant numerical reads are the two gauge quadratic scalars, two opposite-chiral spin derivative placements, and the profile divergence of R. The H scalar count is as in the companion scalar tableau; the actual physical scalar quotient has dimension two by Algebra Lemma1(9). The identity is kept separately. The reference \(r\) is chosen by the original Products rule, not changed as the observation scale moves.

Pick two **fixed physical gauge scalar reference columns** \(G=(G_1,G_2)\) in this space whose physical classes span that two-dimensional physical quotient. Existence follows from the actual scalar null-rank and free gauge scalar short-distance Gram at a sufficiently large interior level, transported back by the exact source isomorphism. This choice is made once. No assertion that a fixed named \(F\) has no raw null coordinates in this basis.

At each actual admitted finite \(d,N\), choose the three scalar FE rows of FE Lemma3 consisting of the two chiral scalar equation rows specified below and the literal scalar summation/profile derivative redundancy row (5). Their principal free scalar null symbols are independent: the two opposite-chiral Weyl spin placements and the profile redundancy. Let
\[
 \mathsf W_N=[\,\mathsf w_{+,N},\mathsf w_{-,N},\mathsf w_{S,N}\,],\qquad
 \mathsf w=c+\sum_{r\le s<N}\mathcal L_{N,s} z_s
\]
be their **actual effective** numerical row vectors from FE(9), including all regenerated reads, scalar conventions and actual profile units. Do not replace \(\mathsf w\) by its leading read c. FE(10),(12),(15) show that \(\mathcal L_{N,r}^{-1}\mathsf W_N\) has rank three and its span converges to the actual physical null subspace, on the original cutoff-first selected limit. Since G is a fixed complement, the five-by-five matrix
\[
       \mathsf H_N=[\,\mathcal L_{N,r}G\mid\mathsf W_N\,]
\]
is invertible at sufficiently large selected regulators. (Invertibility at fixed N,d follows by applying the invertible \(\mathcal L_{N,r}^{-1}\), not by assuming the moving numerical condition numbers are bounded.)

Let \(F\) be the fixed original named reference vector of either top mass component, with its actual numerical coordinates, not just its abstract physical quotient. Solve
\[
       \binom{g_N}{\alpha_N}
           =\mathsf H_N^{-1}\mathcal L_{N,r} F,\qquad
 V_N=\mathcal L_{N,r}^{-1}\mathsf W_N\alpha_N .
\]
Then \(F=Gg_N+V_N\) is an **exact equality of full reference coordinates** at finite cutoff, with \(V_N\in\mathcal N_{d,N}\). The projection \(g_N\) and \(V_N\) converge in the selected order to fixed \(g,V\), since the finite reference complement stays transverse to the limiting null space. The coordinate \(\alpha_N\) in the raw FE rows need not converge or remain uniformly bounded: FE(13) gives the precise size bound used for all polynomial engineering/exponential margins. This is the required transported scalar null decomposition, not substitution of a separated-null stencil inside a product. Multilinearity of the *actual* complete original product gives the equality with these two terms before any limit; its null contribution must now be evaluated by the exact FE source tableau.

## 2. Exact normalization of the two scalar rows

Let \(P_\sigma=(1+\sigma\Gamma)/2\), \(\sigma=\pm1\), and in FE(2) take the one-spin multiplier at the same site \(P_i=(CP_\sigma)_{ij}X_j\), summing site, spin and color on the indicated scalar. The raw FE row in the **operator X source order** has the exact expression
\[
 \mathcal R_{\sigma,N}(f)
  =2h_N^{-2}\sum_o f(a_No)
    \left[(DX)_i(CP_\sigma)_{ij}X_j
       -\sum_{ij}[(1-D)C^{-1}]_{ij}(CP_\sigma)_{ij}\right].
\]
Because \(CP_\sigma\) is skew and the X slots anticommute,
\((DX)_i(CP_\sigma)_{ij}X_j=X^TCP_\sigma DX\) with the same local f. Further,
\[
 \sum_{ij}[(1-D)C^{-1}]_{ij}(CP_\sigma)_{ij}
   =\operatorname{Tr}[((1-D)C^{-1})^TCP_\sigma]
   =-\operatorname{Tr}[(1-D)P_\sigma],
\]
using \(D^TC=CD\). Insert the same f in the trace (local multiplication; no commutation with D needed). Words(3) changes the two-spin part by \(i^2=-1\) but the scalar by \(+1\). Thus in the actual centered physical letter convention
\[
       \boxed{\ \mathcal R_{\sigma,N}(f)
          =-4h_N^{-2}\big(\mathcal E_{fP_\sigma}
                               -c_{fP_\sigma}\big)\ }
\]
as a complete source insertion, with the original scalar trace and the same Berezin normalization in the field-order conversion. The summation/profile row \(\mathcal R_{S,N}\) is literally zero as the complete summed stencil by FE(5), but its effective numerical vector need not vanish (one must regenerate all its reads).

For the plateau mass contact, the exact all-rank FE calibration gives \(\mathcal E_{fP_\sigma}-c_{fP_\sigma}\) contact coefficient \(-1\) on the literal mass of chirality \(\sigma\), zero on its opposite. Hence the row \(\mathcal R_{\sigma,N}\) has raw contact \(+4h_N^{-2}\) on that mass chirality. The actual D-piece internal deletion leaves only a gauge coefficient, which vanishes beside the charge-two detector in the original Z4 mixed measure; other spectator slot deletions are exponentially small at fixed physical separation. The S row variation is zero. This determines the unit raw mass contact factors including the sign and the factor four, but not the whole renormalized null-field contact.

## 3. Finite mass matrix, no approximation of a possibly growing raw row coefficient

At the bare start let \(B_N\) denote the two-by-two coefficient matrix of the two actual fixed physical mass columns in the common literal raw two-mass stencil basis, including the original coefficient/units and profile convention. Equivalently take the coefficient matrices directly from Products(3); in weight three the charged scalar column at birth is the literal same-chirality pair with the exact read inverse. It is invertible by the actual mass witness (Running(14)–(16)). The same exact matrix \(B_s\) occurs at intermediate levels. Use this finite matrix rather than replacing the two fixed fields by limiting pure chiralities: even though the wrong-charge matrix error is superpolynomial in \(x_N\), the coefficients \(\alpha_N\) in the FE rows are not known to be bounded by such a scale. The latter error cannot safely be multiplied by an unbounded coefficient.

For a charge-two mass spectator and f plateau about the mass profile, the raw variation contribution of FE(16),(17) for \(V_N\) is therefore, in physical mass coefficient coordinates,
\[
       \mathsf D^{\rm raw}_N(V_N)
          =4 a_r^4 h_N^{-2}\,
              B_N^{-1}\operatorname{diag}(\alpha_{+,N},\alpha_{-,N})B_N .
\]
Here \(R^V=a_r^4\sum_i\alpha_i\mathcal R_i\) exactly as FE(13). Any common physical normalization in \(B_N\) cancels in the conjugation. The error, from the genuinely separated other detector deletions, is exponentially small with the polynomial bounds of FE(13), not an unquantified relative weak-order mass replacement. This formula is for the raw variation in the literal mass source convention; if the physical mass representation were instead an independently regenerated higher-slot raw word, its exact all-slot contact would have to be transported as well. At the actual minimal weight-three bare column no such extra field coordinate is used. The finite raw conjugation preserves even the original small mixing.

## 4. Exact combination of the two local compensations in FE Theorem2

For this single mass label J, the contact weight bound in FE(18) is \(4+3-4=3\), residual charge two, even parity. Thus only nonconstant mass recipients occur, with no derivative profile and no numerical identity recipient. The isolated null-field mean \(\mathsf n_N(V_N;f)\) of FE(18), which is a separate identity factor, is retained in full. The two local mass corrections of the proof of FE(18) are:
* \(c_N^{(1)}\), the original pair lift for the actual fixed-coordinate field \(O_N(V_N)\) and the mass source, from Products(4);
* \(c_N^{(2)}\), the actual pair lift for \(G^{V_N}(f)^{\rm ren}\) and the same mass source, from the same pair recursion with \(Q_N=0\), \(\bar w=4\) in Schedule breaking(17), exactly as FE(18) invokes it.

Let their bare compact mass coefficient matrices be \(v_N^{(1)},v_N^{(2)}\) in the common actual \(\mathcal D_N\) column. They use the same pair reference \(r_I\), parity, original fits, root placement/profile tests and mass singleton. The pair connected forcing is bilinear in its two input singleton arrays, and the entire downward-zero-read/upward-lift recursion (4) is linear in the distinguished singleton when the other is fixed (there are only two labels). This includes the actual masks and all scalar packing terms by multilinearity of the original complete source log at that fixed trajectory. A scalar term in a singleton multiplies the source polynomial independently and does not generate a nonconstant connected pair lift. All actual scalar records still remain in the isolated mean and source log.

By FE(13),
\[
                O_N(V_N)+G^{V_N,\rm ren}=R^{V_N}-\mathsf s(R^{V_N}) .
\]
Therefore the two **nonconstant** local pair corrections combine exactly:
\[
                  v_N^{(1)}+v_N^{(2)}=v_N^{R^{V_N}},
\]
where the right side is just the single original Products pair correction of the raw FE row \(R^{V_N}\) and the same mass. This is an important simplification: the difficult separate high residual contact need not be identified as an independent physical coefficient. No extrapolation of the separate c's is made. Dividing each pair inverse recurrence by the actual matrix \(B_s\) of fixed physical mass columns as in the previous retained series note gives, exactly at finite N,
\[
 B_N^{-1}v_N^{R^{V_N}}
       =-\sum_{s=r_I}^{N-1} B_s^{-1}z_s^{R^{V_N}}.
\]
The common inverse acts on the left, so this identity is exact even with noncommuting mass mixing matrices.

Combining, the finite actual aggregate null-pair coefficient in physical mass coordinates is the explicit **one combined matrix**
\[
 \boxed{\ \mathsf D_N(V_N)=
      4 a_r^4 h_N^{-2}\,
         B_N^{-1}\operatorname{diag}(\alpha_{+,N},\alpha_{-,N})B_N
       -\sum_{s=r_I}^{N-1} B_s^{-1} z_s^{R^{V_N}}\ .\ }
\]
All symbols are actual original numerical source operations at the stated cutoff, not a free quotient. The formula still requires evaluating the single local compensation recursion of the distinguished scalar FE row in the original setup; no claim that the second term is zero or negligible.

## 5. Actual aggregate physical limit and how the F decomposition carries its contact

Test the full original FE(18) beside a fixed pair of separated conjugate mass detectors, with f plateau about the mass support and all original scalar centerings. The isolated mean term is subtracted explicitly. By the exact preceding formula and FE's \(O(a_N^{1/20})\) remainder, the measured connected local transformation coefficient is the original nondegenerate two-mass detector Gram times \(\mathsf D_N(V_N)\), after the known exponentially small deletion tails. The detector Gram converges to the actual invertible physical mass Gram on the selected cutoff-first, then volume limit. The left side and mean of FE(18) converge for \(V_N\to V\). Hence the **combined** matrix \(\mathsf D_N(V_N)\) converges to the actual original physical mass-contact matrix for this scalar null field V. This is not evidence that either raw variation or local series separately converges. No weak-coupling expansion is needed for this conclusion.

In particular the exact decomposition of F at finite cutoff gives the actual completed product \(T_N(F,\varphi)\) as its gauge-reference product combination \(g_N T_N(G,\varphi)\), plus the null mean times the mass, plus the above calibrated combined mass contact matrix, with the original scalar source terms and cutoff remainder. Thus the scalar FE/profile compensation in the genuinely transported physical F section has an exact finite numerical dictionary and a well-defined selected aggregate limit. The remaining value problem is the actual single-row local compensation sum in the displayed box (and the gauge product's own contact if one wants a full supersymmetry variation). This is not fixed by the free scalar quotient, the sign of the raw FE deletion, or the reference complement alone. A claim of a numerical full contact or an unrestricted E12 closure would still require its evaluation/identification with the intended full transformation, and additional source families. No score or flat NP claim.

## Binding bare minimum mass column pin

Fields62a24320746e84e9a011578754baed6f9886bbbd §1(2)–(5), Lemma2, prove exact typed right-inverse stencils. At weight three the only type is n=0,k=2,l_i=0; the stencil (4) is precisely h^{-2} times the same-site two raw letters contracted in the color singlet. There is no transport or different slot count. Its constant-profile read is exact, with the original proper/improper signed-group averaging preserving this two-dimensional charged block; bare stencils have no indicator. Thus the finite physical B_N conjugation in §3 is indeed on the original literal bare mass pair columns, not a conjecture about higher transported source shapes at N. Products(3) places their entire fixed physical normalization in the actual inverse coefficient. Keeping B_N rather than replacing by its asymptotic chirality diagonal is essential for the potentially large alpha row normalization. All other field/source comparisons remain as stated.

## Binding neutral-row projection

The two literal scalar equation polynomials may contain overlap same-chirality pieces before the exact residual-charge projection. To use them as the indicated neutral scalar coordinate columns, take the actual original neutral/proper-H scalar projection of each raw row and of its effective read, as in the symmetry-resolved FE basis construction. This does not change the raw variation calibration beside a mass source and the conjugate mass detector (their combined residual charge is zero). The S row is taken in the same projected scalar sector. In particular no unprojected charge-two component of a scalar FE polynomial is admitted in the five-dimensional neutral matrix. The identities between the full unprojected raw R row and N_sigma in §2 are exact before that projection; after it they hold in this neutral source contact test with the same coefficient.


## 6. Binding compatibility with the original Derivatives(8) scheme for this mass contact

The five-dimensional auxiliary numeric module used by FE includes a separately fitted raw total-derivative column; the *original physical product prescription* Derivatives fbdcb76… §4(8) does not identify it with a literal profile derivative. Apply the exact decomposition above with F and the two fixed G chosen in the actual representative-label subspace \(\mathcal U\): write any derivative part of F by the stipulated literal profile derivative of the corresponding lower field before assigning its source. The pure gauge scalar representatives lie in \(U_4\), since the weight-three derivative inputs are spin bilinears. At finite N the exact relation \(V_N=F-Gg_N\) then also lies in this same linear representative/profile subspace, even though its expression in the three FE effective rows may use the auxiliary S direction.

For the scalar neutral total-weight-four subspace the only lower-profile component in \(\mathcal U\) is \(R_\mu\) on \(\partial_\mu f\). In the actual pair with a weight-three mass, this component contributes no independent nonconstant local pair lift even if temporarily read by FE's auxiliary total-weight-four label convention. Indeed the only possible nonconstant compact recipient of the whole auxiliary pair is the weight-three mass with **zero** profile derivative; but the initial literal derivative profile is identically zero on a constant test f, and all exact transported arrays and connected forcings retain that external profile factor. Thus the full constant-profile test for the weight-three mass read is zero at every age. Inductively its compact correction is zero (or use invariance of the actual positive-profile ideal under Columns, with the external label derivative taken before diagonal restriction as Derivatives(8) specifies). A recipient carrying one derivative would have weight at most two and does not exist. The scalar identity is forbidden by the charge-two pair. The actual lower-weight derivative-compatible pair also has no nonconstant lift by weight \(3+3-4=2\). All original singleton arrays are the same literal R on \(\partial f\); hence the two pair exponent prescriptions agree on this component for the nonconstant physical mass contact, with no dependence on an auxiliary pair reference choice. This argument uses the actual literal profile derivative, not a separately fitted polynomial total-derivative stencil.

Consequently the finite scalar-coordinate decomposition and combined contact formula apply to the physical F in the original Derivatives(8) representative/profile prescription **for the single mass contact considered here**. It does not equate arbitrary independently fitted derivative columns at overlaps, or license the same shortcut for higher product recipients where derivative-profile terms are allowed. The auxiliary S row is still retained in the full effective basis and its compensation is included; only the actual physical input representatives are chosen as just stated.

The fixed named R field is originally normalized at its own lower reference. Whenever it occurs on a derivative profile, first transport that exact one-label coefficient to the common auxiliary reference r by the actual invariant column relation (Products(3), Columns(7)); this is a finite existing reference bridge, with no new fit. Accordingly the full numerical vector representing a fixed physical F input may be denoted F_N if this bridge has cutoff-dependent coefficients. It converges to the fixed selected reference vector, and the matrix decomposition is performed with F_N exactly at every cutoff. If the chosen F contains no profile term this qualification is unnecessary. The equality of actual singleton sources in §6 refers to this exact reference bridge, not silently matching two independently normalized R copies.


## 7. The literal summation/profile row has identically zero combined mass correction

There is a further exact simplification for this particular recipient. The raw row \(\mathcal R_{S,N}(f)\) itself is zero as a complete summed stencil, at every finite cutoff, by FE(5), before gauge or spin expectation. Take both external profile tests constant (the zero-order joint test for the only allowable compact mass recipient of the pair), and the outgoing raw spin test constant of the typed mass pair. The full translated root sum of this S row is identically zero in the original finite polynomial algebra, as is the source coefficient of its product with the mass. This remains true at each common conditional transfer because the complete original coefficient maps are linear on the summed one-mark insertion and multilinear on the fixed two-mark coefficient: an identically zero polynomial source in the exponent has zero response, with all actual masks/packing/scalars retained. The even underlying gauge-invariant R stencil has periodic spin-sign product, so the summed central difference vanishes also on the lifted AP lattice. For the numerical constant-spin test one may equivalently use the formal cover root sum (not a physical AP zero mode).

In the local pair recursion the only possible compact nonconstant reading is two constant spin slots of charge two, with both profiles constant. The value of the full summed numerical array on that globally constant typed test is the sum of its root reads, since there is no derivative or gauge read in the mass channel. These reads are translated copies by the actual Products root covariance. Hence each compact mass reading is zero. Starting \(Q_N=0\), its compact subtraction is zero at this step; the exact unprojected coefficient remains the image of the zero full source sum. Repeat downwards. Inductively all \(z_s^{\mathcal R_{S,N}}\) in the mass block are exactly zero, and the upward correction of this raw S row is zero as well. Other possible nonconstant recipients are absent by engineering, and pure scalar ones by charge. The argument is for the complete root-summed source, not the false assertion that every individually rooted expression for a lattice total difference vanishes.

Since the raw variation of the S row is also zero, the **combined** mass-contact matrix of its effective numerical null field is zero by the formula in §4 (for any finite coefficient multiplying this S basis row). The separately constructed projected-field and high-residual mass lifts may be nonzero and cancel; no claim either is zero individually. This eliminates the auxiliary S coefficient from the combined null-mass contact, while preserving it in the exact original coordinate decomposition. It does not assert that a separately fitted derivative label is generally equal to a literal profile derivative at other overlapping field weights. The two scalar FE rows and their actual combined compensation history remain the nontrivial parts of the F mass contact.

The binding numerical point in §7 is the *complete root-summed zero-order mass test*: Fields(3) at w=3 uses exactly two constant projected spin slots (projection at zero momentum is identity) and no gauge/profile derivative; on that test conversion of every root frame to common flat slot coordinates is the identity. The conclusion needs the actual original complete source map to preserve the exact shifted-stencil root cancellation in those common numerical coordinates, as opposed to merely preserving its final expectation when differently rooted arrays represent the same occupied ket. This is precisely the source-level reanchoring test to audit. If only the integrated summation-by-parts equality is known and the numerical complete read reanchoring has not been verified, then §7 is a conditional simplification: keep the S contribution in the fully exact combined formula of §4. The latter formula and its aggregate physical limit do not depend on eliminating S. This qualification supersedes an inference from the zero global expectation alone.


## 8. A precise response interpretation of the remaining single compensation series

For the zero-order compact mass recipient take the distinguished raw scalar row with its constant profile test (retain the physical scale units). Introduce a formal even parameter \(\epsilon\) of square zero in the original source-free exponent, multiplying \(R^{V_N}\), and keep every unmarked fit, wave, auxiliary rule and mask fixed at its original value. This is only differentiation of the actual marked integral, not a new fitted trajectory. Take a single mass label \(\eta\). At order \(\epsilon\eta\) its compact zero-read/down-up recurrence is precisely the two-label pair correction of §4: the connected variation of the singleton linear mass transfer with this distinguished source, plus all inherited connected scalar/shape terms. If \(B_N(\epsilon)=B_N+\epsilon\,\dot B_N\) denotes the raw mass coefficient required by the same fixed reference mass read after that entire differentiated column/shape recursion, its first derivative is exactly \(v_N^{R^{V_N}}\) (the bare minimum mass raw stencil \(\mathcal D_N\) itself remains the fixed original one). Equivalently define \(\dot B_N\) by that differentiated normalized-column recursion; uniqueness of the original pair downward-upward equations proves the equality. Then the local compensation in the combined formula is
\[
                   B_N^{-1}\dot B_N .
\]
This is an equivalent exact **fixed-fit mass-source normalization response** calculation, with the actual scalar row as the one active direction. Its derivative includes the full shape/read restoration, not merely a derivative of a scalar pole residue or of an independently fitted β.

For example a naive uniform rescaling of bare free fermion variables does not determine this response in the original blocked theory. In a purely Gaussian exact hard constraint the conditional mean can be invariant under a common kinetic rescaling, whereas with an independent retained noise kernel it need not be; the actual original occupied transfer, phase and centered contact decide the normalization. The literal all-word FE variation only fixes the first term of the combined matrix. No claim that this response equals its negative, or that it has a separately finite limit, follows from the global field redefinition. This gives another exact algorithmic target for computing the missing original coefficient, without two independent c arms.
