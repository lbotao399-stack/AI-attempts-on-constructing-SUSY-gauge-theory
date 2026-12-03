# Complete N48 centered spin certificate by factorized cubic Haar tensors

This is the five-link forward \(t_d=18\) and reflected \(t_d=16\) fixed-exterior support of the [centered fixture](WARD_N48_FULL_CENTERED_FIXTURE_REDUCTION.md). It uses the full native \(\chi\) source, both native spin projectors, the h=16/17/18 stencil at original \(t=16\), the common signed vacuum and the exact shared-plaquette gauge conditionals. The color factorization certifies all eight independent raw spin rows on each support. No averaging of pointwise ratios or determinants occurs.

## Exact algebra retaining the sea term

Write \(X_A,X_B\) for the locally dressed bond updates, \(R_A=(1-X_A G_{AA})\overline K_A\) for the dressed source column, \(L_B=K_B(1-G_{BB}X_B)\) for the dressed sink row. Equivalently, enlarge the source linear slot to direct physical pin sites plus active half-spin endpoints and take the concatenation \((\overline K_A,-X_AG_{As}\overline K_A)\), and enlarge the sink linear slot in the corresponding row orientation. These use the original AP color-scalar cross covariance. The marked cubic inverse path is \(L_B G_{BA} X_A G_{AB} X_B G_{BA}R_A\), and the cubic trace contact is \(-\tfrac12\operatorname{tr}(X_BG_{BA}X_AG_{AB})\,L_BG_{BA}R_A\), both times isolated \(p_Ap_B\). The one-bridge coefficient averages to zero by one-leg color symmetry on either independent cluster. Odd bridge degrees only occur for a single marked pin at each end.

Define \(T_A[I,J,P,s]\) by contracting \(\mathbb E_A[p_A(X_A)_{I_a,J_b}(R_A)_{P_c,s}]\) against \(\epsilon_{abc}/6\), and \(T_B[K,L,Q,r]\) similarly from \(\mathbb E_B[p_B(X_B)_{K_a,L_b}(L_B)_{r,Q_c}]\). These are tensors over only noncolor slots, including direct and active components of \(P,Q\). Independent Haar-conjugation invariance reconstructs the unique rank-three adjoint invariant from this projection. The inverse path matches B colors in the cyclic order \((b_A,c_A,a_A)\); the trace contact matches them in the odd order \((b_A,a_A,c_A)\). Hence the full cubic matrix is precisely
\[
 6\sum T_B[K,L,Q,r]T_A[I,J,P,s]G_{BA}[Q,I]G_{AB}[J,K]G_{BA}[L,P]
 +3\sum T_B[K,L,Q,r]T_A[I,J,P,s]G_{BA}[L,I]G_{AB}[J,K]G_{BA}[Q,P].
\]
In both supports the implementation reproduces all eight marked scalar cubic coefficients of a nonaligned fixed-shape direct calculation with exact 24-color averaging to absolute error \(10^{-40}\), in the native spin orientation. Leave the \(+\!3\) sea coefficient in the signed result.

## Deterministic quadrature and posterior radii

The scalar inputs from the AP and vacuum generators are 96-bit directed momentum intervals and 512-bit directed side Gaussian and central probability enclosures. First 70 central nodes and the exact inner angular/tilted Gaussian rule suffice. Source exact degree-nine test uses positive shared exponent Taylor degree 80 twice and central exponential degree 240, total degree at most 409 before the 205-node Chebyshev-II rule. Sink degree-nine with one shared Taylor and exponential degree 320 also gives at most 409. For source normalized expectation the two true-vs-polynomial comparisons cost \(<2.33\cdot10^{-13}\) times uniform tensor norm; the analogous sink factor is \(<1.17\cdot10^{-13}\). Ellipsoid invariance permits central-axis fixing after epsilon projection, one relative source azimuth rule, and no sink azimuth after projection. Directed 70-node pruning misses at most \(4.714\cdot10^{-20}\) (source), \(10^{-18}\) (sink).

Since \(\|\epsilon X\|_F\le\sqrt2\|X\|_F\), \(\|X_A\|_2<3.83,\|X_B\|_2<2.761\), \(\|\overline K_A\|_F,\|K_B\|_F\le2\), the source isolated Fro norm bound is conservatively 160 after its \(p_A/6\) and the sink bound 20 after its \(p_B/6\). This uses \(\|G_{As}\|<.460\) and \(\|G_{rB}\|<.441\) (also valid on the reflected local sink by time reversal and translate). Budget \(5\cdot10^{-11},7\cdot10^{-12}\) for those deterministic likelihood errors and pruning.

Use the same complex midpoint/Frobenius posterior machinery as the prior selected \(N=48\) local certificate: matrix inputs from exact sparse spin projection start at radius \(2\cdot10^{-13}\), quaternion bond \(C\) at \(2\cdot10^{-12}\), and complete clover mark maps at \(5\cdot10^{-12}\), with their directed angles and basic IEEE operations. The clover bound is larger than the sum of component Lipschitz radii for its two quaternion products and signed simple magnetic profiles. Validate the compressed solve using \(9\|M\widehat X-C\|_F\) since exact \(\|M^{-1}\|<9\). Validate the signed positive Pf orientation via the gap, and the LU numerical determinant via \(9\|PM-\widehat L\widehat U\|_F\) and the resulting determinant ratio bound, as in the earlier replay. Norm-ball propagation includes \(\delta p\). Weighted accumulation of \(\epsilon X\) with the dressed linear row is one GEMM per chunk after multiplying both operands by \(\sqrt{wp/6}\); its rounding is bounded by \(2^{-37}\) times the product of their Frobenius norms (inner dimension at most 750). Cross covariance blocks are scaled by \(10^6\) in the final tensor fuses (multiply rows by \(10^{-18}/48^3\) afterwards); add each cross input radius \(2\cdot10^{-13}\) in scaled units and use a product telescoping Fro error with \(2^{-28}\) times product-of-norms rounding per staged tensor contraction. All reported spin radii include the likelihood budget above. The final forward cubic paired radii in the order (G17,E16,E18,G18) are bounded by \((4.420,2.079,0.822,2.478)\cdot10^{-33}\). Reflected order (G17,E16,E18,G16) paired radii are bounded by \((2.756,1.264,0.840,4.916)\cdot10^{-32}\). Both executable runs completed with exit zero.

The all-radius bridge remainder is added to the ordered spin rows **before** forming products. On the forward support each remainder is below \(3.75\cdot10^{-27}/48^3\). Reflected support uncontracted remainder in units of isolated \(p_Ap_B\) is below \(1.2\cdot10^{-26},7.8\cdot10^{-27},1.81\cdot10^{-27}\) for h=16,17,18. Multiply by isolated product cap 7.5, pin norms ≤1 each, spin-rank factor at most 2 and divide by \(48^3\). In units \(10^{-29}\) the final eight forward raw boxes have radius .005 each, and the reflected boxes have radii \((.112,.112,.170,.170,.031,.031,.170,.170)\). These include midpoint decimal truncation and do not use the QMC scatter.

## Signed determinant and realizable finite exterior sign window

The forward and reflected eight raw midpoint centers in units \(10^{-29}\) are respectively
\[
(.171571746,.141526082,7.05652890,.328892475,-1.45311960,-.0516818913,-1.60867179,-.0354246893)
\]
and
\[
(-17.7230096,-.513784718,12.8331713,.611707683,-2.60295347,-.0945111434,1.17848514,1.52641838).
\]
Apply the original centered derivatives in each geometry before mixing. With \(t_\pm=(E_{18,\pm}-E_{16,\pm})/2\), \(b_\pm=(B_{18,\pm}-B_{16,\pm})/2\), the exact dependencies cancel to \(P=2(b_+t_--b_-t_+)\) and \(\widehat\delta=-2(G_{17,+}t_-+G_{17,-}t_+)\). Forward-only has \(P>0,\widehat\delta>0\), reflected-only \(P<0,\widehat\delta<0\). Directed integer interval summation on the full linear raw rows at reflected mass weight \(147/2000\) gives
\[
   P\in[-5.508,-2.095]\cdot10^{-59},\qquad
   \widehat\delta\in[2.284,5.304]\cdot10^{-59}.
\]
These are before positive common signed-vacuum division. Both individual vacua, and thus their mixture, are in \([.96111670,.96111681]\).

This composition initially prescribes the two branch gauge masses, not their actual total weights in unrestricted Haar. It does imply existence of a corresponding positive-measure subset of the original finite pinned experiment. On the common active time support 16/17/18, constrain the spatial q16 bond to a sufficiently small identity cap in the forward case, or q18 in the reflected case, otherwise take the genuine original integral over those unconstrained bonds. Freeze all other exterior links in a sufficiently small joint neighborhood of the flat exterior (also small temporal near-identity caps in a fixed seam convention). Shrink the two cap radii with Haar-volume ratio \(1853:147\), so the forward/reflected limiting pure gauge masses have that ratio; the zero-cap local conditional Wilson normalizers agree by interchange of the sink sides, independent of the source cluster. The intersection imposes two independent small caps and is lower order relative to the single constraints. By finite-volume compact continuity the original signed and marked conditional rows of this union converge to the certified weighted rows. Strict inequality in both interval tests persists at some positive cap radii. This controls the two determinants of the **integrated restricted rows**, not of a pointwise quotient and not from independently multiplying branches. It supplies no sign or dominance estimate for the complement of this union, much less all cutoffs or the unrestricted physical heavy endpoint.

## Replay

```sh
set -o pipefail
node verify_n48_centered_ap_blocks.js --table | tail -n1 |
 node verify_n48_centered_vacuum_nodes.js > centered_input.json
OPENBLAS_NUM_THREADS=2 python -B -u verify_n48_centered_tensor_ball.py < centered_input.json
OPENBLAS_NUM_THREADS=2 python -B -u verify_n48_centered_tensor_ball.py --reflected < centered_input.json
node verify_n48_centered_current_mixture.js
```

The first JSON generator exports all 240 exact directed coefficient intervals in the full axis convention. The same scalar probability and angular input is used in both sink orientations. `verify_n48_centered_mixture_broad_check.js` is an independent integer wedge assembly with broader replay caps and the analytically established all-radius tails; it confirms both strict signs without relying on the tight printed endpoints.
