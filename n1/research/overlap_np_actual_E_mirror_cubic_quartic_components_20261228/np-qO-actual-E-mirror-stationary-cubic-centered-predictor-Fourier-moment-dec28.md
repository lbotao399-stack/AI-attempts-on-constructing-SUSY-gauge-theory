# Actual stationary cubic cross contraction: weighted-centered quadratic predictor and anchored Fourier moment formula

Primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb at commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, (8.15)-(8.16), (8.35), (9.5)-(9.6), (9.22), Lemma16.1 full Wilson startup. Same exact E mirror source and left-coordinate BCH contribution. This note derives the remaining genuine cubic part of \(K_1^O:K_1^S\) in its centered logarithmic representation. No final directed coefficient yet; any exploratory numeric outputs are not certified.

## 1. True centered quadratic predictor depends on first frame jets only
Use the weighted-centered reference frame of (8.35) and the joint coarse-frame variables of §9. The stationary linear representative in (9.22) is \((A_0 B,0)\), not the rooted frame without its correcting relative gauge. The centered frame is defined by \(\sum_x w(x-Ly)\log h_{y,x}=0\). Thus separately its first and second logarithmic coefficients have zero weighted mean. For a bond direction i at y, denote the centered first endpoint-frame jet H, next shifted frame H', and line logarithm I1+I2. The quadratic logarithm of the sample \(h_y U_{\rm line} h_{y+i}^{-1}\) is
\[
 H_2-H'_2+I_2+H\times I_1-(H+I_1)\times H'.
\]
Quaternion unit mean of the samples has log through degree two equal to the mean of these sample log coefficients: the difference from scalar norm division starts at degree three in the imaginary part. Both weighted frame second jets cancel exactly, leaving the actual quadratic predictor Q2 with only first frame jets. At P3 in the joint centered action the coarse frame C is zero on the linear stationary representative. Hence (9.22) gives
\[
 A'_3(B)=P_{3,W}(A_0B)-\kappa\,\langle B-Q_1 A_0B,\ Q_2(A_0B)\rangle .
\]
The quadratic log of the coarse residual B minus line mean also has \(-B\times Q_1 A_0B\), whose product with B−Q_1A_0B is exactly zero. This is in the same centered gauge representation as (9.22); no rooted-frame response is substituted as if it were Q1.

## 2. Physical source cross and color design
At the mirror background, \(K_1^O\) is zero in the parallel color and is built in the transverse plane from the exact scaled-eight clover rows \(a_0,a_1\) at zero and first angular-background coefficient, as in the previously audited finite-source tensor. In the Landau gauge the L2 planes02/13 see background links with zero angles on all their paths at root, because x1=0 on plane02 and x2=0 on plane13. Thus L2's row a1 is identically zero. For each L row, let U=A0 a0 and V=A0 a1 be stationary fine fields in color v,w=e×v respectively. They are full true flat response columns, including the gradient component of (8.15). The external B is affine unit b removed (a=d=−1/L² in fine coordinates). The actual cross coefficient \(\mathcal C\) of affine ε, perturbation η along v and ζ along w in the centered cubic output equals the derivative \(D^3A'_3[B,a0 v,a1 w]\). The physical contribution to \(K_1^O:K_1^{S,\mathrm{cubic}}\) is \(-\mathcal C/32\) on L1 (and the opposite sign on L2 if nonzero). Indeed the cubic Hessian on the color plane is minus its v,w coefficient times J_e, and trace of the product with the antisymmetric source rank pair gives −4 times that scalar cross coefficient. The overall scale is 8b²/(64t_s²)=1/128. This includes both ordered source pairs and two real perpendicular colors; no modulus-square substitution.

## 3. Actual Wilson direct cubic mixed form
For a single fine positive plaquette with the four oriented logarithmic edge rows in their literal order, write \(p_r e\) for the background vector, \(u_r v,z_r w\) for the signed fine variations. With \(P=\sum_r p_r\) and \(c_r=\sum_{t<r}p_t-\sum_{t>r}p_t\), the fine Wilson cubic coefficient is
\[
 \sum_{r,s}u_r z_s\,M_{rs},\quad
 M_{rs}=P\,\operatorname{sgn}(s-r)+c_r-c_s .
\]
This follows directly from \(P_{3,W}=(\sum A_r)\cdot\sum_{r<s}A_r\times A_s\). In the chosen Landau fine affine field each p_r is a real linear polynomial of the fine plaquette anchor x1,x2 plus known signed constant link-shift term. Include orientation signs on both U,V (or in M once). For the full first-step Wilson action sum every translated positive plaquette. This is the true top Wilson action, including its exact initialization remainders; no modified-metric-only Wilson substitute. Hence the Wilson part reduces to finite affine-weighted products of two actual flat stationary response kernels.

## 4. Exact centered noise mixed form
Let all centered patches use relative fine coordinate x and let their origin center be y in coarse units. For the affine field write
\[
 H_B=a x_0x_1/2+d x_3x_2/2+c_0(y)x_0+c_3(y)x_3,\quad
 c_0(y)=a L y_1,\quad c_3(y)=d L y_2 .
\]
This is the actual weighted-centered first frame jet (all displayed moments have zero weighted mean). On coarse direction i the next frame changes by \(\delta H_B=a L x_0\) if i=1, \(d L x_3\) if i=2, zero otherwise. Its line background is \(L_B=L(a x_1+c_0(y))\) on i=0, \(L(d x_2+c_3(y))\) on i=3, zero otherwise.

For fine stationary plane wave with momentum k and coarse p=Lk mod 2π, let H_A denote the actual first weighted-centered frame of the wave in its scalar color direction; \(H'_A=e^{ip_i}H_A\). Let \(L_A\) be its actual line sum and \(T_A\) the line sum with edge coefficient \(2r-L+1\) (r=0,...,L−1). The exact scalar mixed quadratic predictor coefficient Q2(B,A), in the color e×A, is
\[
 E_w\big[B_i^{\rm fine}(x) T_A+
       (2H_B+\delta H_B)L_A+
       H_A((1-e^{ip_i})H_B+\delta H_B-(1+e^{ip_i})L_B)\big].
\]
Here B_i^{fine}=a x1+c0 or d x2+c3 as above. The line term comes from \(\sum_{r<s}(B_r A_s-A_r B_s)\) with B constant along each connector. All factors are exact original line and frame placements. Terms proportional to c0,c3 in the final L_B multiply weighted mean H_A=0, hence cancel; other constants produce exact linear y terms. Consequently this predictor output has a root coefficient plus y1/y2 times translation-invariant kernels, all with finite explicit symbol formulas.

The exact H_A mixed moments do not require summing every four-dimensional path separately. For one plane wave fine component \(A_t e^{ik\cdot(x+e_t/2)}\) and ordered preceding set S (axes before t), mean over endpoint z on the centered patch D gives
\[
 E_z I^\pi_{xz}=
 \frac{A_t}{i\hat k_t}e^{ik\cdot x}
 (P_t e^{-ik_t x_t}-1)\prod_{j\in S} P_j e^{-ik_jx_j},
\quad P_j=|D_1|^{-1}\sum_{z_j}e^{ik_j z_j}.
\]
The removable k_t=0 value uses \(E(z_t-x_t)=-x_t\). Average each subset S with its exact \(|S|!(3-|S|)!/24\) multiplicity. The first uniformly-centered frame is minus this full average; weighted recenter subtracts its weighted mean. Every moment in the mixed expression multiplies H_A by a centered degree-one or distinct-axis degree-two polynomial, or by a constant whose mean H_A is exactly zero. Thus the required mixed moments are separable products of exact one-coordinate weighted Fourier moments of degrees at most three. This is the literal original ordered path average, including both directions of a path and midpoint phases, not an independently averaged tag rule.

For residuals \(r_U=a0-Q_1 U=\kappa^{-1}K_0a0\), \(r_V=a1-Q_1 V\), the actual cubic noise cross coefficient is
\[
 \mathcal C_N=\kappa\sum_y\big[r_U(y)\cdot Q_2(B,V)(y)-r_V(y)\cdot Q_2(B,U)(y)\big]
\]
with ordinary scalar pairing in the indicated components. Color signs come from \(Q_2(B,V)\) in −v and \(Q_2(B,U)\) in +w. This is complete original centered P3 noise, no omitted primitive Q2(V,U) term because the affine background residual is exactly zero.

## 5. Anchored affine moments and discrete periodized test
For source at the actual clover root, periodize true *relative moment rows*, not a fictitious periodic affine field. A translation-invariant exponentially localized kernel with a fixed polynomial background input is first differentiated on the cover. The anchored moment is then periodized in the remaining relative source difference, as in the original true lifted-label prescription. For a product appearing above this means, for example, \(\sum_{x\in\mathbb Z^4} x_\mu U(x+\delta_r)V^{per}(x+\delta_s)\). Periodizing the moment-weighted first factor yields the exact finite Fourier sum of the derivative \(i\partial_{k_\mu}\) of its Fourier symbol against the conjugate second factor. This follows from absolute moment summability and Fourier series of the periodized rows; the affine coordinate is measured from the fixed source root. There is no replacement of charged curved action by a diagonal ordinary Fourier multiplier. Nonperiodic y terms of the noise piece similarly pair \(i\partial_{p_\mu}\widehat r\) against the actual translation-invariant kernel of the other factor.

For the fine response, actual (8.15) gives Fourier amplitudes \(A_{0,l}(p)c(p)\). Converting the coarse alias synthesis to ordinary fine full Fourier transform multiplies by L⁴, and \(∂_{k_\mu}=L∂_{p_\mu}\) at fixed alias. Thus in the Wilson moment product the actual multiplier replacing a signed positive link field at shifted midpoint δ is \(i L \partial_{p_\mu}(A_{0,l}c)-\delta_\mu(A_{0,l}c)\), with its phase \(e^{ik\delta}\) retained. The complete fine-counting factor is L⁴ per alias in the normalized coarse momentum sum. The noise residual and predictor output are evaluated in a common coarse basepoint convention (multiply midpoint residual by \(e^{ip_i/2}\) before differentiating for y moments). All of this is a computable periodized true-cover-moment fixture, not a nonquantized affine field on a torus. The primary analytic column bounds ensure such moments exist; numerical derivative enclosures and full exact source contraction remain to be supplied.

## 6. Current computation
An exploratory floating finite-difference Fourier code has implemented these formulas and obtained nonzero cubic pieces on small meshes. These are deliberately not reported as certified values; analytic first derivatives of actual (8.15) and outward finite source sums are the remaining numerical requirement. The centered Q2 formula eliminates the harder second-frame tensor completely for this specific classical cubic calculation. This still does not determine K^O0:K^S2, actual selected inherited source-free data or physical qO normalization.

## Independent audit
Independent 944_ward_math: narrow math ACCEPT exact centered cubic cross with weighted mean-zero frame and gauge-completed A0. Q2 cancellation, −κr·Q2, source −C/32 color contraction, Wilson M_rs, all line/endpoint terms and ordered subset weights correct. Anchored Fourier moment i∂k with phase shift and true L⁴ conversion; not ordinary charged periodic affine. Numerical anchor correction and directed derivative certificate in separate symmetric supplement.
