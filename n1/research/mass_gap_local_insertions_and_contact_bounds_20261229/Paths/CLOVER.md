# The quarter coefficient in the original gauge-equation contact

This note proves a leading asymptotic for a specified microscopic coefficient, including the retained-history action of the marked singleton. It uses the pressure and saturation inputs at [the pinned commit](SOURCES.tsv). A finite-grid identity for general weights and an explicit passage through the local unpaired expansion give the result. The conclusion concerns $a_N^3$ times the original coefficient. No finite part at the unscaled normalization is inferred.

## 1. Rows and statement

Use the setup of [LOCAL](LOCAL.md) with smooth fixed profiles in the pair under consideration. Use the order $U,\xi_i$ in Pairs §1. The numbers $P_N$ include the vacuum integral, no auxiliary output, the old left-source sign and the original phase. In the row identities below the common factor $Z_N$ is omitted. The symbols $G_W,G_w$ denote the entire measured Wilson and collar rows with $1/(h_Nt_N)$. WardForce (2), Curvature (3) and Super (7), (9), (9a) give the exact row identities
$$
 \mathcal E_2+b_6=G_W+G_w,\qquad
 \mathcal E_2+b_6+b_4=G_W,\qquad
 \mathcal E_2+b_6+b_4+b_3=O_3 .
$$
They hold also at the direct hit. In particular the cubic and both one-slot corrections cancel in the first sum with their specified field-order signs.

For the sixteen original local columns $h$, define $\Gamma_h$ as the color-contracted spin matrix with $\gamma_\nu$ on the left. Apply the original chiral projections, $C^{-1}$ on the right and the common source convention. Before these final operations the table is
$$
\begin{array}{c|l}
 h &\Gamma_h\\ \hline
 \text{six clovers, six polars},\ n &0\\
 X &\tfrac32(\gamma_1-\gamma_2)\\
 e & 2(\gamma_1-\gamma_2)/\sqrt{\pi}\\
 f &\dfrac{\sqrt\pi}{2\sqrt{1-\rho^2}}\big[(\gamma_1-\gamma_3)-\rho(\gamma_1-\gamma_2)\big] .
\end{array}
$$
Here $X,Y$ are the negative $12,13$ faces, $(e,f,n)$ their frame in Target §2 and $\rho$ their infinite Gaussian one-color correlation. For finite identities use the literal scale of each source. Write $g=2/\sqrt{\beta_{\rm bare}}$ for the face convention of Table §1 and $d_N=g\sqrt{a_N}Z_N/(h_Nt_N)$. Modulus §1 gives $g/(2/\sqrt{\beta_N})\to1$, so the pre-shift convention has the same leading scaled coefficient. For arbitrary uniformly bounded deterministic $b_o$ the comparison of means uses the discrete factor $a_N^4\sum_o b_o$. Its continuum integral is used only when the corresponding quadrature converges, in particular for the fixed smooth tests of (C1). For a fixed diagonal pair test write $L_h(\Phi)=\int\Gamma_h\,\Phi(x,x)\,dx$ with those spin and sign operations. Then
$$
 a_N^3 P_N(Z_N U,\xi_h;\Phi)=d_N c_U L_h(\Phi)+o(1),
 \qquad
 \begin{array}{c|cccc}
 U &\mathcal E_2,\ G_W,\ G_W+G_w & b_6,\ b_4 & b_3 & O_3\\ \hline
 c_U & 1 & 0 & -3/4 & 1/4 .
 \end{array}                                                     \tag{C1}
$$
The displayed $U$'s in (C1) are the row names before multiplication by $Z_N$. Modulus (1)–(3) makes $d_N$ bounded above and away from zero at sufficiently large selected periods, with iterated limit $\sqrt{a_{\rm line}}/(2|\kappa|)$ in its convention. The cutoff limit is always taken first.

For $A=\{i\}$ in the marked physical coefficient, (C1) multiplies the actual elementary complement and shuffle in LOCAL (L6), with error $o(1)$ in retained total variation. It also gives the leading term of the prescribed single near insertion, carrying its actual sign. This includes all scalar entries of the complement. There can be no cancellation of the leading $X$ signal in the sum defining $O_3$ for a permissible nonzero spin component and a pair of profiles with nonzero diagonal integral. This is an obstruction to an unscaled finite limit of that specified raw number. It is compatible with the separate subtractions in the complete Ward comparison.

## 2. A finite-grid calculation with the actual phases

Use one color and the Gaussian curl projection of Moments §2. On a periodic cube of side $L\ge3$, take $k_i=2\pi m_i/L$, $z_i=e^{\mathrm i k_i}$, $c_i=z_i-1$, $b_i=1-z_i^{-1}$, $x_i=|c_i|^2$, $q(x)=1-x/4$ and $D=\sum_i x_i$. For nonzero momentum use bond covariance $I/D$ before applying the curl, with the zero mode set to zero. This realizes the prescribed orthogonal projection since the curl Gram matrix is $D$ times the projection off the longitudinal line.

Write $F_{\mu\nu}=c_\mu A_\nu-c_\nu A_\mu$ temporarily for the linear face. For a real function $w$ on the one-dimensional spectrum set
$$
 H_\nu(w)=\tfrac12(1+z_\nu^{-1})
       \sum_{\mu\ne\nu} w(x_\mu)b_\mu F_{\mu\nu}.
$$
The Wilson derivative has $w=1$ by Curvature §2. Its sign comes from negating the transpose of the curl, then averaging the two adjacent links. The clover has multiplier $(1+z_\mu^{-1})(1+z_\nu^{-1})/4$. Its central derivative has $w=q$ because
$$
 (z_\mu-z_\mu^{-1})(1+z_\mu^{-1})/4=q(x_\mu)b_\mu .
$$
These are the literal $1/8$ clover of Bare §2 and $1/2$ central difference of Bare §3. The spatial negative face has multiplier $X=(z_1z_2)^{-1}F_{12}$. For $\nu=1$ the two nonzero common bond components give the numerator
$$
 -\tfrac12(1+z_1)c_2
  \big[w(x_2)(x_1+x_2)+w(x_3)x_3+w(x_4)x_4\big].
$$
Indeed $b_i c_i=-x_i$ and the conjugated components of $X$ are $z_1z_2 b_2,-z_1z_2 b_1$. Averaging the two independent reflections of coordinates 1 and 2 sends the prefactor to $q(x_1)x_2/2$. Set $a,b,c,d=x_1,x_2,x_3,x_4$ just in this computation. Define
$$
 K_w=\frac{q(a)b\{w(b)(a+b)+w(c)c+w(d)d\}}{2D},\qquad
 E_w(a,b,c,d)=\frac{q(a)bc(w(c)-w(b))}{2D}.
$$
All quotients here are zero at the zero mode. At every grid point
$$
 K_w=\tfrac12 q(a)b\,w(b)+E_w(a,b,c,d)+E_w(a,b,d,c).
$$
The second term cancels under exchange of coordinates 2 and 3. The third cancels under exchange of 2 and 4. With normalized one-dimensional averages denoted by brackets, the contraction is therefore exactly
$$
                  \tfrac12\langle q(x)\rangle\langle x w(x)\rangle .
$$
The cyclic shift multiplies $z,z^2$ by nontrivial phases for $L\ge3$. Hence their sums vanish, $\langle x\rangle=2$, $\langle x^2\rangle=6$, and the answer is $1/2$ for Wilson and $1/8$ for clover. No finite-volume extrapolation enters this ratio. The finite averages pass to the infinite projection by boundedness and continuity off zero for these two weights.

[ContactClover](../XuGap/ContactClover.lean) proves the fourfold identity for arbitrary weights from the reflected kernel including the zero mode. [ContactRoots](../XuGap/ContactRoots.lean) derives both moments and the ratio from a phase orbit. On this grid the orbit shift is $m\mapsto m+1\bmod L$ with multiplier $e^{2\pi\mathrm i/L}$. [ContactSymbol](../XuGap/ContactSymbol.lean) checks the central factor, the displaced-face phase, the two bond products, both coordinate reflections and the exact two complex sums. The reflection permutation is $m\mapsto -m\bmod L$. Identifying the physical stencils and their joint covariance remains a mathematical input.

## 3. Joint readings and transfer to the original integral

Swapping 1 and 2 reverses the face orientation. A reflection of an axis outside the face reverses the corresponding vector component while leaving the face fixed. The same argument gives the $13$ table. Under simultaneous inversion of all coordinates a centered clover is even while either divergence is odd. Consequently the centered Gaussian vector $H(q)-H(1)/4$ is uncorrelated with the joint vector of the two negative faces and all six centered clovers, in every color. Joint Gaussianity implies independence even if that vector has a singular covariance. In particular the same quarter relation holds for every measurable function of that joint vector with integrable products. The original transfer here is asserted only for the sixteen stated columns. E2K0 §4 gives the Wilson readings by regression with the actual frame conventions. Explicitly its one-color covariances with the two faces are $r_X=(\delta_{\nu1}-\delta_{\nu2})/2$, $r_Y=(\delta_{\nu1}-\delta_{\nu3})/2$. The Maxwell and Rayleigh expectations of $|X|$ and the perpendicular innovation are $2/\sqrt\pi$ and $\sqrt{\pi(1-\rho^2)}/2$. The color sums are $3r_X,4r_X/\sqrt\pi,\sqrt\pi(r_Y-\rho r_X)/\sqrt{1-\rho^2},0$ in order $X,e,f,n$. There is no further color average.

We justify the shifted clover transfer explicitly. In the original integral take
$$
 H^{(N)}_\nu(o)=g^{-1}\sum_\mu \nabla_\mu^c F_{\mu\nu}^{\rm clover}(o).
$$
Products $H^{(N)}_\nu(o)\cdot h(o)$ are gauge singlets on a fixed stencil. On the good interiors of Moments §2 require also the translated clover leaves and the one-link transports to stay in the same box. Use $B=\lfloor\beta^{1/12}\rfloor$, $\delta=\beta^{-1/60}$, $R=C_1\sqrt{1+\log\beta}$. By TwoFaces (3) the largest link logarithm in the tree frame is $O(B^{5/2}/\sqrt\beta)$. Each transported scaled leaf changes from its linear expression by $O(B^{-1})$. Indeed the additional transport error is bounded by $C\sqrt\beta\max_e|X_e|^2\le C B^5/\sqrt\beta$ in that frame. This applies to the finite signed sum. The extra omitted boundary has relative size $O(B^{-1})$. Its scaled square cost is covered by the omitted Gaussian and crossing-face estimates of TwoFaces §2 with bounded multiplicity, since the transport preserves the adjoint norm.

For the resulting linear map each input face is used a bounded number of times with bounded coefficients. Its incidence norm, Gaussian clamp estimates and the $CR^2/(\delta n^2)$ Lipschitz bound of Moments §2 are thus unchanged up to constants, with $n=d/a_N$. The rank cutoffs are those on the original frame and polar only. The good-chart error $CR^2/(B\delta)$ and open-to-periodic Gaussian error $CR^2/(\sqrt B\delta)$ are $O(\delta)$. The latter uses exactly the common projection rank bound $Cn^4/B$ of Moments lines 262–279. The terminal periodic covariance uses a fixed finite number of translated rows, with bounded multipliers and the same $C/|k|$ derivative off zero. The remaining coupling costs $CR^2/(\delta\sqrt n)$. Clamp and rank removal use the same original column square bounds and Cauchy–Schwarz.

Use the pure-gauge comparison of Moments through line 297. For the massless law with spin antiperiodic on all four axes use Table §4 and AP §4 (D02.2), with the bare inverse coupling $\beta$, $\ell_\beta=1+\log\beta$ and $n=d/a_N$. At fixed selected period $\beta/\log n$ stays in a compact positive interval. The log second moment of the normalized density relative to pure gauge is at most
$$
C n^4(\ell_\beta^2/\beta+\ell_\beta^{17}/\beta^2)
      =o(n^4\delta^4/R^4).
$$
Hence Cauchy–Schwarz preserves an exponential bound on the exceptional probability with a smaller constant in the exponent. The pointwise $C\beta$ envelope makes its contribution negligible. Translating a spin seam by the determinant-one change of variables gives the same vacuum mean at each site. This proves the claimed convergence for the translated stencil under the original four-axis law.

In the Pairs number for $O_3$ the shift is at the root and has original weight $a_N^{3/2}h C^{-1}$. After multiplying by $a_N^3$, the coefficient in front of the vacuum dot product is precisely $d_N a_N^4$ at each root. The diagonal sum gives (C1). For $\mathcal E_2$ use E2K0 §§1–4, E2Kplus §§3–4 and the profile remainder in Pairs §5. In particular the actual weighted collar, the two one-slot corrections and the cubic vanish only at this scale. E2K0 treats the logarithmic cutoff with the derivative still attached to its face weight. It also identifies the $G_W$ term separately. This proves all entries by the exact row identities. No constant spinor test on the antiperiodic torus is used. The Taylor operation is on the measured argument on common short lifts with the prescribed spin transitions. The separate positive central derivative in CurrentCorrection is a different operation.

## 4. Two consequences on the same history

**Separated physical rows with local spectators.** Take $r$ separated microscopic rows chosen from (C1), in the class of Pairs, and a fixed ordered local elementary list. Use fixed product profiles. For $a_N^{3r}Y$, the leading term is the sum over injections of the $r$ physical labels into distinct equation labels. Each term is the product of the $r$ entries $d_Nc_U L_h$, the original shuffle, and the actual elementary coefficient remaining after the matched labels are omitted. The error is $o(1)$ in the retained variation norm. Indeed expand the exact $e^P\widehat Y$ of Pairs (1). A missing pair saves three powers and an ordinary pair saves one, up to arbitrarily small losses. In a full equation matching no physical row remains, so its complementary coefficient is uniformly bounded by Complement (1). This permits the replacement by (C1) despite the absence of a power estimate on the pressure error. An empty matching sum gives zero at this scale. The proof keeps the massive numerical factors intact until multiplication by the specified power of $a_N$.

**One distinguished direct hit before projection.** For the linear $O_3$ row one may strengthen the single-hit statement when the other labels form a physical elementary list in Complement (1), including its allowed completed rows. Fix a factorized bounded test on the struck local column and on the root. Require the other elementary coefficient to be independent of the root site, with all original scalar, centered and output contributions. There are no additional physical rows or curvature observations in this assertion. After the hit put $Y_0=a_N^4\sum_o b_o H^{(N)}_\nu(o)\cdot h(o)$, $m_N=\mathbb E_0Y_0$, with deterministic uniformly bounded $b_o$. On the **full unprojected history** the difference between $Y_0[\widetilde{\mathcal Y}]_K$ and $m_N[\widetilde{\mathcal Y}]_K$ has norm
$$
 \mathcal Z^{-1}\int |Y_0-m_N|\,\|[\widetilde{\mathcal Y}]_K\|\,d\mu
                 \le C(1+y)^C(a_N^{1/100}+a_N^{5/4}).            \tag{C2}
$$
To prove this, first use Complement (1) on the difference from $[Z_{\rm c}]_K T$. The scalar factor is bounded by a polynomial in $1+y$, since the stencil is finite and $a_N^4$ pays the volume. On the remaining term the scalar entries of $Z_{\rm c}$ also have that pointwise bound by Complement lines 211–213. Apply Local (3) to the actual averaged singlet and Cauchy–Schwarz against $d|\rho_t|$, whose mass is bounded at fixed $t,d$. This gives the second power in (C2). The same proof applies to the smooth Wilson row with its finite transported face expression. For the fixed smooth tests with convergent quadrature, multiplying by $d_N$ and applying the means proved above gives the quarter relation in full variation for these two distinguished hits with the very same complement. This last assertion does not extend the $\mathcal E_2$ cubic or collar pressure error to arbitrary fine-history observations.

The scaled relation supplies neither an $O(a_N^{-2})$ unscaled remainder nor a vanishing finite part. In particular it cannot be substituted for a cutoff number inside an unscaled inverse. It is a result about the original physical source coefficients on the stated domains and leaves the general E10.2 and U04 decisions open.
