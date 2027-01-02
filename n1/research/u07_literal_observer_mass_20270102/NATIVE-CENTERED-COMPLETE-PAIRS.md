# Actual native centered source sign, complete paired positivity and finite spectral Cauchy

Use the original literal finite U01 orderedWord and leftSourceCoefficient, physical D_m and C on the actual gauge support, and NATIVE-PFAFFIAN-ORIENTATION. This is a direct finite source proof, including arbitrary dependent measured rows on one actual draw; there is no uniform in depth source claim and no physical mass gap assumption.

## 1. Source-order sign and polynomial extension at zero mass

For a physical admitted configuration with positive m, write A=C D_m and p_m=Pf(A)>0, as proved for the actual finite regulator. Use arbitrary complex rows f,h in the original native Slot order. Let B=f^T h-h^T f (skew). Expand the Pfaffian of A+zB via the exterior 2-form. Its derivative at z=0 is the original literal fieldWord with two ordered external rows: the one B factor is precisely the wedge of the f row followed by the h row, and the remaining (N-2)/2 ordered pairs have exactly the original 2^r r! factor. This proves the identity using the original permutation sum, not an independent propagator convention.

Differentiating Pf²=det on this invertible massive matrix gives
\[
 \frac{d}{dz}\operatorname{Pf}(A+zB)|_{z=0}
       =\tfrac12 p_m\operatorname{Tr}(A^{-1}B)
       =-p_m f A^{-1}h^T.
\]
The last sign is exact: Tr(A^-1 f^Th)=h A^-1 f^T=-f A^-1 h^T, while the other rank-one term contributes another minus. The literal native fieldWord is this derivative. Its native leftSourceCoefficient multiplies the two external rows by (-1)^{2(2-1)/2}=-1, so that coefficient is +p_m fD_m^-1 C^-1 h^T. For a higher even list the same original field-order-to-left-source conversion gives the Pfaffian of the restricted skew propagator times exactly one p_m, by expanding the original exterior Gaussian after the invertible linear source completion. This never introduces a second sea factor.

Subtract the original unit contact p_m f C^-1 h^T in those same left-source coordinates. For 0<m<1 the physical centered row is exactly
\[
  (1-m)p_m f K_m C^{-1}h^T,\qquad K_m=(1-D)D_m^{-1}.
\]
Indeed D_m^-1=I+(1-m)K_m. The left numerator and the unit term are polynomials by NATIVE-FINITE-MASS-INTEGRAL. Their difference vanishes at m=1 (A_1=C, actual p_1=+1), so is exactly divisible by 1-m as a polynomial over the complex coefficients of this one configuration. The resulting unscaled centered W_m(f,h) equals p_m f K_m C^-1 h^T for 0<m<1, and has its polynomial meaning at m=0 and m=1. There is no massless inverse on a zero-vacuum configuration. This is the literal centered source on the same physical ket; at every degree the analogous contact-exponential and external scale polynomial identity of original Action(1)–(3) uses the actual complete signed mass birth.

## 2. Physical accretive K and exact signed complete-pair positivity

The actual physical half-overlap D is normal and Re D=D^*D (V=2D-I unitary). Its D_m commutes with D,D*, and the original native charge, conjugate-real and Gamma identities give K_m^T C=C K_m and J bar K_m J^-1=K_m, K_m*=Gamma K_m Gamma. Using the physical affine mass law,
\[
 (1-D)D_m^*=m(1-D)+(1-m)(1-D)D^*.
\]
The second term is anti-Hermitian, Re(1-D)=1-D*D, and (1-D)(1-D)*=1-D*D. Multiplying by the common positive inverse of D_m D_m* yields the exact **physical** identity
\[
                \operatorname{Re}K_m=m K_m K_m^* .
\]
This is accretivity of the centered massive response, not a lower gap on K itself. At m>0, ||K_m||≤1/m follows from physical singular values of D_m and ||1-D||≤1. In particular K_m may be zero on part of the spectrum.

Take any r rows f_i on the same actual draw, each of one chirality sigma_i=±1, and their genuine partners f'_i=bar f_i J in the actual native Weyl order. Rows may be dependent or even coincide. Let F stack (f_1,f'_1,...,f_r,f'_r), J_r the direct sum of [0,1;-1,0], and S the diagonal repeating each sigma_i twice. Exact physical partner and chirality relations are
\[
 \bar F J=J_r F,\quad F^T J_r=J F^*,\quad \Gamma F^*=F^* S .
\]
They use the same physical J and Gamma proved in NATIVE-PFAFFIAN-ORIENTATION; in particular S commutes with J_r. Define G=F K_m F* and the actual restricted skew centered matrix M=F K_m C^-1 F^T. Since C^-1=Gamma J and C^-1 is skew, the K charge identity proves M^T=-M. The partner identities show M J_r=-G S, i.e.
\[
 M=G S J_r,\qquad J_r\bar G J_r^{-1}=G,\qquad
 \operatorname{Re}G=m F K_m K_m^* F^*\succeq0 .
\]
For clarity, J_r bar F=FJ follows from the first relation and J²=J_r²=-I; inserting it and F^T J_r=J F* gives the displayed real structure exactly. This proves all stated skew/reality conditions for the actual physical chiral F and its ordered partners, not for an arbitrary accretive matrix.

For epsilon>0 and 0≤t≤1 define M_{t,epsilon}=(tG+epsilon I)S J_r. It is skew because M is skew and S J_r is skew. Its real structure is J_r bar M_{t,epsilon} J_r^-1=M_{t,epsilon}; orthogonal J_r with det=1 makes the actual Pfaffian real by congruence. Its determinant is det(tG+epsilon I)>0: accretivity plus epsilon implies invertibility, the quaternionic reality gives real determinant, and its continuous nonzero sign is positive at t=0; det S=det J_r=1. The Pfaffian is therefore nonzero through this path. At t=0 it is epsilon^r prod_i sigma_i (exact ordered two-slot blocks). Continuity of its real sign gives
\[
 (\prod_i\sigma_i)\operatorname{Pf}(M_{1,\epsilon})>0 .
\]
Finally epsilon→0 proves nonnegative signed complete-pair Pfaffian for the actual F, including rank-deficient and mixed-chirality cases. Multiply by the one positive physical p_m. Thus every ordered complete signed source reading on one physical draw is nonnegative, including complete paired rows already joined on a shared draw. The argument is a finite algebraic consequence of the actual massive accretivity and real structure; it does not rely on a massless pure-state norm equality for a massive state. At m=0 the same statement follows by continuity of the actual centered complete-line polynomial, including full saturated coefficients at physical zero vacuum.

The independent exact check in check_native_complete_pairs.py verifies the native ordered-word sign on small skew matrices and the paired identities/sign on rational half-overlap algebra test matrices with the same real/charge relations, including repeated rows. These are diagnostics of the algebra, not claims that those small test matrices are physical SU(2) configurations.

## 3. Actual normalized spectral Cauchy and complete-line majorant

For a single f of chirality sigma, its actual partner gives C^-1(f')^T=sigma f*. Its diagonal Weyl quadratic has no anti-Hermitian part because K_m*=Gamma K_m Gamma. Hence the special signed positive source is
\[
 P_m(f):=\sigma W_m(f,f')=p_m f\operatorname{Re}K_m f^*
                   =p_m m\|fK_m\|².
\]
Use whole singular spaces E_c of the physical D, not independently selected vectors at degenerate eigenvalues. Since D*D=Re D and D and D* both intertwine C under transpose, the whole (E_c) do also (spectral polynomial interpolation on the finite distinct real eigenvalues). K_m commutes with these actual E_c. For every other row h on that same draw,
\[
 \sum_c |f E_c K_m C^{-1}h^T|
    \le\|fK_m\|\|h\|\le\|f\|\|h\|/m
\]
by orthogonality of the row and column pieces and counting-norm Cauchy. Both whole-space chirality and actual projection heights are preserved; no choice of eigenvector signs or independent field. Use the physical positive finite sea probability (with the original auxiliary probability kernels if present), dP_m=p_m dmu/Z_m, where Z_m is the actual same integrated native denominator and dmu contains the original gaugeDensity/Haar. For bounded h this gives
\[
 \mathbb E_m \sum_c |fE_c K_m C^{-1}h^T|
 \le (\sup\|h\|)\sqrt{[P_m(f)]_m/m},
 \quad [P_m(f)]_m=Z_m^{-1}\int P_m(f)d\mu .
\]
The true signed integral is taken before inserting arbitrary multipliers. Positivity proved in §2 is why this inequality applies also to an actual signed difference row chosen on a shared history. The unit contact has the independent bound ||f||||h||, no inverse mass. Nothing here estimates the left side at m=0 by an inverse or asserts uniform in cutoff moment bounds.

For the entire massive retained vector or a fixed partial original labelled list, expand the true U_m into subsets S of signed complete microscopic lines. At fixed S, append these lines in physical raw order to each of the two factors in the original massless paired norm identity (Square/Norm); coefficient extraction of every appended strength squared keeps exactly those complete lines on both sides, with no assignment of a line to just one factor. The true nonnegative complete readings are as above, also at m=0 by polynomial extension; repeated physical coordinates vanish if repeated in that full raw word, and coincident but distinct rows are allowed. Let P^S(A) be the original complete-line summed reading with A of the partial list compulsory and all retained output choices summed, for that fixed appended set. Original Square/Norm on the unchanged physical pure occupied ket gives the fixed-S bound ||T_I^S||≤sum_{A subset I} sqrt(P^S(A)P^S(I\setminus A)), with the original output-bra read kept. This is the original massless algebra on each fixed appended set, not a massive pure-state identity.

Triangle sum over S with its actual positive coefficient m^{|S|}, and Cauchy on that sum for each actual A:
\[
 \|T_I^m\|\le\sum_{A\subset I}
       \sqrt{P_{m,s}(A)P_{m,s}(I\setminus A)},\quad
 P_{m,s}(A)=\sum_S m^{|S|}P^S(A).
\]
The coefficient P_{m,s}(A) is the original same positive full appended complete-line reading on that actual history. For the empty I this yields the desired linear positive majorant ||T_s^m||≤P_{m,s}(empty), preserving the physical single p_m and same fixed output bra. This is an inequality, not equality of the norm of the mass-decorated vector with a linear reading. It remains valid including zero-vacuum strata, because the original fixed-S pure-state identity and true finite source polynomial require no inverse D there.

This closes the finite source-order, sign, complete-pair positivity and spectral Cauchy precursor on the actual literal physical regulator. The still separate step is the actual corrected all-depth local/marked integrated hit and normalized source bound for that same output bra and physical history; finite positivity or finite coefficient integrability cannot provide its depth-independent norm or the selected Ward determinant.
