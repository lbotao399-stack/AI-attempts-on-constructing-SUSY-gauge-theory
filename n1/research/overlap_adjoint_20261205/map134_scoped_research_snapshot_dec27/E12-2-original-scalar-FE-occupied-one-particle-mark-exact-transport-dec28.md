# Original scalar FE null rows as exact occupied one-particle deformations and finite mass response

Signed /root/np_coefficient_rg, Dec28. Primary Words72170af7001bbbb355ebe1409d7f09eb4df5b1f1 (1)–(6), FE674823e519b703f01a1f50f78ac91f3258a65b38 (2),(16),(17) and original Both deletions(1), original exact rectangular occupied transfer blob **99ccc444c8cc938df7160bc6f07061d8c77ef898** (1)–(8) fetched at commit80180b893daa07e25f8b1baec1f8a4d798bcb195, one common original source/fit history. This is an exact source-level **mark evaluator** for the remaining scalar FE pair compensation in the companion full-coordinate F decomposition. It handles scalar and tangent together at all finite ranks, and does not claim a computed value of the final selected compensation series.

## 1. Operator equation on the actual occupied ket, all ranks

Let X be the anticommuting centered operators of Words(1), \(\Psi=\Psi_\Pi\) the actual filled wedge of the Wilson sign projection, \(D=P_+\Pi+P_-(1-\Pi)\). The original equation deletion reads
\[
 \langle\Omega_+,(DX)_i W\Psi\rangle
    =\sum_j[(1-D)C^{-1}]_{ij}
                                  \langle\Omega_+,(\partial_j W)\Psi\rangle
\]
for every complete ordered centered word W. To turn this into a ket identity, move the odd DX past W. For W of odd length (the only nonzero test here), this gives a minus sign. Also
\(\langle\Omega_+,W X_j^\dagger\Psi\rangle
 =\langle\Omega_+,(\partial_j W)\Psi\rangle\) in this case: moving the adjoint to the left leaves the usual ordered contractions, with \((-1)^{k-\ell}=(-1)^{\ell-1}\) for odd k; the unpaired adjoint kills the bra. For even W both sides vanish by filled parity. Unitarity/injectivity of the full coefficient map \(\Phi\) in Words §1 therefore proves the exact operator equality
\[
            \boxed{\ (DX)_i\Psi
                    =-[(1-D)C^{-1}X^\dagger]_i\Psi.\ }
\]
No division by the vacuum coefficient, no assumption that D is invertible, and not just a statement about separated tests.

## 2. Scalar equation row becomes one-particle action in X coordinates

At finite N put \(P_\sigma=(1+\sigma\Gamma)/2\) and use the two local scalar FE rows of the full-coordinate companion:
\[
 \mathcal R_\sigma(f)=2h_N^{-2}
       [X^TC fP_\sigma D X+\operatorname{Tr} fP_\sigma(1-D)]
\]
in operator/source order. Here f is multiplication in sites with a real scalar profile; it commutes with the fixed spin matrices, not assumed to commute with D. This is FE(2) with multiplier \((CP_\sigma)_{ij}X_j\), including its original deletion scalar. Substitute the preceding ket equation. With \(K=C fP_\sigma(1-D)C^{-1}\), the bilinear becomes \(-X^TKX^\dagger\) on the actual ket. The CAR gives
\(-X^TKX^\dagger=-\operatorname{Tr}K+X^{\dagger T}K^TX\), and
\[
       \operatorname{Tr}K=\operatorname{Tr} fP_\sigma(1-D),\qquad
       K^T=(1-D)P_\sigma f .
\]
The trace cancellation is exact in source order. Thus
\[
 \boxed{\ \mathcal R_\sigma(f)\Psi
      =2h_N^{-2} X^{\dagger T}(1-D)P_\sigma f X\Psi.\ }
\]
The physical centered field-order normalized unit FE operator is \(N_\sigma=-h_N^2\mathcal R_\sigma/4\) in the complete source identity (sign/factor already calibrated). Use the above X/operator version for occupation transfer and apply Words' phase only on whole source coefficients.

Take the **actual neutral** scalar row projection. Its raw X bilinear has only neutral charge and possibly ±2 pieces; a neutral row preserves the filled degree of \(\Psi\). The right side has charge \(c_j-c_i\) for \(X_i^\dagger X_j\). Hence in the neutral projection only \(i,j\) of the same chirality survive, as an exact projection of both ket vectors in the exterior Fock degree. Put \(B_+=(1-\Pi)_{++}\), \(B_-=\Pi_{--}\). The neutral rows become
\[
      2h_N^{-2}X_+^{\dagger T}B_+ f X_+\Psi,\qquad
      2h_N^{-2}X_-^{\dagger T}B_- f X_-\Psi .
\]

## 3. Literal original a/a-adjoint one-particle generator

Use exactly Words(1): \(X_+=J_{\rm spin} a_+^\dagger\), \(X_-=a_-\). The scalar profile is real and both diagonal blocks B respect quaternionic reality, with \(B_\sigma^\dagger=B_\sigma\). In the plus block
\[
 X_+^{\dagger T}B_+ f X_+
   =a_+^T(J_{\rm spin}^\dagger B_+ f J_{\rm spin}) a_+^\dagger
   =\operatorname{Tr}(B_+ f)
          -a_+^{\dagger T} f B_+ a_+ .
\]
Indeed \(J^\dagger B f J=\overline B f\), whose transpose is \(fB\). In the minus block the expression is simply \(a_-^{\dagger T}B_- f a_-\). Thus the exact neutral raw scalar FE source is a one-particle occupied mark:
\[
\begin{split}
 \mathcal R_+^{[0]}(f)\Psi
     &=2h_N^{-2}\big[\operatorname{Tr}(fB_+)
                +d\Gamma(A_+(f))\big]\Psi,\qquad
         A_+(f)=-P_+ f(1-\Pi)P_+,\\
 \mathcal R_-^{[0]}(f)\Psi
     &=2h_N^{-2}\,d\Gamma(A_-(f))\Psi,\qquad
         A_-(f)=P_- \Pi fP_- .
\end{split}
\]
Here \(d\Gamma\) is the exterior Lie action, not a new fermion variable. The order of f on the two chiral blocks is important for a nonconstant local profile. In particular A may be non-Hermitian, but it is a perfectly well-defined finite one-particle tangent with original gauge covariance and paired reality. The trace term is part of the same source; it is not divided into a separately fitted vacuum scalar.

On a filled projection wedge, \(d\Gamma(A)\Psi_\Pi=\operatorname{Tr}(\Pi A)\Psi_\Pi+d\Gamma((1-\Pi)A\Pi)\Psi_\Pi\). This is simply replacing each occupied column once, separating its component inside the occupied span. It is exact at every occupied rank.

For a constant global f=1 there is a useful consistency check. On a nontrivial mixed quaternionic line of Words §2 take the occupied vector \(w=(c,s)\), orthogonal vector \((-s,c)\), \(c^2+s^2=1\). Then \(B_+=B_-=s^2\) on the corresponding two blocks. The axial difference uses \(A_+-A_-=-s^2 I\) there; its occupied trace precisely cancels the explicit plus trace. Unmatched plus holes and minus filled lines give the signed degree difference \(\nu\). Consequently
\(\mathcal R_+^{[0]}(1)-\mathcal R_-^{[0]}(1)=2h_N^{-2}\nu\) on the actual ket, equivalently \(N_\Gamma=-\nu/2\), agreeing with the charge-count identity. The Euler sum has \(A_++A_-=\operatorname{diag}(-s^2,s^2)\) and nonzero off-occupied tangent \(\langle(-s,c),A w\rangle=2cs^3\) on such a line. Thus the common scalar even row is a genuine graph deformation, not just a conserved particle-number charge.

## 4. Exact finite mark transport and one-step response of the mass

At each fixed admitted gauge path/auxiliary choice the original spin transfer \(\mathcal C_S\) is linear on the exterior wedge. A source \((a_0+d\Gamma(A))\Psi\) is exactly the coefficient of \(\epsilon\) in
\[
       (1+\epsilon a_0)\,\bigwedge(1+\epsilon A)\Psi ,
       \qquad \epsilon^2=0 .
\]
Thus carry this **same** perturbation of the actual occupied input columns through the full original source program. The primary Rectangular(2) expresses every output coefficient as an augmented exterior product of the input and test columns; differentiate it by replacing each occupied input column once with \(A u\), retaining the actual scalar. This is valid also when the compressed determinant is singular, and hence on all admitted index/saturated components. No determinant inverse is used in that branch.

On an invertible regular compression the actual formulas (3)–(8) give an explicit cheaper evaluator. In the notation of that donor let \(B\) be the displaced graph input, \(M=BKA_F,\ E_h=BKA_GH,\ E_p^\dagger=TA_F,\ Y=-TA_GH\), and change \(B\) to \((1+\epsilon A)B\) with the actual finite one-particle mark A. Differentiating the same compressed inverse yields, in addition to its (8),
\[
 \begin{split}
 \delta\log\lambda&=\operatorname{Tr}(MA),&
 \delta Y&=E_p^\dagger A E_h,\\
 \delta M&=(1-M)AM,&
 \delta E_h&=(1-M)A E_h,\qquad
 \delta E_p^\dagger=-E_p^\dagger A M .
 \end{split}
\]
Indeed \(\delta K=-K A_F A B K\), \(\delta T=-T A_F A B K\); insert these in the original definitions. This fixes all pair covariance, scalar, graph and open-end derivatives in the very same actual row. The original trace prefactor of \(\mathcal R_+\) is added once. For a same-Weyl literal mass pair of plus X letters, both raw letters are creations; the unvaried exact Rectangular(7) contains no pair contraction between them. Differentiate the product of its two open ends using the last formula, and the actual output graph/scalar using the first line. For a minus mass pair use the removal convention and the adjoint of \(\delta E_h\) (real differentiation with the actual anti-linear removal source). Every other marked/unmarked letter uses the same covariance derivative and original ordered pairing signs. Do not keep only the open terms and discard graph/normalization or induced source joins.

This gives an explicit actual finite evaluator for the distinguished scalar FE-source/mass joined coefficients before gauge averaging, including its one-particle transfer to retained fields. With source-free interacting exponent/packing the coarse effective mark is generally a sum of such differentiated occurrences after gauge integration, not a single deterministic one-particle matrix independent of the history. The original connected-source expansion combines those occurrences, with the same actual masks, rare components, scalar/reset factors and source coefficients, at fixed fits. The exact derivative of the entire linear transfer polynomial is still the source insertion's transfer; one need not pretend the interacted coarse state is Gaussian. At a singular compression use the undivided augmented wedge derivative, not the inverse form above.

## 5. Exact missing original coefficient, now with a concrete finite occupied evaluator

Use these derivatives to construct the actual finite two-label connected increments and the complete compact mass reads \(z_s^{R^V}\) of the original Products recursion, with the actual scalar null coefficients \(\alpha_{N,\sigma}\) from the full finite F decomposition and the separate S row retained. The companion exact formula
\[
 \mathsf D_N(V_N)=
     4a_r^4h_N^{-2} B_N^{-1}\operatorname{diag}(\alpha_{+,N},\alpha_{-,N})B_N
          -\sum_s B_s^{-1}z_s^{R^V}
\]
therefore has a literal finite occupied-column implementation: determine the actual effective FE coordinates as in FE(9), form the above one-particle/scalar source at the same regulator, differentiate the original wedge/source transport, then apply the original read-zero/upward inverse scheme and exact finite mass conjugation. Notably one need not estimate a separate residual G contact or differentiate an arbitrary inherited rough E in place of this row. The finite selected aggregate limit already follows from FE Theorem2 and the actual mass Gram.

No numerical evaluation or uniform asymptotic bound for the second term is asserted. In particular the Euler graph deformation in §3 is not eliminated by the axial integer charge identity, and a chirality-preserving one-particle mark is not automatically trivial on the complete connected mass normalization. The early finite-level coefficients and their original field normalization are genuine data of the actual construction. This is an exact source-level supplier and remaining concrete calculation, not unrestricted E12 completion or a flat vacuum correction.


## 6. Free compact mass response at the literal soft principal endpoint

The explicit occupied formulas give a simple free-model check of the remaining compensation. Work in the complete uncut flat numerical model with constant scalar/mass profile tests and the formal external spin constant (soft principal endpoint, not a physical AP zero state). At zero fine momentum the literal massless overlap has \(D(0)=0\), \(\Pi(0)=P_-\). At zero coarse momentum the actual flat open masks have only the principal fine alias by Ends(6)–(8) and the actual principal band inclusion; the high aliases therefore cannot carry an external constant spin read. On this principal block the oblique transfer projection \(M\) in Rectangular(6) is precisely \(P_-\), and \(E_h\) has range in that occupied block while the creation end annihilates it. This is the ordinary flat compatible \(P=H=P_-\) identity at the soft endpoint.

For a global constant scalar FE generator \(A_\sigma\) in §3, both \(A_+(0)=-P_+\) and \(A_-(0)=P_-\) commute with that principal projection. Thus
\[
 \delta Y(0)=0,\qquad
 \delta E_h(0)=(1-M)A_\sigma E_h(0)=0,\qquad
 \delta E_p^\dagger(0)x_+=-E_p^\dagger A_\sigma Mx_+=0
\]
for a surviving plus creation. The mirrored removal read gives zero in the same way. Both mass letters have those principal open ends; their same-type pair is absent. The scalar determinant derivative \(\delta\log\lambda\) multiplies the entire mass source and is removed in the connected logarithm with the same unmarked scalar (including any hard-mode trace). Thus the connected constant-profile compact mass read of the free scalar FE-mark/mass pair is zero in this model.

The check at one step can be continued on a flat history if the scalar mark is kept as its actual differentiated occupied graph and scalar: the outgoing graph variation at the principal zero block is zero, and the next exact principal reproduction again sees no such local mass feed. A constant global profile supplies no off-momentum transfer; hard alias contributions to a mass read with both external constants are killed by the complete actual open principal moments. This is a free numerical check, not a statement about the interacting fixed original \(\alpha_N\) row normalization. A first-positive weak gauge occurrence would also be forbidden in the constant two-spin mass read by gauge parity (leading FE and mass have zero gauge degree, so one such occurrence is odd), provided the actual restored marked model preserves that complete parity. Neither fact bounds the full actual scalar FE row response after multiplication by arbitrarily large \(\alpha_N\); the real physical reference null-coordinate normalization and its scalar compensation remain needed. In particular the bare contact factor from §2 need not be the final original F coefficient.


## 7. Flat Euler tangent normalization on the literal principal rectangular mode

There is also an exact flat check of the scalar equation's kinetic (not mass-pair) principal read. In one fine/coarse chiral two-line principal block, with input occupied vector \((c_f,s_f)\) and spin-blind principal substitution scalar \(S\), the augmented determinant identity (2) maps the output unnormalized occupied vector to
\[
                        (c_f,\ |S|^2 s_f).
\]
Indeed its pairing with an arbitrary test \(z=(z_+,z_-)\) is \(c_f z_- - |S|^2 s_f z_+\). The donor principal zero multiplier is \(|S|^2=L^{-1}\) by Ends(6) (with the exact fine and coarse momentum units). Thus the ratio \(c/s\), whose soft slope determines the massless kinetic symbol, is scaled by L in the correct units. The hard aliases have zero principal open multiplier at zero coarse momentum; their determinants contribute the common scalar, not the normalized slope.

The neutral Euler one-particle deformation of §3 acts as \(A_E=\operatorname{diag}(-s_f^2,s_f^2)\) on the fine matched pair. Its first change of \(c_f/s_f\) relative to itself is \(-2s_f^2\), hence tends to \(-2\) at the massless soft endpoint. In the coarse ratio the same relative change survives exactly since the actual substitution S is held fixed. This shows that the free principal Euler kinetic tangent does **not** accumulate an artificial per-step scale factor under the original flat rectangular transfer, while its local mass compact correction vanishes as in §6. The axial difference acts there as a scalar and has no graph slope. This check is not a uniform interacting anomalous-dimension matrix for the full scalar null block. A proof of such a protected normalized null transport (including the real fitted wave/source corrections, gauge-dependent one-particle tangents and regenerated profile rows) would be sufficient to bound the actual \(\alpha_N\) relative amplitude. It is not inferred here just from the free slope.
