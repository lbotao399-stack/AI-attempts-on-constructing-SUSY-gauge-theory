# C15: chiral stability and spectral count concentration on each actual gauge history

Start from the positive multiaffine pressure polynomial of 13:42, in the actual real charge-compatible mixed-Weyl frame, with both charge partners assigned the same activity. Keep the original fine gauge configuration \(U\), later integrating in the actual scalar tilt only if needed. The auxiliary \(0<m<1\) regularization is used only for finite algebra and removed coefficientwise.

Let \(K_m=PD_m^{-1}P-I\). Its diagonal Weyl blocks \(X_\pm\) are Hermitian positive semidefinite by \(\Re K_m\succeq0\); by gamma-five Hermiticity the off-diagonal blocks are \(M,-M^\dagger\). With plus/minus activity matrices \(A,B\) repeating values within each charge pair, the normalized scalar divided by \(p_m\) is
\[
 \det\begin{pmatrix}I+A^{1/2}X_+A^{1/2}&A^{1/2}M B^{1/2}\\
       -B^{1/2}M^\dagger A^{1/2}& I+B^{1/2}X_-B^{1/2}\end{pmatrix}^{1/2}.
\]
The square root is the polynomial Pfaffian branch at zero activity. For each fixed \(B\ge0\) its Schur complement is
\[
 H_+=X_++M B^{1/2}(I+B^{1/2}X_-B^{1/2})^{-1}B^{1/2}M^\dagger\succeq0,
\qquad
 F_m(A,B)=F_m(0,B)\det(I+H_+^{1/2} A H_+^{1/2})^{1/2}.
\]
There is no upper loss from a sign-indefinite Schur term: the original off-diagonal minus sign makes the correction positive. The charge-skew relation \(K_m^T J=J K_m\) together with \(\Gamma K_m\Gamma=K_m^\dagger\) gives commutation with the antiunitary \(\Gamma J\mathcal K\), \(\mathcal K\) conjugation in the real frame. It squares to \(-1\) and preserves the Weyl spaces. All real activity blocks and \(H_+\) respect it.

## Any same-chirality subset has a conditional Poisson-binomial count

Hold all activities except on a chosen subset \(I\) of complete plus charge pairs fixed and nonnegative. Scale all its activities by \(t\ge0\). Eliminate the fixed part of the plus determinant as well: with \(A(t)=A_R+tA_I\), \(A_R,A_I\ge0\) supported on disjoint sets,
\[
 \frac{F_m(A_R+t A_I,B)}{F_m(A_R+A_I,B)}
  =\prod_{j}\frac{1+t\lambda_j}{1+\lambda_j},
\quad
 L=(I+H_+^{1/2}A_RH_+^{1/2})^{-1/2}
       H_+^{1/2}A_I H_+^{1/2}
       (I+H_+^{1/2}A_RH_+^{1/2})^{-1/2}.
\]
Here \(\lambda_j\ge0\) lists one eigenvalue per antiunitary pair of \(L\) (including zero if needed); at most \(|I|\) are nonzero. The formula is the ordinary determinant splitting by the fixed positive matrix and keeps all original cross-Weyl amplitudes. Under the pressure activity occupancy law at this fixed \(U\), the left hand side is the generating polynomial of the count \(N_I\). Thus it is identically the law of independent Bernoulli variables with probabilities \(\lambda_j/(1+\lambda_j)\). This concerns the *count* on a selected same-chirality subset, not independent site occupancies or mixed-chirality counts.

At every saturated singular field with nonzero normalized scalar at the specified activities, \(m\downarrow0\) gives the same conclusion: the finite-degree normalized generating polynomial converges coefficientwise by the previous raw polynomial limit, and the \(|I|\) probabilities, padded with zeros and ordered, have convergent subsequences in \([0,1]^{|I|}\). The limiting polynomial has that product form, allowing deterministic occupied pairs in the *count law*. This does not assert that a deterministic list of specific sites is occupied. On a full one-chirality set, at least \(h_\pm/2\) Bernoulli summands are deterministic ones, by the exact kernel degree selection. The statement applies only where the raw scalar weight is nonzero.

For any such subset, write \(V_I=\mathrm{Var}_U N_I\), \(M_I=\mathbb E_U N_I\). The ordinary centered Bernoulli generating function gives
\[
 \Pr_U(N_I-M_I\ge x)
 \le \exp[-x^2/(2(V_I+x/3))],\quad x\ge0 ,
\]
with the corresponding lower-tail bound. For example, termwise \(\mathbb E e^{t(Y-\mathbb E Y)}\le
 \exp(\mathrm{Var}(Y)(e^t-1-t))\) for signed centered \(\pm(Y-\mathbb E Y)\), since \(|Y-\mathbb E Y|\le1\) and the moments of order at least two are at most its variance in absolute value. Multiply independent probabilities and use \(e^t-1-t\le t^2/[2(1-t/3)]\) for \(0\le t<3\) by the series. Therefore averaging over the true scalar gauge tilt requires only fluctuations of the gauge-dependent center and variance, e.g. splitting histories by a verified bound on \(M_I\) and \(V_I\); this is not unconditional concentration at the integrated mean.

## Multivariate one-chirality stability (fixed opposite activities)

On the regulated fields, the polynomial in the plus activities at fixed nonnegative minus activities has no zeros when all its plus arguments are in the open upper half-plane. Indeed if \((I+H_+^{1/2} A H_+^{1/2})x=0\), its imaginary quadratic form forces \(H_+^{1/2}x=0\), hence \(x=0\). This nonvanishing transfers to the Pf branch since the determinant is its square up to a nonzero fixed multiplier. The coefficientwise massless limit at a saturated singular field has the same property or is identically zero: if a nonzero limit vanished at an interior complex point, restrict the sequence to a sufficiently small complex line through that point with nonidentically-zero limit and apply the one-variable nonvanishing limit theorem. No multivariate stability for both chiralities simultaneously or after gauge averaging is asserted. The remaining C15 targets are the original scalar-tilted gauge covariance, conditional upper scalar pressure and extensive local interaction norm.

The exact fixtures below check the determinant Schur transfer on real GW blocks including a literal zero-mode fine GW block evaluated with the auxiliary positive regulator (the singular limit is proved separately above); positivity and spectral pairing use the operator argument above.

Replay: 28,420 exact determinant identities for the opposite-Weyl and selected-subset Schur transfers, including nontrivial real GW compressions.
