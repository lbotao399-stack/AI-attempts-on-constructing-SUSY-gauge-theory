# Local finite-rank positive mass comparison for exact overlap source coefficients

This is a source-weighted comparison under the **original** overlap law, not a choice of a different physical mass trajectory. Work with the actual dimensionless donor \(D=(1+\gamma_5\operatorname{sign}H)/2\). For real \(0<m\le1\) let \(D_m=(1-m)D+mI\). The GW circle/normality gives \(\Re D_m\ge mI\); the actual orientation gives a strictly positive source-free Majorana Pfaffian of \(C D_m\). A local positive mass insertion may be used only as a comparand.

Choose an orthogonal projection \(P\) on a (possibly gauge-dependent) finite source-support subspace \(B\) satisfying \(P^\top C=CP\). A site-set projection is an example. Closing the span of the \(2r\) conjugated source rows under the charge antiunitary gives a C-compatible complex subspace of rank at most \(4r\). For a comparison with a real oriented Pfaffian additionally require that \(P\) commute with the donor's reality antiunitary (for a C-compatible projection it is enough also to commute with chirality in the actual donor conventions). Closing under both symmetries gives a rank bound at most \(8r\); without this extra condition the absolute comparison below still applies. If the chosen span changes rank, apply the arguments pointwise or take the same rank upper bound. Require a covariantly defined measurable \(P\) for a gauge-invariant comparand. No smooth choice of frames over topological sectors is required, as both quantities are raw original-frame polynomials at each gauge field.

Define the original oriented \(p_m(U)=\operatorname{Pf}(CD_m)\) and the comparison \(p_{m,\delta B}(U)=\operatorname{Pf}(C(D_m+\delta P))\) for \(\delta>0\). Accretivity on that whole interval prevents determinant zeros. When \(P\) also preserves the donor reality, the comparison Pfaffian is real and therefore retains the original positive orientation. C-compatibility alone only ensures skewness, not reality: for general compatible \(P\) define the positive comparand to be \(\left|p_{m,\delta B}\right|\). In an orthonormal split \(B\oplus E\) the charge form is block diagonal by the compatibility condition. Write \(S\) for the actual Schur complement of \(D_{m,EE}\) on \(B\). It is strictly accretive: test \(D_m\) on \((x,-D_{m,EE}^{-1}D_{m,EB}x)\) to get
\[
 \Re\langle x,Sx\rangle\ge m\|x\|^2.
\]
It obeys the same charge transpose relation on \(B\), so \(C_B S\) is skew and its singular values occur in equal pairs. For the comparison, the **entire** modification of this Schur block is \(S+\delta I_B\); the eliminated Pfaffian factor is literally unchanged. The actual retained singular values \(s_i\) counted one per pair and the comparison \(s_i^\delta\), both ordered increasingly, satisfy
\[
 (S+\delta I)^\dagger(S+\delta I)\succeq S^\dagger S+\delta^2 I,\qquad
 s_i^\delta\ge\sqrt{s_i^2+\delta^2}.
\]
No smallness, normality of the Schur block, or positive geometric gauge gap at \(m=0\) is needed.

For an insertion of \(2r\) original linear source rows \(J\) supported on \(B\), its full raw signed Gaussian contraction at \(m>0\) is up to the fixed source ordering
\[
 F_{m,J}=p_m\,\operatorname{Pf}\big[J S^{-1} C_B^{-1}J^\top\big].
\]
Exterior operator norms, determinant-as-Pfaffian-square and the paired singular values give
\[
 \big|\operatorname{Pf}(J S^{-1} C_B^{-1}J^\top)\big|
 \le \|\wedge^{2r}J\|\prod_{i=1}^r s_i^{-1}.
\]
Multiplying by the *actual* full vacuum cancels those potentially singular \(r\) factors. Hence
\[
 |F_{m,J}(U)|\le
 \delta^{-r}\|\wedge^{2r}J(U)\|\,\left|p_{m,\delta B}(U)\right|.
\]
This argument includes pointwise zero modes at \(m=0\) by polynomial/continuity of raw source coefficients and comparison Pfaffians as \(m\downarrow0\); do not divide by \(p_0\) at such fields. Finite sums and bounded spectator factors are included by the same absolute estimate. Thus under the **same original gauge measure**, including the exact compact collar and both AP arcs, the actual normalized absolute expectation is bounded by
\[
 \delta^{-r}\sup_U\|\wedge^{2r}J(U)\|\,
 \frac{\int|p_{m,\delta B}|\,dW}{Z_m}.
\]
For \(m>0\) there is the elementary nonextensive bound \(\int|p_{m,\delta B}|dW/Z_m\le(1+\delta/m)^{\dim B/2}\) with a dimension bound used if \(P\) varies, by the exact Pfaffian square ratio \(\det(I+\delta S^{-1})\). The estimate is volume independent at fixed degree when using the source-span projector and \(\delta\lesssim m\), even for long smeared rows, but then it does not solve massless scaling. A useful next C14 target is a uniform comparison at \(\delta\) of physical resolution order, for an admitted source family on the actual critical history, including \(m=0\) saturation sectors. That rank-lifted partition ratio (and all physical source renormalization/contact factors) remains unproved. Neither the comparison measure nor its possibly gauge-dependent \(P\) is inserted in place of the original theory, and no C14/score claim follows from this bound alone.

Independent audit required the stated distinction between the charge-transpose and reality symmetries for arbitrary source-span projections. It verified the Schur/exterior/zero-limit argument with the absolute comparand, or the strictly positive oriented comparand when both symmetries are preserved. The separate exact rational replay passed 291 checks using reality-compatible finite accretive fixtures and saturated zero examples.