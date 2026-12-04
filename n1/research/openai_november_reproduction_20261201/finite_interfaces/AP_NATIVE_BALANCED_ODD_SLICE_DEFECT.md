# A completed local CAR one-read criterion for macroscopic native odd propagation

Use the original positive physical AP transfer \(T=FKF\) and same oriented signed vacuum \(Z=\operatorname{Tr}_{\rm phys}T^N\) of [the balanced odd floor](AP_NATIVE_BALANCED_ODD_SHORT_FLOOR.md). Keep the Gauss constraint, both thermal arcs, and verify the same compact bare interval as in that theorem. For its Hermitian gauge-invariant local Clifford blade \(U\) set \(D=F^{-1}UF\), \(A=(D+D^\dagger)/2\), \(B=(D-D^\dagger)/(2i)\). In particular \(D^2=I\) and \(D^\dagger T D=T\). Here \(D\) is the original bounded potential-centered slice operator; no transfer change is made. This supplies a single-read **sufficient** alternative to the small same-short-clock partner test. The measured tolerance is \(O(1/N)\), not \(O(1/N^2)\), and the measured object is a new even, fully contact-completed source. It is not a literal coincident \(A\) or \(B\) Grassmann insertion.

## Exact unitary control and its native slice read

On the range of \(T^{1/2}\), define \(H T^{1/2}v=T^{1/2}Dv\). The identity \(D^\dagger T D=T\) makes this rule well-defined and isometric, and \(D^2=I\) makes it onto that range and involutive. Consequently it extends to a selfadjoint unitary on the supported physical Hilbert space. This is an analysis device; the measurement below does not invert \(T\) or insert \(H\) in the underlying path integral. If a kernel is admitted, restrict to the supported physical space for \(H\). The one-read equality is unchanged: \(D\) maps \(\ker T\) into \(\ker T\), so \(DD^\dagger\) has no contribution from kernel columns when its row is on the support of \(\rho\). In contrast, other orientations such as \(D^\dagger D\) can retain a genuine kernel contact.

Write \(\rho=T^N/Z\). Let \(C_H(j)=Z^{-1}\operatorname{Tr}(T^{N-j}HT^jH)\) for the positive AP self-read of this auxiliary involution. Then
\[
 C_H(0)=1,\qquad
 C_H(j)=A_j-B_j\quad(0<j<N),\qquad
 C_H(1)=\operatorname{Tr}(\rho DD^\dagger).
\]
For the last two relations, in a spectral basis with \(\lambda_i,\lambda_k>0\), one has \(D_{ik}=\sqrt{\lambda_k/\lambda_i}\,H_{ik}\) by the isometric extension. The two Hermitian parts therefore give \(A_{ik}=\cosh(g_{ik}/2)H_{ik}\), \(B_{ik}=\pm i\sinh(g_{ik}/2)H_{ik}\) with \(g_{ik}=|\log(\lambda_i/\lambda_k)|\), so their squared difference equals \(|H_{ik}|^2\). For the slice relation,
\[
 \operatorname{Tr}(\rho DD^\dagger)=
 Z^{-1}\sum_{i,k}\lambda_i^N |D_{ik}|^2
 =Z^{-1}\sum_{i,k}\lambda_i^{N-1}\lambda_k|H_{ik}|^2 .
\]
All terms in the last identity are nonnegative and the equality is valid by spectral truncation and monotone sums. Finite cutoff trace-class \(T^N\) gives the compact spectral calculus used here. Both equalities retain the same \(Z\), including the AP seam and same original signed normalization. Positivity of \(B_j\) gives \(A_j\succeq C_H(j)\). The same identities hold by real polarization for a finite distinct-site family of anticommuting blades, with \(C_H(0)=I\); replace \(DD^\dagger\) by its real polarization \(\frac12(D_f D_g^\dagger+D_g D_f^\dagger)\).

Define the original normalized defect
\[
 d_N=1-\operatorname{Tr}(\rho DD^\dagger)\in[0,1].
\]
In the matrix case this becomes the corresponding \(I\) minus positive slice matrix. Since the original positive two-arc \(C_H\) is log convex in \(j\), its first-step ratio bounds every subsequent one from below:
\[
 A_j\ \ge\ C_H(j)\ \ge\ (1-d_N)^j,\qquad 1\le j<N.
\]
This holds directionwise and hence as a matrix lower bound when \(d_N\preceq(a_0/N)I\), for fixed \(a_0>0\). Thus a single original even slice read with \(d_N\le a_0/N\) certifies a fixed macroscopic \(A\) floor, for example \((1-a_0/N)^{\lfloor N/3\rfloor}\). On the fixed strict subpole strip for this source family, \(A_{\lfloor N/3\rfloor}\le C N^q e^{-cN/\beta}\) by the original signed matching of the balanced odd floor. The same exact lower inequality forces \(d_N\gtrsim1/\beta\) there. It cannot be mistaken for a passed \(O(1/N)\) test. The condition is not necessary for a generic surviving separated component, since fast weight can coexist with slow weight.

An additional interpretation is a tightness bound for the auxiliary involution's *folded* physical transition measure when \(Na\to\mathcal T\in(0,\infty)\). Its total mass is exactly one; the first deficit multiplier at gap \(g\) is
\[
 1-K_1(g)=\frac{(1-e^{-g})(1-e^{-(N-1)g})}{1+e^{-Ng}} .
\]
For \(1\le R\le N\) and \(g\ge R/N\), this is at least \(cR/N\), by \(1-e^{-x}\ge(1-e^{-1})\min(x,1)\), \(N\ge2\). Thus mass at \(Ng\ge R\) is at most \(C N d_N/R\). A bounded \(N d_N\) gives uniform tightness as \(R\to\infty\) along the cutoff sequence. This is not contact tightness of \(A\): its \(\cosh^2(g/2)\) multiplier can amplify energy escape; the propagated lower floor nevertheless follows.

## Eval-ready actual source tape at the original mass

For one onsite spin/color blade, use exactly the three linear sources \(X_j=F_\kappa^{-1/2}p_jF_\kappa^{1/2}\) of the balanced floor, not a free or diagonalized Wilson substitution. The spatial scalar in \(F\) cancels. Its native even slice product is
\[
 DD^\dagger=X_1 X_2 X_3 X_3^\dagger X_2^\dagger X_1^\dagger .
\]
Obtain \(X_j,X_j^\dagger\) coefficients in the canonical \(d,d^\dagger\) frame from their scalar anticommutators as in that theorem. Expand the displayed ordered product. Antinormalize in the actual canonical CAR by replacing each inversion \(d_i^\dagger d_j\) by \(-d_jd_i^\dagger+\delta_{ij}\); include same-kind antisymmetry and repetitions. The resulting source degrees are \(0,2,4,6\); map every coefficient and every contact term by the exact original [canonical multipoint prescription](AP_NATIVE_CANONICAL_MULTIPOINT_CONTACTS.md) into coherent external rows at that single slice. For mixed profile rows use the real symmetrization before the same recursion. Spatial sums and all clover-independent covariance paths of this balanced blade remain native. One must not instead insert a product of six bare Grassmann slots, since that drops precisely the contact terms. Finite exponential approximation of the original covariance rows at radius \(O(\log N)\) gives \(o(N^{-1})\) operator error for a bounded finite source family (or polynomial-size coefficient budgets if the constant in the radius is increased), by the original operator norm telescope and true native trace. The actual kernel can instead be kept exact.

Equivalently, compile the even mark into the **undivided** original Pf/cofactor source polynomial \(\mathcal Q\) and the native vacuum polynomial \(p\). Use the same gauge history and orientation to certify the single raw contrast
\[
 \int W\,\big[\mathcal Q-(1-a_0/N)p\big]\ge0,\qquad \int Wp>0.
\]
Denominator division, if performed, uses only \(\int Wp\), not a per-field or conditional reference Pfaffian. Grade-zero contractions in \(\mathcal Q\) carry their exact source coefficients; numerical errors must resolve the \(O(N^{-1})\) *same-native* contrast. This proposal reduces required clock data and improves the nominal power of the uncertainty tolerance but does not assume its variance is small. No above-strip slice read, critical tuned mass, or physical score change has been established. This is a diagnostic for the actual balanced local odd source, not a replacement for the preassigned clover/supercurrent.

[Exact rational transfer, oriented overlap, and canonical CAR replay](check_ap_native_balanced_odd_slice_defect.mjs).
