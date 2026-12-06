# X3: massive raw rotor singlet certificate and its sign obstruction
Same original literal weighted law; no score claim.

## Pfaffian analytic majorant on a real base history
Let \(A\) be the actual real-history massive AP overlap operator with the original terminal \(tQ^*Q\). It is accretive, \(\mathcal C A\) is skew in its Majorana coordinates, and \(q=\operatorname{Pf}(\mathcal C A)>0\). Let \(E>0\) be a Hermitian charge-compatible attachment, so \(\mathcal C(A+\sigma E^2)\) is skew and \(q_\sigma\) is the continuation of the positive branch for \(\sigma\ge0\). For a complex \(\Delta=E L E\) with \(\mathcal C(A+\Delta)\) skew, no positivity of \(A+\Delta\) is needed. Put \(B=E(A+\sigma E^2)^{-1}E\); \(\sigma>0\). Applying accretivity of \(E^{-1}AE^{-1}\) before inversion gives \(\Re B\ge\sigma B^*B\). Consequently \(I-\sigma B\) is a contraction and \(\|B\|\le1/\sigma\). Sylvester determinant identity gives
\[
 \frac{\det(A+\Delta)}{\det(A+\sigma E^2)}
 =\det(I-\sigma B+BL).
\]
Singular-value min-max gives \(s_j(I-\sigma B+BL)\le1+s_j(BL)\) for every \(j\). Multiplication and \(\log(1+x)\le x\) therefore give the dimension-free finite-volume inequality
\[
 |\operatorname{Pf}(\mathcal C(A+\Delta))|
 \le q_\sigma \exp(\|L\|_1/(2\sigma)).
\]
This uses no negative-endpoint gap assumption and no inverse/source factorization under the integral. It requires the original positive mass and accretive terminal on the real base.

The raw ordered two-pin coefficient \(n\) is the derivative of the Pfaffian with a skew rank-two source perturbation, so the perturbed operator is \(A+\Delta+\zeta E P E\) and \(\mathcal C EPE\) is skew. Taking the derivative on \(|\zeta|=\sigma/\|P\|_1\) bounds
\[
 |n|\le \frac{\|P\|_1}{\sigma} q_\sigma
     e^{1/2+\|L\|_1/(2\sigma)} .
\]
Use the source row conventions giving n as the exact derivative, without an absolute-value substitution in n. Any overall ordered coefficient/multiplicity multiplies both sides. If \(\|P\|_1=0\) the insertion vanishes. For a summation of terms, sum these bounds and keep the literal coefficients when evaluating n. The same argument with a polydisc works for mixed row contacts. A charge-symmetrized orthogonal projection onto real-base or chosen complex-sample source row spans may be folded into \(E^2=E_0^2+\Pi\); then the inverse weighted row norms are bounded and \(\|E^{-1}E_0\|\le1\) leaves the attached perturbation trace-norm estimate intact. If the span varies in z, use one fixed E (e.g. unaugmented, with explicit analytic weighted row sup), not a z-varying \(q_\sigma\) in the Cauchy step.

## Native conditional rotor mean
Take one active staple-axis conjugation with uniform angle s of period \(P_0\), freezing staples, in an active rotor mask \(E_e<d\) (the local Wilson energy/collar chart used in the companion rotor construction). Its Haar and pure Wilson invariant mask is unchanged along the whole orbit. Choose d within the actual collar/gap, and a real base angle. On an imaginary strip of width \(\eta\), finitely many changed donor links satisfy a uniform analytic norm bound and are supported in the same finite star. Gapped donor spectral Riesz contours remain uniformly valid there when the imaginary variation is small; resolvent identity \(R(z)-R(0)=R(z)(H(z)-H(0))R(0)\) attaches the two tails at the real star. Weighted resolvent bounds follow by exponential conjugation, with the exponent smaller than the real-state contour gap divided by the finite-range bound. Take the attachment exponent less than half that decay; sums of the remaining exponential tails are finite in dimension four. In the terminal include the exact difference
\[
 t\left[Q(z)^\star Q(z)-Q(0)^*Q(0)\right]
 =t[Q(0)^*\delta Q+\delta Q^\star Q(0)+\delta Q^\star\delta Q].
\]
Here star denotes holomorphic continuation \(Q(z)^\star=Q(\bar z)^*\), not complex-adjoint differentiation. The same fixed localization factorization applies when the original anchored Q rows and coefficients have the specified bounded exponential ties to the changed star; otherwise retain the actual \(K_T=\sup_{\rm strip}\|E^{-1}\Delta_T E^{-1}\|_1\) as a separate contact. Thus use \(M=q_\sigma(\sup\|P(z)\|_1/\sigma)e^{1/2+(K_D+K_T)/(2\sigma)}\) as a conditional bound, with explicit actual coefficients, and keep derivative rows in \(P(z)\). No N-uniform terminal bound is inferred merely from the donor gap. Zero-weight exterior orbits contribute zero; if needed use a strictly active d so the untouched collar faces alone determine that they vanish.

The smooth collar \(C(s)\) need not be analytic or have a plateau. For the actual conditional numerator \(J=\frac1{P_0}\int_0^{P_0} C(s)n(s)\,ds\), let \(J_M\) average \(C n\) at M evenly spaced period nodes. Periodic Fourier aliasing / two integrations by parts give
\[
 |J_M-J|\le \frac{P_0^2}{12 M^2}\|(Cn)''\|_\infty
 \le \frac{P_0^2 M_{\rm raw}}{12M^2}
 \big[\|C''\|_\infty+(4/\eta)\|C'\|_\infty+
                   (8/\eta^2)\|C\|_\infty\big]
\]
with \(M_{\rm raw}\) the analytic raw bound just defined (Cauchy circles of radius \(\eta/2\)). Constants: sum of \(2\sum_{\ell\ge1}\ell^{-2}\) times \(1/(2\pi)^2\) is \(1/12\). If actual Fourier moments of C are preferable, use exact \(\sum_k \widehat C(-k)\widehat n(k)\); exponential decay of n controls that truncation without regularizing the actual C. This is a same-history gauge-invariant conditional sign certificate whenever \(|J_M|\) exceeds the stated error; under gauge rotations transform the orbit/axis and source together. Ambient total remains exactly \(I=\int W_W J\) by orbit invariance; absolute partition remains original. In weighted mixed moment bounds neither \(q_\sigma\) nor \(J_M\) is substituted as the stationary Pfaffian.

## Scope and check
All rotor derivatives annihilate the conditional scalar \(J\); the averaged signed accepted mass plus signed rejected mass retains it. A reversible rotor’s two directional crossings agree identically, so neither crossing nor nonconstant angular harmonics determine the original one-sided signed moment. Correct conditional averaging keeps \(C\) inside the integral. The cubature certificate computes a conditional center without a positive lower center, an ambient prevalence guarantee, or the necessary \(q_\sigma\) moment comparison.

Finite exact check: use Majorana blocks \(aJ_2,bJ_2\) with \(a=2,b=3,\sigma=1\), and take \(\mathcal C=\mathrm{diag}(J_2,J_2)\) so \(A=\mathrm{diag}(2I_2,3I_2)\), \(E=I\). Perturb first block by \(\Delta=\mathrm{diag}(iI_2/2,0)\); \(q_\sigma=12\), \(\|L\|_1=1\), determinant ratio is \(((2+i/2)/3)^2(3/4)^2\), and the Pf magnitude squared is \(153/4\). A second-pair mark is exactly \(2+i/2\), whereas marking the varied first pair leaves exactly 3, as required by the ordered derivative. For cubature check \(C=1+\cos s/4\), \(n=2+\sin s+\cos2s\); the exact signed center is 2, and every uniform M≥4 sample returns exactly 2 (all nonzero modes ≤3), without replacing C by a plateau.