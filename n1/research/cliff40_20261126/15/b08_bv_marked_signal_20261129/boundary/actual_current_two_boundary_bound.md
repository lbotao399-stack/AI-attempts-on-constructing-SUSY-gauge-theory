# Both electric character boundaries at the actual complete-current signal

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input PR #232, `836b6f54e8a21c5478d0f681924a3e88bb29420b`,
tree `ed039a5f4a882427ef795901318e3c2a57ae36ca`.
Task `cliff40-15`, original Wilson–Majorana B08.3.

This is an actual-current-normalized bound for the complete finite
character boundary of one kinetic link, and for its original two-link
endpoint derivative. The two boundary characters and every other
finite kinetic factor remain. The bound tends to zero on the prescribed
family. It does not compare the entire differentiated marked current,
the covariance-reduced electric error, or a numerator endpoint.

## 1. Original sources, kernels and normalization

Retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad\beta_N=4\log N,\qquad J=\lceil16\beta_N\rceil-2.
\tag{1}
\]

The formulas below hold for every \(\beta\ge4\) with
\(J=\lceil16\beta\rceil-2\), and hence at (1).
Use the inherited kinetic-centered presentation
\(T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2}\). The same polar unitary
transforms the transfer and the entire original four-spinor source
\(T_{\chi_a}\). Its complete propagated column has squared norm

\[
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{2}
\]

The norm in (2) is the Hilbert–Schmidt norm on the full original
physical Hilbert space. Both thermal arcs, the electric and magnetic
parts of \(\chi\), all fermion occupations and all four spinor outputs
remain. No kinetic power replaces a physical transfer power.

The original one-link convolution \(K_e\), its largest eigenvalue
\(\lambda_0\), and highest-weight labels \(n=0,1,2,\ldots\) obey

\[
\lambda_n=\frac{2e^{-\beta}}\beta I_{n+1}(\beta),\qquad
\lambda_0=\frac{2e^{-\beta}}\beta I_1(\beta),\qquad
-\log\frac{I_{n+1}(\beta)}{I_1(\beta)}
\ge\frac{n(n+1)}{2(\beta+n)}.
\tag{3}
\]

Every representation and all its matrix entries occur. The original
generators are \(T_j=-i\sigma_j/2\); either left or right invariant
derivatives on that link satisfy

\[
\sum_{j=1}^3(X_{e,j})^\dagger X_{e,j}
=\frac{n(n+2)}4
\quad\hbox{on each entire label }n.
\tag{4}
\]

Equations (3)–(4), including both adjacent Bessel ratio bounds, are
the exact full convolution calculation in the
[pinned transport source](../../b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md),
equations (2), (6), (8) and (23c).

The inherited spatial covariance and the completed logarithmic
normalization give, for each original spatial link,

\[
\frac{\displaystyle\sum_a\left\|
\left[-\log(K_e/\lambda_0)\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le\frac{2^{45}}3[1+\log(1+\beta)].
\tag{5}
\]

Specifically, equations (9), (12)–(13) of the
[logarithmic volume cancellation](../../b08_complete_current_20261128/logarithmic/complete_current_logarithmic_volume_cancellation.md)
bound the sum of these moments by \(N^3\) times the bracket in
equation (19) of the
[actual current normalization](../../b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md).
All \(3N^3\) link moments are equal by spatial translations, cubic
rotations and the complete spinor square sum. Division by \(3N^3\)
proves (5). This is the full current state at the stated cut; a
vacuum Casimir moment is not substituted for it.

## 2. The complete two-boundary coefficient calculation

The finite kernel \(k_J\) and full spatial product \(K_J\) are
exactly those of the
[pinned corrected marked-current comparison](../../b08_bv_joint_remainder_20261129/current/complete_marked_current_comparison.md).
For either original link orientation, its exact kernel residual is

\[
X_{e,j}k_J-\beta(X_{e,j}x_e)k_J
=-e^{-\beta}\left[
I_{J+1}(\beta)X_{e,j}\operatorname{tr}_{(J+1)/2}
+I_{J+2}(\beta)X_{e,j}\operatorname{tr}_{J/2}
\right].
\tag{6}
\]

Here \(x_e(U,W)=\operatorname{tr}_{\mathbf2}(U_e^{-1}W_e)/2\).
Derivatives in (6) differentiate the indicated argument of the
original integral kernel. The product \((X_{e,j}x_e)k_J\) is
pointwise multiplication of kernels before integration. In expressions
below, the square brackets containing that residual denote its
integral operator, with precisely this convention.

Convolution by \(\operatorname{tr}_{n/2}\) acts on the complete
label \(n\) with coefficient \(1/(n+1)\) and is zero on the
other labels. Differentiation preserves that whole label. Consequently

\[
\frac1\beta K_e^{-1/2}
\left[X_{e,j}k_J-\beta(X_{e,j}x_e)k_J\right]K_e^{-1/2}
\tag{7}
\]

acts, up to the common orientation sign, by the following exact
coefficients multiplying the original derivative:

| Entire link label | Coefficient of \(X_{e,j}\) in (7) |
|---|---|
| \(J+1\) | \(-I_{J+1}(\beta)/[2(J+2)I_{J+2}(\beta)]\) |
| \(J\) | \(-I_{J+2}(\beta)/[2(J+1)I_{J+1}(\beta)]\) |
| Every other \(n\ge0\) | \(0\) |

This is a calculation of the original finite-kernel boundary residual
on the complete space. No state or coefficient is removed
from the input current. Both nonzero rows are retained.

By the full positive Bessel series and recurrence,

\[
0<\frac{I_{J+2}}{I_{J+1}}<1,\qquad
\frac{I_{J+1}}{I_{J+2}}
<1+\frac{2(J+2)}\beta
\le33+\frac2\beta<34.
\tag{8}
\]

The slightly weaker \(34\) is used uniformly below. The sum over
all three color derivatives of the squared coefficients in (7) is
exactly

\[
\begin{cases}
\displaystyle
\frac{(J+1)(J+3)}{16(J+2)^2}
\left(\frac{I_{J+1}}{I_{J+2}}\right)^2
<\frac{289}4,&n=J+1,\\[2mm]
\displaystyle
\frac{J(J+2)}{16(J+1)^2}
\left(\frac{I_{J+2}}{I_{J+1}}\right)^2
<\frac1{16},&n=J,\\[2mm]
0,&n\notin\{J,J+1\}.
\end{cases}
\tag{9}
\]

The cross term between these two boundary convolution operators
vanishes because they act on distinct complete link labels, with no
intervening density or source multiplication. This particular
operator fact is not a cancellation of the physical mixed center,
the source-weighted \(ww_J\) term, or a mixed term across a marked
source. Such terms remain in their original ordered expressions.

## 3. Exact relative form bound, with the other finite links retained

For \(n\ge J\ge16\beta-2\), the logarithm in (3) is at least
\(7\beta\). To verify the constant without an asymptotic step,
the numerator of the needed inequality is

\[
\begin{aligned}
n(n+1)-14\beta(\beta+n)
={}&2(\beta-1)(9\beta-1)\\
&+(n-16\beta+2)(18\beta-3)
+(n-16\beta+2)^2>0.
\end{aligned}
\tag{10}
\]

All factors displayed on the right are nonnegative for \(\beta\ge4\),
and the first is strictly positive. Equations (3), (9) and (10)
give the quadratic-form inequality on the complete link space

\[
\sum_{j=1}^3
\left(\frac1\beta K_e^{-1/2}
 [X_{e,j}k_J-\beta(X_{e,j}x_e)k_J]K_e^{-1/2}\right)^\dagger
\left(\frac1\beta K_e^{-1/2}
 [X_{e,j}k_J-\beta(X_{e,j}x_e)k_J]K_e^{-1/2}\right)
\le\frac{289}{28\beta}[-\log(K_e/\lambda_0)].
\tag{11}
\]

The same inequality holds with the complete spatial product in the
residual and with both outer inverse square roots equal to those of
the full \(K\). Indeed, all the remaining links contribute their
exact relative eigenvalues

\[
\frac{\lambda_{n}^{\mathrm{char},J}}{\lambda_n}
=\begin{cases}1,&0\le n\le J,\\0,&n>J.\end{cases}
\tag{12}
\]

Their product has modulus at most one and commutes with the
differentiated link. Thus the entire coefficient on each joint link
label is bounded by (9). Equation (12) evaluates the inherited
finite kernel as an operator on the entire original space; the
physical source, its Hilbert space and its full propagators are
unchanged. All other finite factors remain in the actual residual.

The inverse factors in (7) and (11) are first composed on the dense
polynomial domain. The resulting residual is bounded: it is supported
at the two indicated finite link labels, with bounded coefficients,
and the other relative factors have norm at most one. This uniquely
defines its closed extension to the complete space. The logarithm
on the right is a nonnegative closed quadratic form. No inverse of
\(K_J\) or of a finite character transfer is used. A derivative may
carry an open color index; its norm is taken in the full gauge-function
space on the original physical input, retaining all three color
outputs. The scalar logarithmic form preserves the physical space.

## 4. Actual-current-normalized boundary estimates

Applying the full-product form of (11) to the complete columns in
(2), then using (5), proves

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_{a,j}\left\|
\frac1\beta K^{-1/2}
[X_{e,j}K_J-\beta(X_{e,j}x_e)K_J]K^{-1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{25mm}\le
\frac{289\,2^{45}}{84\beta}[1+\log(1+\beta)].
\end{aligned}}
\tag{13}
\]

For the original endpoint derivative
\(D_i^j=L_{(x,i)}^j+R_{(x-e_i,i)}^j\), both distinct links occur.
Apply the squared triangle inequality to these two complete terms,
without assigning their mixed term zero. Each one satisfies (13).
Therefore

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_{a,j}\left\|
\frac1\beta K^{-1/2}
\left[D_i^jK_J-\beta\left(D_i^j\sum_e x_e\right)K_J\right]
K^{-1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{25mm}\le
\frac{289\,2^{45}}{21\beta}[1+\log(1+\beta)].
\end{aligned}}
\tag{14}
\]

The displayed point \(x\) and direction \(i\) are arbitrary
original endpoint slots. Reversing the temporal kernel leg changes
the derivative orientation and leaves this estimate valid. Both
oriented legs remain in the actual electric mark.

On the unchanged family, the explicit upper bound in (14) is

\[
\frac{289\,2^{43}}{21}
\frac{1+\log(1+4\log N)}{\log N}\longrightarrow0,
\qquad 3\mid N,\quad N\longrightarrow\infty.
\tag{15}
\]

The convergence is uniform on the original mass cap. Equations
(13)–(15) have the actual \(c_2\) denominator; they contain neither
a bare-reference norm nor a conditional current.

## 5. What remains in the physical marked error

The original finite electric mark places these kernel boundaries
on both sides of the full \(v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\),
with opposite signs, and contracts them with
\((\gamma_0\gamma_i)_{ab}\) before summing all \(x,i,j,b\).
Those multiplications and contractions are not commuted through
the kinetic inverse square roots or deleted. Equations (13)–(14)
apply to the specified boundary leg acting directly on the complete
current column at the stated cut. They do not replace that column
by an ordered density-marked column and then reuse (5) without proof.

There are \(3N^3\) endpoint slots. A bound for their coherent
complete source sum requires the actual fermion/density and spatial
cross terms; local convergence alone does not control it. The full
two-history covariance-reduced remainder still requires the original
remaining adjoint Haar integral and divisor \((Z_Nc_2)^4\).
None of these requirements is supplied by (15).

The full singular-chart Pfaffian polynomial is unchanged. All mass
insertions, normalization derivatives, source/density contacts and
the cubic Ward defect remain in their original expressions. A
derivative of the polar presentation would also differentiate its
unitary. Both histories remain independent. No endpoint sign,
determinant exclusion on a possible-zero set, or original admissible
small-ratio family is proved here. Ward, ledger and reviewed score
\(1011/25=40.44\) are unchanged.

## 6. Verification scope

The companion verifier checks one primary exact method group: the
two boundary convolution coefficients, the complete three-color
Casimir factors, both constants in the relative form inequality,
the all-parameter polynomial positivity in (10), and the original
two-link endpoint loss. It binds the unchanged inputs and the proof
bytes. It computes no interacting gauge integral and supplies no
physical signed-center certificate. The original finite-boundary
identity and the complete-current logarithmic estimate are inherited
theorems, not new verification groups.
