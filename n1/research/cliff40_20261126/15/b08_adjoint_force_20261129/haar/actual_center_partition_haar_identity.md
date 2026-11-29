# Adjoint Haar identity with the actual conditional center partition

29 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/adjoint_haar_identity`. Issue 149,
`cliff40-15`, original Wilson–Majorana B08.3.
Input PR 226: `9125bd8d4251e5a165d96a016ab3781f23ea25cd`, tree
`43ec5bd1d679688afd79918d69d7279d198468bb`.

The exact adjoint identity retains the derivative of the actual center
partition, the full Majorana density derivative, and the derivative of
the opposite conditional source mean. After the original Casimir and
magnetic/current completion, the replaced force bracket equals
`-15/2` times the complete replaced linked pairing minus two ordered
remote conditional-force covariances. The companion estimate treats
those covariances. The linked pairing itself remains uncontrolled.

## 1. Complete source and original measure

The whole linked source remains

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi_a^B(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
 \lambda_b^j(x).
\end{aligned}
\tag{1}
\]

The outgoing and incoming bonds are the original `e=(x,i)` and
`b=(x-e_i,i)`, with `x_0=t`; the spinor subscript `b` retains its
separate meaning. Both ordered products, every temporal transporter,
all magnetic leaves and the full probe `sum_y chi(0,y)^T` remain.
The action and oriented measure are

\[
S_{\rm total}=
\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC D_W(m)\lambda,
\qquad d_C\lambda=\frac{d\lambda}{\operatorname{Pf}(C)}.
\tag{2}
\]

Use the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta_N=4\log N,
\qquad
\max\!\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\tag{3}
\]

The finite identities below hold at every original real mass; only
the quantitative forest comparison uses (3). The readout is the
original `Re tr(C gamma_0 [matrix])`, with the one-half average of
both conjugate placements. The identities are first proved before
that readout, with every spinor output and odd-source order intact.
The denominator remains

\[
N^3 Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{4}
\]

## 2. Smooth descent of the actual center partition

There are `4N^4` independent positively oriented links. The auxiliary
signs `xi_e=+1` or `-1` enumerate all their fundamental lifts. On a
face the inherited `xi_f` is their product around its boundary.
The actual conditional center partition is

\[
Z_{\mathrm{center}}(\operatorname{Ad}U)
=\frac1{2^{4N^4}}
\sum_{\{\xi_e=\pm1\}}
\exp\!\left[-\beta\sum_p
\left(1-\frac12\operatorname{tr}_{\mathbf2}(\xi U)_p\right)\right].
\tag{5}
\]

All vertex-center signs and flat lifts occur with their original
multiplicity. No maximizing lift is selected. This finite positive
sum is a smooth center-invariant function on the fundamental product
group, hence descends smoothly to the product of adjoint groups.
Changing any representative permutes its summands. There is no
section-boundary term.

For an original source polynomial `Phi`, the inherited notation
`E[Phi|Ad U]` means the same finite sum with `Phi(xi U,lambda)`
inserted, divided by (5). The full adjoint Wilson matrix and its
Majorana density are constant on each center fiber. Consequently

\[
\begin{aligned}
&\int dU\int d_C\lambda\,e^{-S_{\rm total}}\Phi(U,\lambda)\\
&=\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}(\operatorname{Ad}U)
 e^{-\lambda^TC D_W(m)\lambda/2}
 \mathbb E[\Phi\mid\operatorname{Ad}U].
\end{aligned}
\tag{6}
\]

Here `dH_{Ad U}` is normalized product adjoint Haar, the exact
pushforward of normalized original Haar. The factor in (5) is what
makes (6) have no extra multiplicity or Jacobian. The finite positive
conditional law is the Wilson center law alone. No positivity is
assigned to the remaining signed Majorana integral.

On the adjoint base, `L_e^k` uses the original parameter:
`Ad U_e` is replaced by `Ad(exp(s T_k) U_e)` and differentiated
at zero. Center signs commute with this replacement, so differentiation
commutes with the finite sum. No generator rescaling is introduced.

## 3. Partition, source and density derivatives

Direct differentiation gives

\[
L_e^k\log Z_{\mathrm{center}}
=-\mathbb E\!\left[
 \beta L_e^k\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right].
\tag{7}
\]

The complete quotient rule, with no source or normalization omitted, is

\[
\begin{aligned}
L_e^k\mathbb E[\Phi\mid\operatorname{Ad}U]
={}&\mathbb E[L_e^k\Phi\mid\operatorname{Ad}U]\\
&-\mathbb E\!\left[\Phi\,
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right]\\
&+\mathbb E[\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right].
\end{aligned}
\tag{8}
\]

Its last two terms are minus the conditional covariance with the
original gauge force. The final term is exactly the denominator
derivative in (5). That force is even; no odd factor is reordered.

Before the complete Berezin integral,

\[
L_e^k\!\left(e^{-\lambda^TC D_W(m)\lambda/2}\Phi\right)
=e^{-\lambda^TC D_W(m)\lambda/2}
\left[L_e^k\Phi
-\frac12\Phi\lambda^TC(L_e^kD_W(m))\lambda\right].
\tag{9}
\]

After that integral the exact identity is

\[
\begin{aligned}
L_e^k\!\left(\int d_C\lambda\,
 e^{-\lambda^TC D_W(m)\lambda/2}\Phi\right)
=\int d_C\lambda\,e^{-\lambda^TC D_W(m)\lambda/2}
\left[L_e^k\Phi
-\frac12\Phi\lambda^TC(L_e^kD_W(m))\lambda\right].
\end{aligned}
\tag{10}
\]

Both are finite Grassmann-polynomial identities, including every
kernel stratum of `D_W(m)`. The bilinear contains both Wilson hopping
orientations and the original temporal seam. Against the two odd
sources it is the complete four-gluino insertion. No fixed-field
Pfaffian logarithm or inverse is used.

In the next formula only, `Phi` is a smooth center-invariant test
polynomial on the adjoint base, such as an ordered product of the
conditional means in (8). A bare center-dependent source must first
be averaged; it cannot be used directly as an adjoint test function.
Integrating its globally defined adjoint Haar derivative gives

\[
\begin{aligned}
0={}&\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}\\
&\quad\times\left[
 L_e^k\Phi+\Phi L_e^k\log Z_{\mathrm{center}}
-\frac12\Phi\lambda^TC(L_e^kD_W(m))\lambda\right].
\end{aligned}
\tag{11}
\]

This is the complete adjoint Haar identity. Equations (7), (9) and
(10) exhibit both derivatives of the true integration density.

## 4. Both differentiated source placements

For the next two universal product rules, `Phi` is any complete odd
original source at time `t`. Its physical substitution is the entire
two lines of (1), with its spinor index retained. The opposite source
is always the full `sum_y chi(0,y)^T`.

Insert the ordered product
`E[L_e^k Phi|Ad U] E[sum_y chi(0,y)^T|Ad U]` into (11).
Using (8) on the first mean and (7) on the partition derivative
cancels their mean-force terms exactly. One obtains

\[
\begin{aligned}
&\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}\Bigg\{\\
&\quad\mathbb E\!\left[
 (L_e^k\Phi)\,
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right]
 \mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]\\
&\quad+\frac12
 \mathbb E[L_e^k\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
 \lambda^TC(L_e^kD_W(m))\lambda\Bigg\}\\
&=\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}\Bigg\{\\
&\quad\mathbb E[(L_e^k)^2\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]\\
&\quad+\mathbb E[L_e^k\Phi\mid\operatorname{Ad}U]
 L_e^k\mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
 \Bigg\}.
\end{aligned}
\tag{12}
\]

Apply (11) also to
`E[Phi|Ad U] E[L_e^k sum_y chi(0,y)^T|Ad U]`. This gives the other
derivative placement without commuting the two odd factors:

\[
\begin{aligned}
&\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}\Bigg\{\\
&\quad\mathbb E[\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[
 \left(L_e^k\sum_y\chi(0,y)^T\right)
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right]\\
&\quad+\frac12
 \mathbb E[\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[L_e^k\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
 \lambda^TC(L_e^kD_W(m))\lambda\Bigg\}\\
&=\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}\Bigg\{\\
&\quad\mathbb E[\Phi\mid\operatorname{Ad}U]
 \mathbb E\!\left[(L_e^k)^2\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]\\
&\quad+\left(L_e^k\mathbb E[\Phi\mid\operatorname{Ad}U]\right)
 \mathbb E\!\left[L_e^k\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
 \Bigg\}.
\end{aligned}
\tag{13}
\]

The four-gluino terms are moved by the **full** identity (11), not
discarded. Their disappearance on the right is exactly the density
derivative (9)–(10). The equations hold before the spinor readout;
they hold for each conjugate Majorana placement separately and hence
for their original half-average.

## 5. The remote conditional derivatives survive

At the original cut the bare gauge supports of (1) and the opposite
current are disjoint. Where the first bare derivative is nonzero,
the opposite bare derivative is zero, but (8) still gives

\[
\begin{aligned}
L_e^k\mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
=-\operatorname{Cov}\!\left(
 \sum_y\chi(0,y)^T,
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right).
\end{aligned}
\tag{14}
\]

The corresponding formula holds for the conditional mean of the
entire source (1) when the derivative belongs to the opposite probe.
Thus the summed cross terms on the right of (12)–(13) are exactly
the following negative ordered integral:

\[
\begin{aligned}
-&\int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}
 \sum_{e,k}\Bigg\{\\
&\quad\mathbb E\!\left[L_e^k[\text{the entire source in (1)}]
                    \middle|\operatorname{Ad}U\right]
 \operatorname{Cov}\!\left(
 \sum_y\chi(0,y)^T,
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right)\\
&\quad+\operatorname{Cov}\!\left(
 [\text{the entire source in (1)}],
 \beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
 \middle|\operatorname{Ad}U\right)
 \mathbb E\!\left[L_e^k\sum_y\chi(0,y)^T
                    \middle|\operatorname{Ad}U\right]\Bigg\}.
\end{aligned}
\tag{15}
\]

Each summand vanishes outside the original support of its differentiated
bare factor. The gauge force includes all six incident plaquettes.
The conditional derivative can depend on the whole adjoint field
through (5). No physical adjoint expectation is factorized.

## 6. Casimir and magnetic/current completion

The original path Casimirs are identities **inside** the center mean.
The six-link rectangles contribute `-9/2`; four-link leaves contribute
`-3`. Summing all original links, including neighboring-slice links,

\[
\begin{aligned}
\sum_{e,k}(L_e^k)^2[\text{the entire source in (1)}]
={}&-\frac92[\text{the entire source in (1)}]\\
&+\frac32\left[\sum_x\chi^E(x)
 +\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
                       \sum_x\chi^B(x)\right],\\
\sum_{e,k}(L_e^k)^2\sum_y\chi(0,y)^T
={}&-3\sum_y\chi(0,y)^T.
\end{aligned}
\tag{16}
\]

No derivative has been commuted through its normalized mean here.
After (16) is substituted into (12)–(13), the original magnetic
completion and complete-current subtraction cancel precisely

\[
\begin{aligned}
&\frac32\mathbb E\!\left[
 \sum_x\chi^E(x)+\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi^B(x)\middle|\operatorname{Ad}U\right]\\
&\quad+\frac32\frac{I_2(\beta)}{I_1(\beta)}
 \mathbb E\!\left[\sum_x\chi^B(x)\middle|\operatorname{Ad}U\right]
-\frac32\mathbb E\!\left[\sum_x\chi(x)\middle|\operatorname{Ad}U\right]
=0.
\end{aligned}
\tag{17}
\]

Every term in (17) multiplies the same complete opposite conditional
mean, in its original order. Both electric-magnetic cross terms remain.

The final exact identity is

\[
\begin{aligned}
&[\text{the complete signed force/current bracket after the PR 226 replacement}]\\
&=-\frac{15}{2}\operatorname{Re}\ell_2\!\left(
 \int dH_{\operatorname{Ad}U}\int d_C\lambda\,
 Z_{\mathrm{center}}e^{-\lambda^TC D_W(m)\lambda/2}
 \mathbb E\!\left[[\text{the entire source in (1)}]
                    \middle|\operatorname{Ad}U\right]
 \mathbb E\!\left[\sum_y\chi(0,y)^T\middle|\operatorname{Ad}U\right]
 \right)\\
&\quad+\operatorname{Re}\ell_2[\text{the full negative integral in (15)}].
\end{aligned}
\tag{18}
\]

Both conjugate placements have their original half weights. The last
term already has the minus sign displayed in (15). This is an exact
adjoint Haar identity with the full density contact. The companion
estimate bounds (15) at the original current scale; the first signed
integral in (18) is not thereby bounded by a vanishing multiple of (4).

## 7. Independent histories and the sharp retained event

These are full-domain identities for one complete physical history.
The original mass numerator and determinant keep their two independent
gauge/Majorana histories. Their separate `-5/2` sparse-area estimate and
nonzero restricted Ward mismatch remain exactly as in the input.

No derivative, Haar integration by parts or center replica swap above
is performed on the sharp retained-area event. The parent retained/full
comparison is applied only afterward. The one-current `-4/3` rate is
not promoted to a mass-numerator or determinant estimate. No same-mass
sign bracket, determinant margin or original small-ratio condition is
proved by (18).

## 8. Exact finite diagnostic

The checker uses a compact circle and the four sign pairs
`xi_1,xi_2` in `{−1,+1}`. Their unnormalized weights are

\[
(3+\cos\theta)\left[
1+\frac{\xi_1}{4}\cos\theta
 +\frac{\xi_2}{5}\sin\theta
 +\frac{\xi_1\xi_2}{6}\cos(2\theta)\right].
\]

Their average is the nonconstant partition `3+cos(theta)`; the
square bracket is at least `23/60`. The first source coefficient is
`(2+sin(theta)) xi_1+cos(theta) xi_1 xi_2`; the second is `xi_2`.
Although the second bare source has zero circle derivative, its
conditional mean is `sin(theta)/5`.
The oriented four-generator Berezin action is

\[
(m+1)\lambda_1\lambda_2+
(m+2\cos\theta+3\sin\theta)\lambda_3\lambda_4.
\]

The integral reads the coefficient of
`lambda_1 lambda_2 lambda_3 lambda_4`; its vacuum Pfaffian is
`(m+1)(m+2cos(theta)+3sin(theta))`. Both orders of the inserted pair
`lambda_1,lambda_2` are tested. Compact integrals are exact Laurent
coefficients, not numerical quadrature. At `m=1/7`,

\[
-\frac{43}{560}
=\frac{43}{1120}-\frac{129}{1120}.
\tag{19}
\]

The left side is the full gauge-plus-density force; the right terms
are the conditional bare Laplacian and remote conditional derivative.
The integrated partition-derivative term is `29/1120`; the full
four-gluino density contact is `-3/80`. Neither is zero. At
`theta=0,m=-2`, the source cofactor is zero but its density contact
is exactly three. Both differentiated slots and both odd-source
orders are checked.

These finite calculations test the missing contacts and signs. They
are not Wilson lattice values or asymptotic counterexamples. They
select the complete identity (18), including the remote term that
the companion analytic estimate treats.

## Immutable sources

- PR 226 at `9125bd8d4251e5a165d96a016ab3781f23ea25cd`,
  `b08_retained_center_20261129/retained/connected_center_block_comparison.md`,
  equations (4)–(6), (12), (15)–(21): actual complete replacement,
  center law and the one-/two-history distinction.
- Same input, `b08_retained_center_20261129/matching/complete_insertions_and_common_center.md`,
  equations (2)–(5), (12)–(17): original source/density match and
  restricted-domain Ward mismatch.
- Inherited `b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`,
  equations (1), (2), (9), (10): original source, normalization,
  complete original-link Casimir and signed force completion.
- Inherited `b08_ordered_current_20261129/physical/inputs/current_and_ward.md`:
  original Wilson matrix, currents and complete density/source variation.

All paths are below `n1/research/cliff40_20261126/15/`. No ledger,
criterion or independent BV file is changed.
