# Original separated block: shared source families and conditioning

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/bv_cost_acceptance_36`. This is an internal AI calculation.
Scientific input: PR 222, commit
`e0af6b5b5d20183686d12ec51de5a99071bc8364`, tree
`d0f4f5656202495ba9080183d5d6707f016ca63e`.

The lattice is the original `N^4` lattice, with `3 | N`, `N >= 36`,
`t=N/3`, `|m| <= 1/2592`, and `beta_N=4 log N`. Every original
Majorana coordinate, compact gauge link, source output, thermal seam
sign and oriented Pfaffian is retained. The only variables integrated
in the first step are the complete time-one slice specified in the
companion block proof. This calculation changes neither the ledger nor
the acceptance conditions in `../inputs/B08_refinement_1_5.md`.

## 1. The source polynomial that both routes actually share

Use the inherited partition of `A=CD_W` into retained coordinates `r`
and fine coordinates `f`, where `f` contains all `12 N^3` Majorana
coordinates at time one. The inherited retained matrix is

\[
A_{\rm retained}=A_{rr}-A_{rf}A_{ff}^{-1}A_{fr},
\qquad A_{fr}=-A_{rf}^{T}.
\tag{1}
\]

The companion separated-support proof establishes that the complete
original probe `chi(0)`, each of the remote sources `chi(t)`,
`partial_0^c S_0(t)` and `partial_0^c T_0(t)`, and the complete
point-split `B_0(t)` contain no fine Majorana coordinate. For each
linear row this says `F_f=0`. Consequently the inherited conditional
source contraction and mean are exactly

\[
K_{12}=F_{1f}A_{ff}^{-1}F_{2f}^{T}=0,
\qquad
R_s=F_{sr}-F_{sf}A_{ff}^{-1}A_{fr}=F_{sr}.
\tag{2}
\]

The remote sink coefficients and `A_rr` are independent of the fine
gauge variables. The coefficient of `chi(0)` is not: its full electric
clover includes the time-one links. This surviving correlation is kept
inside every fine gauge integral below. It cannot be replaced by the
product of separately averaged factors.

For fixed original links, the common result of the fine Berezin
integration, with the retained Gaussian factored outside, is exactly

\[
\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
\exp\!\left[
 \frac12\lambda_r^{T}A_{rf}A_{ff}^{-1}A_{fr}\lambda_r
\right].
\tag{3}
\]

Equation (3) is an even, terminating Grassmann polynomial. Multiplying
it by each of the four original outputs of `chi(0)` and integrating
all fine gauge variables with their original plaquette weight gives
the **same four-output odd polynomial for every remote sink**. The
vacuum normalization uses (3) without that probe. Thus the reusable
objects after both fine integrations are one vacuum polynomial and
one complete four-output probe polynomial. Their coefficients retain
the signed fine Pfaffian, the full fine gauge weight and all clover
terms. They are not replaced by a quadratic coarse action.

To count their finite degrees, expand the cross term before integrating
the fine coordinates. A term with `2r` cross factors uses `2r` of the
`12 N^3` fine positions; the other `12 N^3-2r` positions are supplied
by the fine Gaussian. Its coefficient is the appropriate signed
complementary Pfaffian minor of `A_ff`, contracted with the original
cross rows. Since `A_ff` is affine in `m` and the cross rows are
mass independent, that coefficient has mass degree at most
`6 N^3-r`. This argument is polynomial and fixes the inverse
denominators in (3) coefficient by coefficient.

The complete degree list is therefore

\[
\begin{array}{c|c|c}
\text{common object}&\text{retained fermion degrees}&
 \text{mass degree of the indicated coefficient}\\ \hline
\text{fine vacuum polynomial}&2r&\le 6N^3-r\\
\text{blocked original probe}&2r+1&\le 6N^3-r
\end{array}
\qquad 0\le r\le 6N^3.
\tag{4}
\]

Fine gauge integration preserves these bounds. The coefficients remain
functions of all relevant retained links and of `beta`; (4) does not
assert that the highest coefficient is nonzero after that integration.
The bound uses the dimension of an exactly integrated block, not a
restriction of the retained physical field space.

At the first allowed period the actual dimensions are

\[
\begin{aligned}
12\,36^3&=559872,\\
12(36^4-36^3)&=19595520,\\
12\,36^4&=20155392,\\
6\,36^3&=279936.
\end{aligned}
\tag{5}
\]

Thus the odd probe degree is bounded by `559873` at `N=36`. These are
exact family bounds. No such coefficient list or physical integral has
been enumerated here, and no arithmetic-complexity or timing reduction
is inferred from the count.

## 2. Conditional solves and integrated polynomial contractions differ

At fixed fine and retained gauge links on an invertible retained-matrix
chart, both methods may use the same fine factorization, the same exact
retained factorization, and the same four retained right-hand sides
from the full probe. Because (2) holds,
there is no additional fine source right-hand side. The fine part of
each solved vector follows from the already factored fine matrix.

The original six scalar readouts use the four rows of each of
`chi(t)`, `[S_0(t+1)-S_0(t-1)]/2`, and
`[T_0(t+1)-T_0(t-1)]/2`. Accordingly there are twenty sink rows before
combining the differences, twelve afterward, and forty-eight entries
of the full sink/probe covariance block. Both original spinor traces
retain all four outputs. In the pinned charge/spin frame, they use the
same four matrix positions per sink family, giving twelve positions
across the six traces. This is the inherited exact reuse from PR 222.

Once the fine gauge integration is actually performed in (3), the
remaining object is generally the polynomial (4). The statement
"four retained right-hand sides" cannot be transferred to that
integrated polynomial as if it were a single Gaussian. Contracting
it with the remaining Gaussian uses the complete complementary
Pfaffian families of `A_rr` at the following degrees.

| Original requested object | Retained source degrees after the fine integrations |
|---|---|
| Vacuum normalization | `2r` |
| Each original linear sink paired with the blocked probe | `2r+2` |
| Complete first ghost/probe coefficient at the separated cut | `2r+2`, `2r+4` |
| Complete mass derivative of a linear sink/probe amplitude | `2r+2`, `2r+4` |
| Complete mass derivative of the first ghost/probe coefficient | `2r+2`, `2r+4`, `2r+6` |

Here `0 <= r <= 6 N^3`; degrees exceeding the retained dimension vanish
by the exact Grassmann algebra. The first-ghost row retains both the
one-gluino and three-gluino terms of the original action variation.
The original separated probe contact is zero by its actual support.
It is not dropped by a contact-free convention. A general retained
link derivative of the blocked probe remains nonzero.

The finite BV coefficient and the direct Ward coefficient have the
same source polynomial before integration by parts. After the full
Haar and Berezin integrations by parts, both have exactly the same
permitted reuse

\[
\widehat s_i+\widehat b_i+m\widehat c_i=0.
\tag{6}
\]

Equation (6) reduces either route to the same six original integrated
readouts. It does not evaluate the fixed-field cubic insertion, and
is not used as a pointwise identity. An independent direct contraction
of that cubic insertion needs the higher retained source families in
the table on either route. Counting every unreused direct-Ward cubic
term while crediting BV only with (6) would compare different tasks.

## 3. The complete derivative families are shared as well

At fixed original links, the fine mass response contains both

\[
\partial_m\operatorname{Pf}A_{ff}
 =\frac12\operatorname{Pf}A_{ff}
       \operatorname{Tr}(A_{ff}^{-1}C_f)
\tag{7}
\]

and the derivative of the quadratic term in (3). Here the capital
trace includes every fine position. Differentiating the finite
polynomial (4) combines these two contributions with their exact
signs; it lowers its coefficient mass degree by one when that degree
is positive. The remote original rows and the original probe have
no explicit bare-mass derivative in the declared `lambda` variables.

The remaining Gaussian still contributes the complete retained mass
insertion `lambda_r^T C_r lambda_r/2`. Consequently the mass derivative
of an amplitude contains the derivative of the shared blocked probe
**and** the retained insertion. The full normalized response is the
inherited connected identity, with `Sigma` the mass insertion on
every original site,

\[
\partial_m\langle O\rangle
 =-\langle O\Sigma\rangle
   +\langle O\rangle\langle\Sigma\rangle.
\tag{8}
\]

The fine part of `Sigma` is represented by the two terms underlying
(7); the retained part is the remaining quadratic insertion. The
normalization contact uses the derivative of the shared vacuum
polynomial and of the retained Gaussian. None is a separate
BV-specific cost or a term that the BV rewrite removes.

Similarly, every retained gauge derivative acts on the original
clover probe, the fine Pfaffian, every cross term, and the pulled-back
fine gauge weight. The source-inclusive derivative of a complementary
Pfaffian coefficient is the inherited insertion formula: differentiate
each original row and insert the complete differentiated quadratic
action. This retains all two-extra-fermion families even at zeros.
The complete cubic coefficient `g^2/4=1/beta` additionally contributes
its derivative `-1/beta^2` under a coupling response. These are common
operations for the matched BV and Ward expressions.

## 4. Exact elimination has a uniform conditioning bound

The companion block proof supplies, in the full Euclidean norms,

\[
\|A_{rf}\|=\|A_{fr}\|=1,
\qquad
\|A_{ff}^{-1}\|\le\frac{2592}{2591}.
\tag{9}
\]

The charge matrices are unitary, so the same estimates hold when
passing between the corresponding Wilson and skew blocks. The exact
shear factorization is

\[
A=
\begin{pmatrix}
I&A_{rf}A_{ff}^{-1}\\0&I
\end{pmatrix}
\begin{pmatrix}
A_{\rm retained}&0\\0&A_{ff}
\end{pmatrix}
\begin{pmatrix}
I&0\\A_{ff}^{-1}A_{fr}&I
\end{pmatrix}.
\tag{10}
\]

The last factor is the transpose of the first. The first factor and
its inverse obey the same norm bound

\[
\left\|
\begin{pmatrix}I&\pm A_{rf}A_{ff}^{-1}\\0&I\end{pmatrix}
\right\|
\le
\frac{\sqrt{4+(2592/2591)^2}+2592/2591}{2}
<\sqrt3.
\tag{11}
\]

For completeness, bound the norm of the image of a pair of vectors
by that of the real two-component pair of their norms. The resulting
two-by-two shear has squared largest singular value

\[
\frac{2+(2592/2591)^2+
 (2592/2591)\sqrt{4+(2592/2591)^2}}2.
\]

It is below three because

\[
\left(\frac{2592}{2591}\right)^2
=\frac{6718464}{6713281}<\frac43.
\tag{12}
\]

Indeed, three times the identity minus the squared two-by-two shear
has first leading minor two and determinant
`4-3(2592/2591)^2>0`. The inverse changes only the off-diagonal sign,
so it has the same bound.

Let `sigma_j` denote singular values in the same decreasing order,
and let `kappa_2` denote the largest singular value divided by the
smallest when a matrix is invertible. Applying (11) to (10) and its
inverse gives, for every position `j`,

\[
\frac13\,
\sigma_j\!\begin{pmatrix}A_{\rm retained}&0\\0&A_{ff}\end{pmatrix}
\le \sigma_j(A)\le
3\,\sigma_j\!\begin{pmatrix}A_{\rm retained}&0\\0&A_{ff}\end{pmatrix},
\tag{13}
\]

and, where these matrices are invertible,

\[
\frac19\,
\kappa_2\!\begin{pmatrix}A_{\rm retained}&0\\0&A_{ff}\end{pmatrix}
\le \kappa_2(A)\le
9\,\kappa_2\!\begin{pmatrix}A_{\rm retained}&0\\0&A_{ff}\end{pmatrix}.
\tag{14}
\]

These bounds are uniform in the original period, links and admissible
mass. The fine/retained join causes no volume-dependent loss of this
matrix conditioning. It also cannot remove a retained kernel:

\[
\operatorname{corank}A=\operatorname{corank}A_{\rm retained}.
\tag{15}
\]

For a source with zero fine rows, lift a retained trial solve by the
exact lower equation
`lambda_f=-A_ff^{-1}A_fr lambda_r`. Its full residual is precisely
the retained residual with a zero fine component. Thus its residual
norm is unchanged by this exact lift. This is a solve identity, not
a uniform inverse bound for the retained physical operator.

At a kernel stratum, the solve description is replaced by the same
complementary-Pfaffian polynomial description on both routes.
Equations (13)--(15) do not imply a lower bound for the integrated
response determinant `widehat delta`, which is a signed combination
of complete source amplitudes rather than a matrix singular value.

## 5. Common-current normalization and the remaining calculation

Both routes use the original integrated quadratic quantities

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=
\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1,
\qquad
\widehat c_2=Z_Nc_2.
\tag{16}
\]

Their common normalization is exactly

\[
\frac{P}{\widehat c_2^2},
\qquad
\frac{\widehat\delta}{\widehat c_2^2}.
\tag{17}
\]

A common scalar independent of all gauge and source variables cancels
from (17). A link-dependent perturbation of the fine Pfaffian or of
the common probe polynomial does not thereby cancel. It changes the
correlated integrated amplitudes, including the connected contacts
in (8). The companion signed comparison and complete-source error
bound must control that change against the very same `widehat c_2`.

The products in (16) retain two independent thermal gauge histories;
the squared physical residual retains four. Sharing an algorithm or
a blocked source polynomial does not identify those integration
variables. The equality of the two matched formulations makes their
source-polynomial conditioning identical when the same coefficients
and arithmetic are reused. It supplies no automatic bound on
`P/widehat delta` near a zero of the latter.

This proof establishes an exact shared family and the uniform bounds
(13)--(15) on the original regulator family. It reports no physical
signed center, determinant exclusion, tuned mass, running-trajectory
residual, numerical speedup or score increment. A controlled
approximation can make the shared source error small; the remaining
signed center must still satisfy the unchanged physical acceptance
conditions.

## 6. Exact verification and its limited role

`verify_original_block_reuse.py` independently compares a direct
Berezin expansion with complementary Pfaffian minors and the exact
fine pushforward in a finite rational algebra. It checks the common
probe polynomial, the complete fine plus retained mass response,
and a retained kernel with a nonzero four-source coefficient. It also
checks the exact constants in (5) and (12). This auxiliary algebra
is not an original Wilson gauge field, a physical gauge integral,
or a timing experiment. The application to the original lattice is
the support and dimension argument in sections 1--4, using the
companion block proof and the inherited source definitions.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
