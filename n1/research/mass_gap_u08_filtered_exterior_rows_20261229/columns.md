# A single filtered endpoint with every other retained slot available

Use the regulator, trajectory and hypotheses in [the statement](README.md).
This section works at one fixed retained stop $s$ and period $d$.
Write $D$ for the fine half-overlap, $a$ for the fine spacing,
$\beta$ for the actual inverse coupling and
$$
 D_m=D+m(1-D),\qquad K=(1-D)D_m^{-1},\quad m=a\rho>0.
$$
The fine unitary charge matrix in covariances is $J=C^{-1}$.
Use all of $B=B_{s,N}$, including both Weyl types and their
paired rows, in counting units. Denote its **complex output
dimension** by $D_0$. All Hilbert norms on exterior spaces give
the increasing ordered monomials norm one. Work with the probability
$\pi_m=p_m\mu/\mathcal Z_m$ on the original fields and history.
Thus the fine Pfaffian is already present once. Every Gaussian
coefficient below is divided by $p_m$ on a draw. We use no
inverse or division at $m=0$.

## 1. The two positive weights

For each subset $A$ of the complete retained lines use their signed
unscaled reading of [Source §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
and write $p_m F_A=P_m(A)$. Put
$$
   E=\sum_{|A|\ {\rm even}} F_A,\qquad
   O=\sum_{|A|\ {\rm odd}} F_A,\qquad F=E+O .
$$
All terms are nonnegative. $F\pi_m$ is the complete measure of
Source (5). Under the stated inputs, at fixed $s,d$,
$$
       \int F\,d\pi_m\le C,\qquad
       \int O\,d\pi_m\le C_J\beta\rho.                              \tag{1}
$$
Here $J$ as a subscript denotes the terminal plateau, unrelated to
the charge matrix. The first bound is [Analytic (5)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
and fixed-prefix pushforward. For the second use the odd sum as
**one linear reading**. This is the compulsory derivative argument of
[Response (2)–(5)](../overlap_adjoint_20261205/CriticalHeights/response.md),
also used at odd complete rank in
[the deep-height estimate](../mass_gap_effective_frame_guarded_kinetic_raw_likelihood_sources_20261230/B1/D01-851-actual-odd-complete-retained-rank-deep-height-source-dec30.md).
Here are the details for this choice of stop.

At zero mass each odd summand vanishes on every admitted field
by [Chirality (1)](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md).
Its excess is two modulo four. The index is a multiple of four.
At this fixed cutoff extract the same scalar $b_N(z)$ at mass $az$
from the vacuum and the undivided sum. Set
$$
 Y(z)=\frac{e^{-b_N(z)}}{\mathcal Z_0}\int
        \sum_{|A|\ {\rm odd}}P_{az}(A)\,d\mu ,\qquad
 Z(z)=\frac{e^{-b_N(z)}\mathcal Z_{az}}{\mathcal Z_0}.
$$
The derivative of the numerical exponential multiplies zero.
Hence $Y'(0)$ is $a/\mathcal Z_0$ times the integral of
$\sum_{e,A\ {\rm odd}}P_0(e,A)$, where $e$ runs over both
chiralities of individual microscopic lines. It is nonnegative.
At a fixed terminal stop $b\ge s$ the norm of the vector with
$e$ compulsory is at most the sum $P_{0,b}(e)$ over **all**
complete $b$-subsets with that compulsory line. This follows by the
squared line-strength coefficient in Source §3. Applying the
unchanged lower substitution $B_{s,b}$ and the fixed odd evaluation
costs $C_{s,b,d}$. Thus Response (3) at $b$ with its
[sharp unmarked mass estimate](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md)
gives $Y'(0)\le C_J\beta$. No sign has been required of a compensated
coefficient of order two or higher.

For the remaining orders, use the integrated vector at $b$ and
its absolute Taylor bound at $\sqrt\rho$ from Response §2,
then the fixed lower reading. After increasing the onset, the
absolute sum of orders $j\ge2$ at this radius is at most one.
Since $\rho^j\le\rho(\sqrt\rho)^j$ on those orders,
$|Y(\rho)-\rho Y'(0)|\le\rho$. Also
$\operatorname{Re}Z(\rho)\ge1/2$. Taking real parts in
$Y(\rho)=Z(\rho)\int O\,d\pi_m$ proves (1). [Odd](Odd.lean)
and [Physical](Physical.lean) give the exact scalar steps. In
particular (1) uses neither a spectral projector in the analytic
source nor a bound on $\mathcal Z_m/\mathcal Z_0$.

## 2. A parity estimate on the entire output

Write $H=BKB^\dagger$, $C_*=BKJ$, $M=C_*B^T$ and
$$
   \xi=\exp\!\left(\sum_{i<j}M_{ij} e_i\wedge e_j\right),\qquad
   N_*=\|\xi\|\ge1 .
$$
Here $M$ is the skew covariance including its sign in source order.
The retained charge matrix $J_s$ in the paired basis has the blocks
$\sigma\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
of chirality $\sigma$. Since $J B^T=B^\dagger J_s$, $M=H J_s$.
Further, [Source (3)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
gives the **matrix** identity
$$
                  H+H^\dagger=2m C_* C_*^\dagger .                \tag{2}
$$
There is no inverse of an output matrix in this identity.

Separate the exterior components $\xi_0,\xi_2$ by the sum of the
signed chiralities of their occupied slots, modulo four.
These exhaust the even exterior degrees. We have
$$
 \|\xi_0\|\le E,\quad \|\xi_2\|\le O,\quad
                         N_*\le F .                                \tag{3}
$$
Indeed expand the fine mass product over sets $S$ of compulsory
microscopic pairs, **before** division by $p_m$. For this $S$ the
remaining output has excess $2|S|$ modulo four by the same index
rule. Its norm is bounded by the complete sum with $S$ compulsory,
as in Source §3. Only $A$ with $|A|=|S|$ modulo two occur in
that sum. Multiply by $m^{|S|}$ and use the triangle inequality
separately in the two classes. This proves (3), including all
kernel-saturating microscopic terms.

Let $V$ have columns $e_i\wedge\xi$. The following estimate
pays a full fine index **without** counting any fine sites,
$$
       \boxed{\displaystyle
       m\|V C_*\|_{\rm HS}^2\le 2D_0 N_* O .}                      \tag{4}
$$
To see this, take the trace of (2) between $V$ and $V^\dagger$.
The left side of (4) equals
$\operatorname{Re}\operatorname{Tr}((V H)V^\dagger)$.
By the exterior derivative of the exponential,
$\iota_i\xi=\sum_j M_{ij} e_j\wedge\xi$.
Thus the columns of $V M$ are $-\iota_i\xi$, and those of
$V H=(V M)J_s^{-1}$ are signed partner contractions.
In every summand of the trace, creation raises the chiral
charge by $\sigma$ and contraction at its **same-chirality**
partner lowers it by $\sigma$. Starting with the same charge
class gives orthogonal vectors. Only the cross terms of
$\xi_0$ and $\xi_2$ survive. Each creation or contraction has
norm at most one. Column Cauchy–Schwarz gives
$2D_0\|\xi_0\|\|\xi_2\|$, bounded by (4).
See [Trace](Trace.lean) and [Parity](Parity.lean).
A bound obtained by the sum of absolute entries of $K$ would
lose this cancellation.

## 3. The whole first column

Let $E_c$ project onto a **whole** singular height of $D$.
Use all heights including zero and one. The massive heights
are in the same order. For a row $f$ put $f_c=fE_c$ and
let $Y_c$ be its entire unscaled centered coefficient, with
$f_c$ first and every subset of the output slots after it.
Exterior expansion along the first index gives
$$
        Y_c=-V C_* f_c^T,\qquad X=\sum_c\|Y_c\|.
$$
The vectors $f_c^T/\|f_c\|$ on nonzero terms are orthonormal.
Use Cauchy–Schwarz over the lengths followed by Bessel on
each row of $VC_*$. This proves for $\|f\|\le R$
$$
       X^2\le R^2\|VC_*\|_{\rm HS}^2,\qquad
                   m X^2\le 2D_0 R^2 N_* O.                        \tag{5}
$$
Only a single sum over each distinct height occurs. These
estimates are pointwise and hold simultaneously for all such
$f$. [Heights](Heights.lean) uses the conjugated unit
directions so that its Hermitian pairing computes the indicated
ordinary transpose. [One](One.lean) proves (5).

For any event $A$ on the same histories, (1) and (5) give
$$
 \int X^2/N_*\,d\pi_m \le C_J R^2\beta/a,\qquad
 \int_A X\,d\pi_m
      \le C_J R\sqrt{\beta/a}\,\left(\int_A F\,d\pi_m\right)^{1/2}. \tag{6}
$$
In the second bound use the weighted Cauchy–Schwarz inequality
with $N_*$ on $A$. A null event is immediate.
[Event](Event.lean) gives the divided integral and the inequality
on the restricted measure. This argument permits two copies
$X_1,X_2$ on the same history with the **one** division by $N_*$
in their product, by Cauchy–Schwarz in the first bound.
There is no estimate here for a product of unnormalized readings.
The physical choice of $R$ and the return to the original rows
are in [Transfer](transfer.md).
