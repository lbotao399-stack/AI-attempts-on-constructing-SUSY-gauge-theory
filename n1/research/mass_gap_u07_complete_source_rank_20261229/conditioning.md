# Conditioning on complete retained pairs

Use the [same positive sea](README.md) and the original centered
source order. The background includes the bare links and the whole
auxiliary history. A positive measure in this proof need not have
mass one. All complete pairs below are **unscaled** unless the
physical factor is displayed.

## 1. The measure whose small events we need

Fix a selected period $d$ and a retained level $s$. Use
[Source §§1–3](../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Write $d\pi_m=p_m d\mu/\mathcal Z_m$ for the vacuum probability.
Let $\mathcal L_s$ be the $6V_s$ complete output lines, and $A$
a subset. Use the two microscopic rows $u,u'=\bar u J_{\rm spin}$
of $B_{s,N}$ for each selected line of chirality $\sigma$. Include
its product sign $\sigma$. In the notation of
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
and Source (5), set
$$
 d\lambda_A = P_m(A)\,d\mu/\mathcal Z_m,\qquad
 \nu_{m,s}=\sum_{A\subseteq\mathcal L_s}\lambda_A .
$$
The empty subset gives $\pi_m$. The signed complete words are
nonnegative, including on rank-changing histories, by the
microscopic mass expansion in Source. More importantly,
$$
 \frac{\|T_s^m\|}{\mathcal Z_m}\,d\mu\ \le\ d\nu_{m,s},\qquad
 \nu_{m,s}(1)\le C_{s,d}.                                         \tag{1}
$$
Here and below $\nu(1)$ means the integral of the constant one.
The first inequality is on each draw **before** averaging the finer
links. For the second use [Analytic (5)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at the common stop, pushed to the fixed level as discussed below.
Equivalently compare the signed complete readings to zero mass
after pushforward and use [Variation §4](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
at $s$. The number of subsets is fixed in this cutoff limit.
We never take a limit of that number in a bound asserted to be
uniform in the retained level.

On the original admitted fields the index belongs to $4\mathbb Z$.
Each complete line contributes $2$ modulo four, independent of
the sign of its chirality. Hence $P_0(A)=0$ pointwise if $|A|$ is
odd, by [Chirality (1)](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md).
Analytic (5) applied to this **linear** reading gives
$\lambda_A(1)=o(1)$ for those subsets. Their contribution on any
event is therefore negligible. For the rest of this proof $|A|$
is even. The subset can have nonzero chiral excess, and its weight
need not be uniformly integrable relative to vacuum probability.

## 2. The conditional covariance, including singular histories

Put $K=(1-D)D_m^{-1}$, $D_m=D+m(1-D)$ and let $U$ be the stack
of the two ordered rows of each line of $A$. It has $h=2|A|$
rows. In the paired frame, $C=-J_{\rm spin}\Gamma$ and
$C^{-1}U^T=U^\dagger J_A$, where $J_A$ has blocks
$\sigma\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Indeed $C^{-1}(u')^T=\sigma u^\dagger$ and $u''=-u$.
Set $G=UKU^\dagger$. The complete skew block is $GJ_A$.
For the empty subset use $T=K$. On the invertible stratum let
$$
 H=I-KU^\dagger G^{-1}U,\qquad
 T=HK=K-KU^\dagger G^{-1}UK.                                      \tag{2}
$$
The Pfaffian block elimination is a unit triangular congruence.
On any appended raw list $v_1,\ldots,v_n$ the undivided
coefficient including the signed complete block equals
$$
 P_m(A)\operatorname{Pf}\big[v_i T C^{-1}v_j^T\big] .
                                                                    \tag{3}
$$
Indeed the subtracted block is
$K C^{-1}U^T(GJ_A)^{-1}U K=KU^\dagger G^{-1}UK$ before the last
charge conversion. Pairs are even and moving the complete block
to the front has positive sign. A physical centered test slot is
scaled by $\sqrt{1-m}$, so each test contraction in (3) then
has its factor $1-m$. The divisor is still the one $\mathcal Z_m$.

If $G$ is singular take a nonzero left null vector $w$.
By the native identity $\operatorname{Re}K=mKK^\dagger$,
$$
             m\|wUK\|^2=\operatorname{Re}(wGw^\dagger)=0 .
$$
As $m>0$, the same row combination annihilates the whole extended
skew matrix, including any appended columns. Its Pfaffian is zero.
This deals also with dependencies of the original rows and height
one. Define $T=0$ there for integrals under $\lambda_A$. Formula
(3) holds on both strata and the singular stratum has
$\lambda_A$-measure zero. All operations are Borel. No estimate
uses the size of $G^{-1}$.

On the invertible stratum $TU^\dagger=0$, $UT=0$ and thus
$HKH^\dagger=T$. Taking Hermitian parts gives
$$
     \operatorname{Re}T=mTT^\dagger,\qquad
     \operatorname{rank}(K-T)\le h .                              \tag{4}
$$
In particular $\|T\|\le1/m$. The row pairs intertwine the
quaternionic structure and $U\Gamma=\Gamma_A U$ with the indicated
sign on each pair. Taking adjoints or applying the antiunitaries
in (2) gives $T^\dagger=\Gamma T\Gamma$ and the same quaternionic
reality as $K$. Also $TC^{-1}$ is skew by (3)'s Schur block.
Thus on a complete appended line $v$ of either chirality we get
the unscaled identity
$$
 P_m(A,v)=m P_m(A)\|vT\|^2 .                                       \tag{5}
$$
For the signed four-slot inequalities of
[Rank (1)–(2)](../overlap_adjoint_20261205/ObserverRank/rank.md)
one may now use $T$ in place of $K$, with $P(v)=m(1-m)\|vT\|^2$.
Their proof uses exactly skewness, the partner identities and the
same-chirality Gram formula, all of which hold here. The spectral
projections later in this proof always belong to the original
$D^\dagger D$. There is no assertion that they commute with $T$.

## 3. One derivative for each even subset

Fix a test level $t\ge s$. A chiral row $v$ may be any bounded
combination of rows of $B_{t,N}$, with coefficients depending on
the retained data there. Include the measured partners. We claim
on the common sequence, with fixed-plateau constants, that
$$
       \int\|vT\|^2\,d\lambda_A\le C_{s,t,d,J}\,\beta_N/a .          \tag{6}
$$
First use a coordinate at $t$. For $z$ at this finite cutoff define
$$
 Y(z)=\frac{e^{-b_N(z)}}{\mathcal Z_0}\int P_{az}(A,v)\,d\mu,\qquad
 Z(z)=e^{-b_N(z)}\mathcal Z_{az}/\mathcal Z_0 .
$$
These are exactly the mass insertions and numerical extraction of
[Response §§1–2](../overlap_adjoint_20261205/CriticalHeights/response.md).
There are now $|A|+1$ complete retained lines. This number is
**odd**. Hence the entire constant coefficient is zero on every
admitted field, including in nonzero index sectors. The derivative
of the extracted scalar multiplies zero. With $e$ a microscopic
line and both signs included,
$$
    0\le Y'(0)
      =\frac a{\mathcal Z_0}\sum_e\int P_0(e,A,v)\,d\mu
      \le C_{s,t,d,J}\,\beta_N .                                   \tag{7}
$$

Here is the last inequality, with the order of stops made explicit.
During a fixed terminal plateau use the frozen stop $b\ge t$.
On the same history $B_{s,N}=B_{s,b} B_{b,N}$ and likewise for
$t$. Lower substitutions at fixed $b$ have bounded norm. With
$e$ compulsory the norm of the remaining exterior vector at $b$
is bounded by the sum $P_{0,b}(e)$ over all complete output
subsets with $e$ compulsory. This follows from the compulsory-line
version of [Source §3](../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
or from the coefficient of the squared strength of $e$ in
[Variation (1)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md).
It applies even if $P_0(e)=0$. Applying the bounded multilinear
reading of $A,v$ to this vector bounds the integrand in (7) by
$C_{s,t,b}P_{0,b}(e)$ on each draw. Now apply the *unmarked*
bound of Response (3) at $b$, with its
[sharp running estimate](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md).
This is only a single microscopic mass derivative. In particular
we have not estimated a product of arbitrary inverse-row costs.

For the remainder use Response (4) on the same analytic vector
at $b$ and apply the lower substitutions and the finite reading
on the retained data. The $z$-independent rows cost a fixed
constant. For $m=a\rho$ this gives
$|Y(\rho)-\rho Y'(0)|\le P_N\rho^{3/2}$ and
$\operatorname{Re}Z(\rho)\ge1/2$ eventually.
Now (5) gives $Y(\rho)=Z(\rho)a\rho\int\|vT\|^2d\lambda_A$.
Take real parts, use (7) and absorb the remainder. This proves
(6). Finite linear combinations with bounded random coefficients
follow by Cauchy–Schwarz on the finitely many coordinate rows.

The proof uses lower data only **after** the finer integration
when reading the analytic vector. It uses domination before the
finer integration in (7), where the summands are nonnegative.
At a fixed plateau all levels and dimensions in these substitutions
are fixed. Onsets for their use as the plateau changes are specified
in [the limit argument](transfer.md).
