> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Fixed-period continuum tests of the full supercurrent and local fields

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the [physical step](physical-step.md)
and [same vacuum (6)](same-vacuum.md). The cutoff is always the
original massless adjoint half-overlap with the same Wilson coupling,
collar and four negative spin signs on the periodic gauge lattice
in trivial center background. The construction uses the selected
target and depth subsequence there. Denote the physical period
by $d$. We may discard finitely many initial periods so $d\ge3$.

## 1. Result

There is a further single depth subsequence on which the following
hold at every retained $d$.

* Use gauge-invariant polynomial fields in the curvature, gluino
  and covariant derivatives, including total derivatives, with
  the reading convention below. All finite joint tests have limits.
  Use the same local subtractions on every sublist. For $p$ fields
  of dimensions at most $\Delta$ put
  \[
     D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil),\qquad
     m=D+1+\lceil\Delta\rceil .
  \]
  For bounded field coordinates, the absolute value of each
  regulated expectation past onset is at most
  $C_{d,p,\Delta}\prod_i\|f_i\|_{C^m}$.
  A sufficient total order for joint profiles is
  $p(m+4)+2$. Constants allow the fixed choices of stencils,
  length units and reference levels. The same assertions hold
  on replacing any fixed collection of labels by current
  components, counting each at dimension $7/2$.
* In particular the six bilinears and the entire
  $24$-dimensional space $F_{\mu\nu}\cdot\lambda_\alpha$
  have a bounded invertible comparison with the original
  fixed-order coordinates, at each fixed period. For these
  minimal weights the comparison is an exact equality of
  microscopic singleton stencils. A bounded sequence of current
  vectors in the original reading coordinates can be included
  after extraction. This includes the two unit vectors in
  [Supercurrent, Theorem 4](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md).
  No conservation hypothesis is needed for this assertion.
* For any finite number of nested fluxes at mutually positive
  separation, ordered from outside to inside, the integrated
  odd density operations of [Ward density §2](ward-density.md)
  have limits on all these tests away from the shells. Use
  $m+1$ on the cutoff functions differentiated to obtain
  the flux profiles. The statement includes both spin
  components and the reflected ones. All comparisons use the
  one original denominator with every allowed saturation.

These are subsequential distributional estimates. In particular
no uniformity as two distinct shells approach each other is
asserted by the last part. The common normalization of the
charges by translations and their action in the physical
vacuum require additional arguments.

## 2. One list of fields and the inverse on it

Use the radial data of
[Fields §§1–2](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md).
At weight $w$ keep the whole invariant space in curvature
arguments of orders $r$ with cost $2+r$, and spin arguments
of orders $l$ with cost $3/2+l$, exterior in the latter.
Expand commutators before assigning coefficients. The two
minimum positive weights $w_0$ are $3$ and $7/2$.
Use $r_w$ the first level with $J_s\ge\lceil w\rceil$,
length $\rho_s=b_s^2 a_s$ for derivatives of profiles
and physical factor $a_{r_w}^{-w}t_{r_w}^n h_{r_w}^k$
on the type with $n$ curvatures and $k$ spinors. In particular
divide this factor by $2/\sqrt{x_*}$ for one clover in
the current convention of [Products (1)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
The stencils in the initial exponent include the volume
element. The rescalings of coefficients do not alter the law.

For an upper weight $\bar w$ read all pairs
$(w,\alpha)$ with $w+|\alpha|\le\bar w$ in the given
parity, using the divided monomials of the external positions
in units of $\rho_s$. Include the lower readings even when
the sought field has only a top component. For zero full
reading the linear step on one child, including its extracted
scalar, costs
\[
              C_j L^{-\max(\bar w+1,w_0)} .                         \tag{1}
\]
Indeed the term of degree $l$ in the profile Taylor expansion
has zero numerical readings through $\bar w-l$ and costs at
most $C_j(4/L)^l$ in the old profile units. Apply Physical
step §6. The remainder with $l=\bar w-w_0+1$ uses the
same profile gain and the estimate at $w_0$. On derivatives
of smaller order use Taylor's formula on the derivative.
Higher derivatives supply the gain directly. Powers of the
cover number from the diameter use the spare exponent.
For an empty reading list use just the lowest estimate.
This proves (1) on the common short sum. Long and forced
parts retain the small errors of Physical step §6.

Now take the raw dual columns and construct the columns
$D_s^{(w)}$ and diagonal lifts $\mathcal D_s$ in
[Columns (4)–(6)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
In the average $L^{-4}\sum_u T_s D_{s+1}^{(w),u}$
the indices $u$ run over all actual children of the given
root. A translated monomial about the parent expands about
each child. The factor on each positive degree $l$ is at
most $C_j(4/L)^l$ and the degree-zero term uses the
corresponding power of the center offset. Use the full
triangular reading equations of Columns §3. They only
need the top identity and lower zeros of the column
still being constructed. The constant test has top block
$L^{-w}H_w$ up to $C_j K(j)L^{-w-1}$ by Physical step §6,
\[
      H_w\big|_{n,k}=(t_s/t_{s+1})^n(h_s/h_{s+1})^k .
\]
On nonconstant tests each lower reading through the target
order uses the second estimate in Columns (2) on the
zero-reading child monomial or the shifted constant.
After multiplying by $L^w$ the off-diagonal errors are
bounded by $L^{-9/10}$ for sufficiently large ratio.
The resulting column has norm at most
$C_j^*(1+K(j)/L+K(J_s)L^{-9/10})$ by splitting off the
compact representative and applying (1) to the remainder.
Choose the pre-ratio bounds $K(i)$ for both neighbors,
then the ratios. The new column has all required readings.
The corrected transfer is used to determine the matrices
anew as in [the full reading construction §§2–4](../actual_direct_consumer_high_column_revalidation_20261231/corrected-full-schedule-columns-high-readings.md).

The diagonal lift of a list uses the chain rule before
restricting positions. For profile multi-indices $\gamma\le\alpha$
its matrix uses the factor $\pi(\alpha-\gamma)!/(\alpha-\gamma)!$,
where $\pi$ adds the indices of the positions on each axis.
Thus $\mathcal P\mathcal D_s$ for the full reading $\mathcal P$
is triangular with diagonal one. In the transfer matrix
$\mathcal M_s$ factor $L^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$
out of column $(w,\gamma)$. The remaining matrix is within
$C_jL^{-9/10}$ of the block diagonal of the $H_w$.
Its inverse is bounded by twice the largest inverse block
norm, using $1\le h_{s+1}/h_s\le2$ and $t_s\ge t_{s+1}$.
The inverse column factors act on the left. For
$M_{i,s}=a_i/a_s$ put
\[
 {\cal L}_{s,i}=M_{i,s}^{-4}{\cal M}_{s-1}^{-1}\cdots{\cal M}_i^{-1}.
\]
For fixed list and every $\epsilon>0$ one obtains
$\|{\cal L}_{s,i}\|\le C_\epsilon M_{i,s}^{\bar w-4+\epsilon}$.
Indeed take the remaining pre-ratio constant at index $j$
below $L(j)^{1/(100j)}$. There are only finitely many levels
with $1/(100j)>\epsilon$. This uses the same choices for
all lists eligible at that index.

For comparison with a start at $t<N$ rebuild the columns there
with good indicators and the actual conditional substitution.
At $t-1$ use the two separate bounds. Below that level the
column differences have zero full readings. Thus the difference
estimate of Columns (9) has factors $C_j/L$ on the next
level and $C_j L^{-9/10}$ on earlier weights at the same
level. The unmarked integration is common. In particular the
map integrating a difference on a failed patch retains the
difference factor. These bounds give the extra factor
$\omega_s=M_{s,t-1}^{-1/20}$ at $s<t$ by induction. For
the ordered inverse telescope one differing factor and use
$\sum_{i\le l<s}\omega_l\le C\omega_s$. This proves the
same improvement for the difference of the two lifts.

## 3. Contact prescription and passage to the limit

Use the following recursion from
[Products (2)–(9)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
with the matrices just constructed. Start at $T=N$ or at a
retained $T=t<N$. At a singleton of weight $w$ take
$a_{r_w}^4\mathcal D_s\mathcal L_{s,r_w} v$ above its
reference, with $v$ in the constant profile component.
At $|I|\ge2$ set
\[
 w_I=4+\sum_{i\in I}(\Delta_i-4),\qquad
 r_I=\min\{s:J_s\ge\max(|I|,5,4+\lceil
                      \textstyle\sum_{i\in I}(\Delta_i-4)_+\rceil)\}.
\]
Use all the readings through $w_I$ in the parity of $I$.
With $\mathcal T_s$ the linear **sum** over children,
$N_s(I)$ the nonlinear part from proper subsets and $Q_T=0$,
calculate down to $r_I$ by
\[
 \begin{split}
 A_s&=\mathcal T_s Q_{s+1}+N_s(I),\\
 z_s&=(\mathcal P\mathcal D_s)^{-1}\mathcal P A_s,\qquad
 Q_s=A_s-\mathcal D_s z_s .
 \end{split}
\]
Here $z_s$ is a local reading vector, unrelated to the
unmarked wave. Starting with $v_{r_I}=0$ take
$v_{s+1}=L^{-4}\mathcal M_s^{-1}(v_s-z_s)$ at every
child in its transported basis and $G_s=Q_s+\mathcal D_s v_s$.
The child sum gives $\mathcal D_s(v_s-z_s)$ on these lifts.
Thus $G_s=\mathcal T_s G_{s+1}+N_s(I)$ exactly. Use that
last equation at all earlier levels. The starting counterterm
$\mathcal D_T v_T$ has all arguments at one position. On an
empty reading space take no lift. In particular a subtraction
on a subset is independent of any extra spectator.

Let $W_s(I)$ denote the additional scalar per root including
all connected contributions. For each fixed $0<\epsilon\le1/10$,
\[
 |G_s(I)|+|W_s(I)|\le C_{\epsilon,I}M_{0,s}^{w_I-4+\epsilon}          \tag{2}
\]
in the rooted regular and exceptional bounds of Physical step.
The difference of starts obeys the same estimate times $\omega_s$
on common levels. To verify the powers, assume the estimates
on proper subsets with $\epsilon/(8p)$.
The exponents $w_{I_l}-4$ add to $w_I-4$. By Physical step
(2) their product with the remaining local constants costs
$C M_{0,s}^{w_I-4+\epsilon/4}$. Each such loss is at one
endpoint only. Indeed $x_s=x+(11/(3\pi^2))\log M_{0,s}$
and the finite stage constants, $L$ and $p_s$ are bounded
by $C_\eta M_{0,s}^{\eta}$ for any fixed $\eta>0$ by the
delays of Step (3)–(4). For the difference telescope a single
input, paying $L^{1/20}$ at that same endpoint. The downwards
multiplier on $Q_{s+1}$ by (1), in units of
$M_{0,s}^{w_I-4+\epsilon/2}$, is at most
$C_j L^{-1+\epsilon/2}$, also when $w_I<w_0$. Allow another
$L^{1/20}$ on differences and take the whole factor below
$1/4$. A difference of output projections uses the earlier
undifferenced estimate with a smaller $\epsilon$ and the
column difference of §2. At $t-1$ separate bounds suffice.
In the upward sum
$v_s=-\sum_{r_I\le l<s}\mathcal L_{s,l}z_l$ the inverse
estimate with $\epsilon/4$ leaves the summable
$M_{l,s}^{-\epsilon/4}$. This proves (2) after the endpoint
operations, including the scalar map. Only finitely many
steps precede $r_I$ and their actual orders suffice.

Subtract the entire single-label scalar. On a multi-label
set an odd scalar is zero. For even parity and $w_I\ge0$
subtract $W_s(I)$ evaluated on the Taylor polynomial of
degree $w_I$ of the joint profile about the central site of
the common short lift. Use zero subtraction if the short
lift fails or $w_I<0$. Retain the spin signs in the lift.
On cover $n$ the remainder costs at most
$C(1+n)^{w_I+1}\rho_s^{w_I+1}$ on the unit profile ball.
In the absence of the lift $(1+n)\rho_s$ is bounded below,
so this covers that case. Count at most
$C_d a_s^{-4}(1+n)^4$ roots. With $\epsilon=1/20$ the
total step remainder costs at most
\[
       C_{d,I}M_{0,s}^{-19/20} b_s^{2(w_I+1)}
                         \le C'_{d,I}M_{0,s}^{-9/10}.
\]
For negative $w_I$ the exponent without subtraction is
$w_I+1/20\le-19/20$. On summing, the difference between
the two starts is $O_{d,I}(M_{0,t-1}^{-1/20})$ since
$\omega_s=M_{0,s}^{1/20}\omega_0$. These are the estimates
on the massless part of [the corrected products §§1–3](../actual_corrected_high_products_joint_sources_20261231/higher-fixed-weight-Products-and-residual.md).
In particular one does not multiply two independently
subtracted expectations to get an intersecting test.

Use the decomposition of
[Derivatives §§2–4](../overlap_adjoint_20261205/overlap_schedule_derivatives_dec26.md)
on the invariant radial data. On a derivative of a generator
put the signed derivative on its own argument of the profile
**before** diagonal restriction, in every term. Lowering the
weight by the derivative order pays the same decrease in
the Taylor degree. Thus no derivatives of the diagonal
distribution are lost. This costs at most the extra
$\lceil\Delta\rceil$ derivatives per position in §1.
The identity acts by integration of its argument.

At a fixed level and period, the compensated unmarked norm
and the reciprocal in Same vacuum (6) are finite uniformly in
depth. Expand the marked exponent by partitions of the labels.
By (2) and the scalar sum just proved, the density divided
by the original vacuum is bounded in supremum norm at every
fixed level by a period-dependent constant times the product
of profile norms. This applies before evaluation on the bra,
also to odd words. Include the finite pending subtractions
below that level. The retained and physical starts differ
by $O_{s,d,I}(M_{s,t-1}^{-1/20})$ there. At the final level
this proves the desired scalar bounds.

One can now extract the limits on all periods at once.
For scalar tests use a countable dense family at the
indicated orders and diagonal extraction. For densities
there is also strong compactness. Select convergence of the
bounded fitted numbers at each fixed pair of adjacent levels.
The **unexpanded** one-step kernels between the fixed finite
sites, in the fixed Haar and instruction coordinates, are
bounded in square integral and converge there by dominated
convergence. Indeed the bond likelihood is at most
$\exp(8\kappa\beta_{s+1}V_s)$, the other finite choice
densities are bounded, and the exterior substitution has
operator norm at most one by
[Reflection §4](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md).
There is no dependence on an incoming stationary expansion
in that substitution. Approximate each limiting matrix
entry by finite sums of rectangle indicators. The resulting
finite rank operators converge in operator norm, proving
relative compactness of the images of the bounded inputs at
$s+1$. Apply a further diagonal for these densities. The
uniform bounds and multilinearity extend convergence to all
profiles. This proves the fixed-period part of
[Limits §2](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) here.

Finally use microscopic translation averaging on the scalar
subtraction as in [Translations (5)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
If $Z$ is the normalized source polynomial and $P_N$ the
finite average over microscopic offsets in a terminal cell,
the result is $\exp(P_N\log Z)$. In fact the nuisance
offset occurs only in the scalar subtraction, so its
difference from its average equals $P_N\log Z-\log Z$.
This identity estimates the correction using already
subtracted entries. The average converges by a finite net
on the compact translation orbit of the profiles. All
diagonal and subset properties persist. The same bounds
extend to joint smooth tests by Fourier series, using
integer or half-integer modes as appropriate. A mode tuple
costs at most $C(1+|k|)^{mp}$, and total derivatives of
order $p(m+4)+2$ give an absolutely summable majorant in
$4p$ dimensions. This proves the first assertion of §1.

## 4. A fixed-period test of all current directions

For matching we can avoid taking a volume limit altogether.
We prove a comparison with constants allowed to depend on $d$.
This also avoids using reflection positivity of an interacting
cutoff measure. Keep both chiralities.

Use the two lowest weights and the two probes of
[Pairs §1](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md),
with unit reading at level $q$, supports scaled by $a_q$ at
a fixed positive rescaled separation. Write $w_{12}$ for
the sum of the joint scalars of the connected expansion in
field order. At each fixed period and all sufficiently deep
cutoffs,
\[
  |\omega_{d,N}^{\rm c}(1,2)-w_{12}|
       \le C_d p_q M_{0,q}^{-29/10},\qquad
  p_q=\exp(C(1+\log\log x_q)^3).                                   \tag{3}
\]
The coefficient on the left is connected. To see this, work
first before the scalar averaging. Each single scalar cancels
identically in the connected combination, and there is no
joint subtraction between the two disjoint supports. After
extracting $w_{12}$, each term has a terminal nonscalar
singleton or joint entry, or a product of two singleton
entries in separate expectations. These estimates include
forced entries.

Indeed for $l\ge q$, $R_l=M_{q,l}$, the rooted singleton
cost is at most $p_q R_l^{-9/20}$ by §2 at $w\le7/2$
and the profile derivative factors $b_l^2/R_l$.
For the joint forcing the complete cover must span
$c R_l-C$ sites. One spare exponent gains
$\exp(-c' R_l^{19/20}/b_q)$ up to a constant since
$b_l\le C b_q(1+\log R_l)^2$. With twelve powers from
this gain the forcing costs at most $p_q R_l^{-8}$.
The homogeneous multiplier is at most $L^{101/100}$
after counting children. Backwards summation gives
$p_q R_l^{-7}$ for the joint rooted cost including the
step scalar. On differences from a start at $t>q$
a factor $M_{l,t}^{-1/40}$ remains for $l\le t$ by
[Pairs (3)–(4)](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md).
For this argument the difference at $t$ uses separate
bounds, so one may use the regular stencil at $t$ in
its projected slots. The number of roots at cover $n$
is at most $C(R_l+(1+n)b_l)^4$, which is summable against
the joint decay and spare cover. In particular the sum
of joint scalars changes by at most $p_q M_{q,t}^{-1/40}$.

Below $q$ sum over roots before applying the next estimate.
The linear cost is $C_j L^{-3}\le L^{-29/10}/2$ and
the joint forcing has both singleton gains by Physical
step (2). Thus at level zero the sum of all three remaining
array norms is at most $p_q M_{0,q}^{-29/10}$ by Pairs (5).
For a singleton times the conditional unmarked density,
bound the sum of all unmarked attachments at zero by its
absolute exponential and use Same vacuum (6) once. This
costs $\exp(C V_0)$ with $V_0$ the fixed number of terminal
sites. For two separate expectations allow the square of
this constant. This proves (3), since a further power of
$p_q$ can be included by increasing $C$. Scalar averaging
changes only singletons on the separated supports and
hence leaves (3) unchanged. The proof works on the original
fixed history with the same lowest-weight estimates, using
[the fixed-scale calculation §§2–3](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
before the volume argument. Only one curl or two spinors
occur at a singleton. Use [Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
at a prescribed child. For the odd mark the nonconstant
tensor begins with a curvature in Root gauge §5. Its
remainder costs $L^{-3}$ before the $L^{-3/2}$ open
end when $P=2$. Its zeroth value vanishes by color.
With two letters one more end difference suffices.
For this application the fixed profile length can be
replaced above $q$ by $b_q a_q L^{-\nu(l-q)}$ as in
Lemma 1(a) of the fixed-scale calculation. It preserves
all the lowest readings and costs at most $b_q^5$ in the
scaled test. At the two lowest weights the fixed lift
bound follows also directly from Linear (1) by choosing
the pre-ratio inverse loss below $L^{1/100}$. Thus the
above singleton and joint estimates, including the change
of start, use only the original two moments.

Take $K=\lceil\sqrt{\log x_q}\rceil$, $t=q+2K<N$ and
$[q-K,t]$ in a single plateau. Use the fixed history at
the matched physical resolution and its own window width.
Multiply the two test vectors at each resolution by
$(t_q\sqrt{\beta_q})^n h_q^k$ per insertion as in
[Window (1)](../overlap_adjoint_20261205/overlap_current_comparison_window_dec26.md).
These factors at a fixed $q$ and their inverses are bounded
independently of the cutoff. We specify the application of
that calculation.

1. The estimate at $q-K$ and the sum of earlier scalar
   increments in Window (2) follow from the argument for
   (3) below $q$. On the bounded interval, replacing an
   actual marked term by the flat forms in Window §2
   costs $p_q x_q^{-1/2}$ times the input costs per step.
   For the unmarked attachments use the rescaling in
   Physical step §4. For the principal term the linear curl
   is the curl of the actual minimizing predictor plus
   the selected fluctuation. Its covariance is the marginal
   of the full crossing-row inverse up to $p_q e^{-c_j b_l}$
   by Window floor §§3–4. Its variation on the regular
   chart costs $p_q t_l$ by [Remote response §§3–4](remote-response.md)
   and the differentiated inverse bounds. Use the same
   assigned flag estimates for changes of mask. The
   uncut first means on curls are independent of the
   tree by Stationary input §1. The remaining tree covariance
   thus has at least one local error. For spin use the
   projected contraction of
   [Phase (1)](../overlap_adjoint_20261205/overlap_current_phase_dec25.md)
   after the raw start. The subtracted projection is analytic.
2. Retain the same ordered inverse matrices on the realized
   model and the physical arrays. The flat step multiplier
   is $L^{-w}(t_l/t_{l+1})^n(h_l/h_{l+1})^k$. Hence the
   coefficient of the unweighted stencil at $t$ is
   $(a_t/a_q)^{4-w}\beta_q^{n/2}$ at leading order.
   Telescoping the differences through the window costs
   $p_q^{C K} x_q^{-1/2}$. The composed flat curl covariance
   is computed on the same gauge slice by the two evaluations
   of the joint Gaussian in Same vacuum §3. The bounded curl
   symbol allows cut removal. Window §§4–5 and Phase §§1–3
   give the separated kernels in the two signs of field
   order with rescaled mesh error at most $p_q L^{-2K}$.
   For the original history use the identical phase rule
   with the four-filter end maps. Their pole-subtracted
   projection is analytic and the gauge symbol estimates
   are those of the fixed-scale calculation §§4–6.

Consequently the difference from the free separated forms
at the two rescaled profiles is bounded in each scheme by
\[
 C_d p_q M_{0,q}^{-29/10}
  +p_q\big(L^{-2K/40}+L^{-29K/10}+L^{-2K}\big)
  +p_q^{C K}x_q^{-1/2}.                                            \tag{4}
\]
Every term tends to zero as $q$ increases through these
levels at **fixed** $d$. In particular
$K(1+\log\log x_q)^3=o(\log x_q)$. Here $q$ is used to
choose one finite test after fixing $d$. There is no
requirement that (3) be small uniformly in the period.

Take an integral-one nonnegative profile close to $e_4/2$
and its reflection. At unit time separation the reflected
forms are $3\,1_6/\pi^4$ and $12\,1_{24}/\pi^4$
by [Matching (3)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
In particular reflection reverses the order of the first
spin pair, and the minus sign on a time plane compensates
the negative curl contraction. Choose the profiles so
smearing changes each matrix by less than a quarter of
its smallest eigenvalue. With these profiles fixed, take
one sufficiently large matched resolution in (4) so
the error in operator norm is below another quarter
on both lists. The choice is made before sending $N$
to infinity. Converting back to the reference vectors
uses finite products with bounded inverses independent
of $N$ at this resolution. Therefore the Hermitian parts
of the corresponding reference matrices $G^i_{d,N}$
are bounded between $c_d 1$ and $C_d 1$ with $c_d>0$.

The bare bases coincide. Explicitly, suppressing the common
$a^4$ and profile, the two coefficient matrices are
\[
 C^i=(t^i_{N_i})^{-n}(h^i_{N_i})^{-k}
                (M^i_{N_i-1})^{-1}\cdots(M^i_0)^{-1}
\]
with $M^i_l$ here the singleton reading matrices.
No lower positive weight is available in either parity.
Odd scalar terms vanish. For the even list the translated
scalar vanishes by the charge and the absence of an invariant
axial vector under pair flips, as in Matching §1. Thus
$U_{d,N}=(C^2)^{-1}C^1$ gives literal equality of singleton
insertions, intertwines the antilinear reflections and
satisfies $G^1_{d,N}=U_{d,N}^\dagger G^2_{d,N} U_{d,N}$.
Taking Hermitian parts proves
\[
       \sqrt{c_d/C_d}\,|v|\le |U_{d,N}v|
                            \le \sqrt{C_d/c_d}\,|v| .               \tag{5}
\]
This proves the fixed-period comparison without any assumption
on restoration of supersymmetry, positivity of every cutoff
reflection matrix or vacuum energy. Select both matrices
and both current vectors on the diagonal of §3. For a mixed
word use the converted vectors on every sublist before the
common contact prescription. Equality to a different choice
of mixed contact terms is not implied.

## 5. The integrated odd operation

On the same sequence take a finite list of odd fluxes. In
the physical coordinates these are linear combinations of
the curvature–gluino fields with test functions supported
in the shells. Pick a coordinate patch for each spin test
and extend with the prescribed signs. Let $\eta_j$ equal
the required spin component on the interior and vanish
beyond the outer edge, so the flux uses derivatives of
$\eta_j$. Take shells separated by positive distances.
For $i<j$ require the support of $\eta_j$ to miss the
shell of $i$, including the corresponding positive margin.
The microscopic stencil radii at the lowest odd weight are
bounded in lattice sites by §4. The local vector fields
$V_j$ of Ward density §1 have this property as well.
Consequently $V_j J_i=0$ for $j>i$ at sufficiently large
depth. The matrices and subtraction coefficients are held
fixed in that statement. For centered differences in a
profile one may replace them by the smooth derivative with
error tending to zero in $C^m$ on a slightly enlarged
support by the integral mean formula. This estimate uses
the **normalized** current as one field.

Take $A_N$ the subtracted interior word and any spectator
word, in their desired order, with the supports away from
the shells. Keep joint contacts within these words. In
the microscopic integral at fixed $d$ let $\rho_k$ be
the normalized density of Ward density §1. With
$\mathcal W_j=V_j+M_{J_j}$ its exact integration formula
gives
\[
  \sum_k\int\mathcal W_1\cdots\mathcal W_b(\rho_k A_N)
       =\sum_k\int J_1\cdots J_b\,\rho_k A_N .                       \tag{6}
\]
Indeed in the recurrence for $P_j$ every variation of an
earlier current vanishes. Smoothness at the collar under
any fixed number of differentiations follows from
[Bare rows §§1,5](bare-rows.md). All sector contributions
are summed before estimating (6). The right side is the
regulated product in §3 since each possible cross-shell
counterterm on a common diagonal has zero test. Its
bounds and limits now follow there and in §4. The conclusion
concerns the integrated sum of the variation and defect
terms, with the same density in each. It gives no separate
continuum estimate for an arbitrarily rescaled bare breaking
term. In particular when the two shells are reversed the
term $V_j J_i$ need not vanish. Neither a contact Ward identity
at coincidence nor the value of an instanton transition
matrix is inferred from (6).
