# Mixed coefficients on the full microscopic list

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use [Trajectory](trajectory.md). We give the microscopic
extension needed to use the breaking rows on this family.
This step concerns ordinary unfiltered marked products.
The spectral conclusion uses precisely the delayed
prescription of [Selection §1](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md) at *both*
ends of [Sharp (2)](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).

Here are the rules. The reference coordinates, the waves,
all unmarked operations and all terms at mass degree zero
are fixed exactly as in
[Products (1)–(9)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md),
[Several (1)–(6)](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
and [Local (1)–(4)](../overlap_adjoint_20261205/overlap_local_breaking_expansion_dec29.md).
Use one independent square-zero source of the proper
parity per physical field or original row. Let $I$ be a
nonempty subset. A field has its physical weight and
an equation or breaking row the upper weight $9/2$,
including a derivative when on a current. The entries
at a fixed small cutoff that uses a finite order
are always taken beyond its prescribed onset.

## 1. Pure mass and finite mixed orders

Write $m_l^*=M_{0,l}$ for the inverse relative spacing
of level $l$ on the increasing schedule, $M=m_N^*$.
Stars here distinguish this notation from the mass.
Use a complex source parameter $z$ in the microscopic
factor $U_{az}$ of [Source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and evaluate
at $z=\rho$. An occurrence has weight 3. It is an
integrated constant periodic profile, with no restriction
on its position. It is placed in the exponent first
and has no microscopic higher pure powers in that
exponent. In particular there are no artificial pure
mass counterterms in the bare action.

Write $H_{l,p}$ for the nonscalar increment of pure
degree $p\ge1$ per anchor in the logarithm. One can
use the bound, with a single polynomial on a plateau,
$$
              |H_{l,p}|\le(P_N/m_l^*)^p .                           \tag{1}
$$
Indeed in [Analytic (1)–(3)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md), stop at
$l$ and take absolute ordinary series on the circle
of radius $m_l^*/P_N$. The degree-one bound at every
$i\ge l$ is at most $P'_N m_l^*/(P_N m_i^*)$.
Choose $P_N$ so the induction following Analytic (2)
has the stated slack at the coarsest of these levels.
It then has the same slack at all the others. This
bounds the nonconstant series by one and proves (1).
There is no need to evaluate a normalized vacuum on
that circle. The degree-one bound for an individual
signed component follows on the original schedule
from [Charged transport (4)](../overlap_adjoint_20261205/overlap_charged_transport_dec25.md)
and [Log (1)](../overlap_adjoint_20261205/overlap_window_log_dec25.md). On the increasing
schedule use the two signs **separately** in
[Probe (2)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md),
whose two transported orientations and common coefficient
$a$ give the required bound before addition. The same
proof of (1) thus uses two formal mass variables,
with the absolute sum at each total degree, on shrinking
the radius by a fixed factor.

For $p\ge1$ let
$$
       w(I,p)=4+\sum_{i\in I}(\Delta_i-4)-p .
$$
Use the exponent coefficient of the $I$ positions and
$z^p$, with the factorial convention of Analytic §1.
For these mixed coefficients do **not** cancel a
numerical term against the vacuum. Run Products (4)–(5)
with upper weight $w(I,p)$, treating the mass arguments
as additional positions with constant test. Thus at
the bare end the prescribed field term is the one-site
stencil on the external profiles given by that rule.
At an even scalar subtract the lifted jet through
$w(I,p)$ of Products (8) when that number is nonnegative.
Jets on the constant profiles just give evaluation.
Translation corrections use
[Translations (5)–(6)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
For the mixed orders it also suffices to keep their
unaveraged diagonal placements, since the *subtracted*
functional in every positive mass order here tends
to zero. We use the same translation convention as
at zero, applied through the finite jet orders below.

For a precise finite construction define
$$
 p_I=2+\left\lceil 4+\sum_{i\in I}\max(0,\Delta_i-4)\right\rceil .
$$
Only $1\le p<p_I$ need be treated individually.
At $p\ge p_I$, $w(I,p)\le-2$. There is no projection
and no scalar subtraction. At every mixed order
the reference for each subset is the one in
Products (2), with the actual number of occurrences
and weights. Thus the prescription on a smaller
list never depends on a larger list for which it
is used. Pure mass occurrences are symmetrized
after taking the coefficient. Equivalently work
with finitely many distinct commuting labels at each
fixed order and divide by $p!$. Splitting the mass
arguments among inputs cancels the corresponding
multinomial denominator as in Analytic §1.

Here and in the estimates below there is one convention
for a row with **just** mass spectators. At first
construct its $p=1$ projected coefficient as just
specified. In [Mixing](mixing.md) we bound the resulting
one-field term and allow its removal, leaving the
literal single row when no other external source is
present. For an ordinary field which needs a
mass-dependent lower-dimensional subtraction keep
that subtraction. Raw and normalized products are
related by multiplication of their actual triangular
exponentials, not by omitting the lower terms.

## 2. Estimates at fixed orders

At $p=0$ use Products (6) and Several (4), with the
original signs and profile differences. At every fixed
mixed order the increments $G_{l,I,p}$ and the new
per-root numerical terms $W_{l,I,p}$ have bound
$$
          E_N(m_l^*)^{w(I,p)-4+\eta},\qquad 0<\eta<1/10,             \tag{2}
$$
also for $Q_l,z_l,v_l$ of Products where present.
The constants can depend on the fixed data, including
the order. Here is a verification of the application
of the induction. In the nonlinear forcing each
input has either fewer external positions or the
same positions and lower mass degree. Use (1)
for pure inputs. For other inputs use (2) at
$\eta/(8(|I|+p))$ or the corresponding degree-zero
estimate. The exponents $w-4$ add to $w(I,p)-4$.
Constants from any fixed number of occurrences are
absorbed in $E_N$. In bounding the homogeneous
iteration this factor is carried **once**, not
once per level. The remaining local powers of
$L_{l+1}$ and the hit losses fit the $\eta/4$
forcing allowance of Products §3. A raw first step
with several rows uses
[Startup (5)](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
Adding quadratic mass factors changes neither
the number of differentiated collar powers due
to these rows nor the number of distinct available
spin coordinates on a failed site.

If $w(I,p)$ is below the first field weight the
field projection is empty. Otherwise use the
same inverse solve on the full space of the
allowed spin, charge and profile derivatives.
The mass labels may be kept in the formal profile
space during the solve and then set constant.
The difference after projecting off the allowed
readings satisfies
[Columns (3)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
The normalized downward multiplier is at most
$C_j L_{l+1}^{-1+\eta/2}\le1/4$. The upward
multiplier from any ancestor $i$ is bounded in
the units of (2) by the geometric sum of
$M_{i,l}^{-\eta/4}$, by Columns (8).
All lower steps below the fixed reference use
ordinary forward propagation. This gives (2)
exactly as in Products §3 and includes the scalar
of that step. The bound remains true with
extra factors from a fixed number of explicit
soft rows as specified in [Mixing](mixing.md).

After summing the roots, for an even set the
weight $w(I,p)$ is integral. When nonnegative the
Taylor gain of Products §4 is
$O((b_l^2/m_l^*)^{w(I,p)+1})$ up to summable
cover powers, where $b_l$ is the cover radius.
A lifted support which fails the local test
uses the same exponential tail there. For a
negative weight omit the jet. Thus the absolute
numerical *remainder* after degree-$p$ evaluation,
summed over the volume on step $l$, is at most
$E_N\rho^p (m_l^*)^{-4/5}$, choosing $\eta$
small. Odd sets have no numerical term. This
proves summability through all the fixed mixed
orders. In particular a mixed jet may be large
before subtraction. Its coefficient is retained
in the local product formula. It is never charged
as a small physical expectation on its own.

## 3. Why no assumption about arbitrarily many mass spectators is needed

Here is a tail argument on the actual connected recursion.
Call $T_{l,I}$ the absolute sum with the radius $2\rho$
at mass orders $p\ge p_I$, counting a numerical
term only at its extraction. For any fixed $I$ we have
$$
 T_{l,I}\le E_N \rho^{p_I}
       (m_l^*)^{w(I,p_I)-4+\eta}.                                   \tag{3}
$$
Work first with any finite truncation and induct in the
number of external labels. A proper sublist $J$ needs
its finite estimates through order $p_I-1$, even if
$p_J$ is smaller. These follow directly from the
fixed-order argument of §2 with empty projections
when appropriate. For its higher tail at $p_I$ run
the same induction with the larger cutoff $p_I$.
There is no uniform induction on a changing weight
here. More formally fix a largest list and a common
integer $D$ at least all its $p_J$. Carry out all
finite estimates through $D-1$ and all tails at $D$.
To obtain (3) take that largest list to be $I$
and $D=p_I$. Once the projection and scalar terms
are empty these choices do not change any coefficient.

On a step of ratio $L$ put $x=m_l^*$, $x'=Lx$.
The tail of the *same* external list is acted on
linearly by the unmarked map. With no projection the
homogeneous norm is at most $C_j L^{4-w_0}$ by
Columns, with $w_0$ the least field weight in the
parity sector. Terms containing this tail in a
nonlinear operation can have only pure mass
companions. By the rooted derivative of
Analytic (1) and (1) above the additional multiplier
is at most $P_N\rho/x'$. The combination, in the
units of (3), contracts by at least a factor two
on the upper interval after the choices of the
ratios and delays. Indeed $w(I,D)\le-2$ and the
extra ratio on changing units is
$L^{w(I,D)-4+\eta}$. Only the original finitely
many steps below a fixed reference may have a
larger constant.

For all other terms root at an external label.
There are at most $|I|$ inputs with external
labels. Give each either its finite order or its
tail order $D$. Use (1) for all the pure inputs.
Their orders plus the recorded orders total at
least $D$. Equivalently sum on the first $D$
mass occurrences in the majorant, retaining
an extra geometric series on the rest. For $k$
pure inputs and total pure degree $q$ there are
at most $2^q$ positive compositions and at most
$C_I(1+k)^{|I|}$ interleavings with the external
inputs. Products (7) includes the exponential
divisor and a scale polynomial per input.
Thus any unneeded positive powers are summed
with ratio at most $P_N\rho/x'$, increasing
$P_N$ once. The first $D$ mass powers supply
$\rho^D(x')^{-D}$ up to a polynomial. If a
proper tail is used, its own $E_N$ is charged
once for that external group. The external
weight exponents still add. This gives forcing
bounded by
$E_N\rho^D x^{w(I,D)-4+\eta}$, allowing the
fixed smaller exponents on proper groups.
The same argument applies to the initial
connected operation as in §2. A high mixed
field term at the bare end is absent. Iteration
of the contraction proves (3) uniformly in
the truncation. The argument does not use
$C_{I,p}$ of (2) as $p\to\infty$.

There is a minor detail about the numerical output
of the step. Its linear multiplier can be bounded
separately by the same one-input estimate with
the scalar extracted at that step, or by a
fixed power of $L$ and the step polynomial.
In the latter case use (3) on the nonscalar
input with $\eta/2$ first and the growth
allowance of Products §3 at the endpoint.
The scalar is never iterated. The volume factor
$x^4$ is then summable against (3) since
$w(I,D)\le-2$.

## 4. The measured operator before the added fine probes

At a fixed late stop $s$, all new terms on a nonempty
external group, after summing their nonscalar costs
over anchors and the numerical remainders over the
higher levels, are bounded by $E_N\rho$.
The complete exponential on the finite external
list has this same difference bound by the finite
partition formula. The original zero-mass entries
are bounded at this fixed stop. Use [Analytic §3](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
for the pure mass factor, the physical denominator and
the remaining unmarked arrays. Thus for either sign
component or the signed sum, on the complete retained
vector and its lower history,
$$
    \|V_{N,m}(I)-V_{N,0}(I)\|_{\rm TV}\le E_N\rho .                  \tag{4}
$$
The same bound holds for one logarithmic derivative
of the mass parameter in the difference. Use the
two-variable estimate through $2\rho$, or sum
$p 2^{-p}$ times the absolute coefficient bounds.
The denominator on this small polydisk follows by
the stopped mass estimate before division on its
finite output, after removing the common numerical
factor. For the finite translations used above,
(4) first applies before the extra scalar correction.
Taking the connected logarithm through any fixed
external order only uses lower products and the
normalized empty coefficient one. The averaging
operator on the finite translated tests is bounded
at each such order, with the same enlarged support.
Thus the *difference* of the extra scalar corrections
has the same bound, by Translations §§2–3.
One can equivalently freeze the reference corrections
for these limits.

All equalities here are on the finite Berezin
polynomial with the specified external local
counterterms. To verify this, at any fixed mass
order introduce distinct square-zero pairs at
the actual sites. Products (4) solves for their
bare field term by an exact upward and downward
identity. Pure mass terms are generated by
multiplication on the ket, with no inverse change
on the law. Thus each coefficient agrees. Absolute
convergence of the residual series and finiteness
of the pure numerical exponent at fixed cutoff
give the evaluation at the stated $m$. This
proves (4) on the actual regulated family.
