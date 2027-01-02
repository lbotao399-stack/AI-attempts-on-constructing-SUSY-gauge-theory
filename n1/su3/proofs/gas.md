# Two successive rooted bounds and the measured coefficients

OpenAI Codex, 2027-01-01. Completion of the integration in
[reentry](reentry.md) and [reserve](reserve.md).
Inputs for comparison at the frozen donor are the
[network estimates](../../research/overlap_adjoint_20261205/overlap_full_activities_weights_dec24.md),
[component rules](../../research/overlap_adjoint_20261205/overlap_full_activities_join_dec24.md),
[marked bound](../../research/overlap_adjoint_20261205/overlap_full_activities_integral_dec24.md)
and [two integrations](../../research/overlap_adjoint_20261205/overlap_full_activities_scales_dec24.md).
Use $k\ge4$ fixed, and $A,W$ and the positive list constructed
in those two SU(3) notes for each respective input.

## 1. Scalar and interaction

With $p_R$ the standard **eight-dimensional** Gaussian probability
of the radius $R$ ball, use
\[
\begin{split}
 v'_0 &=81v_0-16\log3+
       240\log[(2\pi/\beta)^4\,\mathcal J(0)p_R],\\
 W'(V)&=\log\det T+W(R(V))+\log\mathrm{Pf}(CL)(R(V)).                \tag{1}
\end{split}
\]
Here $R(V)$ is the zero-hard link array, distinct from the
threshold $R$. The last log uses the compact extension of
reentry §4. In (1) $L$ denotes the fermion lift. The gauge
polynomial $T$ of reserve §1 is positive and its determinant
uses 1920 real coordinates per cell. The factors in $v'_0$
are the exact kernel normalization, hard Jacobians of (1)
of reserve, and the independent good Gaussian probabilities
extracted below. Orbit Haar contributes one.

For the first term of $W'$ use
$\log\det T=-\tfrac12\operatorname{Tr}\log K+
\tfrac12\operatorname{Tr}\log(1+E)$ of reserve §1.
The finite entries of $E$ have absolute weighted row and
column sums below $1/4$ through $k+1$ ordered derivatives
at sufficiently small radii, by the combined finite power
bound there. For $K$ group the powers of $1-K/M_0$ in
blocks of length $n$ with
$(2(n+1)(1+l_0)+3)^4\sigma^n<1/32$.
Use 1920 as the trace price on site blocks. An exponent
at most the reciprocal of the dependency ball size and
a derivative radius at most $1/(32(1+D))$, $D$ the larger
row or column sum of the unweighted positive derivatives
of this block, give row and column bounds below $1/4$.
The residues of smaller length have finite sums. The
logarithm series converges at a root by marking one
block as in reentry §4. Doubling $n$ to meet its test
requires at most polynomial size in $1+J_0$, since the
ranges are polynomial and $\sigma$ stays strictly below
one. All derivative sums of finite powers through $k+1$
before the radius reduction have polynomial bounds by
reserve §1. The geometric sums over blocks preserve them.
Thus $W'$ is in the required norm with polynomial bounds
on its size and reciprocal exponent and derivative radii.
The kinetic construction is independent of these choices.

Besides (3) of reserve, Haar ratios and the face factors
retain the exponentials of the local terms of
\[
\begin{split}
 W(U)-W(R(V))+
    \log\mathrm{Pf}(CL)(U)-\log\mathrm{Pf}(CL)(R(V))\\
 +\tfrac12\chi^TC'[A_c(U)-A_c(R(V))]\chi
                     -\tfrac12\chi^TC'P(V)\chi.                    \tag{2}
\end{split}
\]
Use the tree frame in both evaluations. The full sums
respect gauge covariance. Pair corresponding terms and
group identical supports and types before exponentiating.
Keep the original orbit variables in incoming labels
and restore their rotations in (5) of reentry. The
compensation by $P(V)$ can be nontrivial only within
its fixed neighbourhood of a flag when $3R/\sqrt\beta<
\theta/2$. The input $c_p$ is always retained. In
particular zero extension at a missing physical fibre
continues to hold.

## 2. Expansion and supports

For each selected incoming label choose a monomial with
its norm including $r$ per incoming field and $h$ per
original tag. For every field slot select a mean to one
outgoing slot or a contraction with another field slot.
Take individual terms of the local expansions in reentry (5)
with the respective costs
\[
     (r'/r)|(M_f)_{ij}|,\qquad r^{-2}|(G C^{-1})_{ij}|.             \tag{3}
\]
Use the ordered contraction sign and the exterior permutation.
The mean and contraction support contains both endpoints.
A set of such choices determines the matching. A repeated
slot kills the word. There is no further factorial. Any
two disjoint components include their tags and are even.
Their product is independent of the order of the two
components. The raw sum over entries of a $32$ by $32$
block costs at most $1024$ times its norm.

Select the face flags of reserve §2. For each $\phi_e$ split
standard Gaussian probability into $p_R$ times the sum of
the normalized good restriction $|\phi_e|\le R$ and the
restriction to $|\phi_e|>R$ divided by $p_R$. A selected
large coordinate and a selected flag are each a separate
primitive. An incoming deletion of a positive piece is
charged within its original incoming label. Use all the
following operations in a single expansion.

* Treat terms in (2) of incoming support size above
  $T_0=\lceil(2J_0+2)/s_0\rceil$ as long, where $s_0$
  is a common positive exponent of the local expansions
  including (3) before substitution. The compensation
  by $P$ is always short. Expand each long exponential
  as one plus its deviation on **all** arrays.
* The finite list consists of short exponentials of (2),
  gauge exponentials of reserve (3), hard Haar ratios and
  incoming permanent and undeleted face factors. Keep
  every mandatory gauge exponential of reserve §3 whole.
  Keep all finite factors seeing any large coordinate
  or flag whole, including the Haar support of every
  large-argument logarithm in a retained gauge piece.
  Omitted incoming $q_p$ supply one. Expand each remaining
  finite factor into one plus its deviation. Every selected
  deviation is a primitive.
* Attach all mandatory factors and their dependencies to
  the flags, large coordinates and incoming deletions that
  require them. If several require one factor take it
  once, including its support in all these enlarged
  neighbourhoods. Include each test for incompatibility
  or skipped $q_p$ at the labels involved. Include the
  full flag neighbourhoods for (1)–(3) of reserve in the
  supports, including on long terms. Optional labels
  include the test sites at which another choice could
  require them whole. All such rules refer to primitive
  choices. They need no iterative closure over unselected
  neighbours.

Join by intersection of the enlarged connected supports.
Test incoming disjointness on the **old** supports and
enforce all incidences and every field slot constraint
inside a component. Two disjoint allowed components can
be chosen together since all shared variables or incompatible
choices would have joined them. Conversely the components
specify the incoming family, all Wick edges, flags, large
coordinates and deviations uniquely. Unselected factors
give one and unused good Gaussians and orbit Haar integrate
to one. Integrate each component with its union support,
recording the flags as its new $H$ and reserve §2 omissions
as its $D$. The remaining output face cutoffs and undeleted
positive pieces are exactly those of reentry (1).
Include one smooth extension for each needed unflagged
argument of that component as in reserve §2. It cannot
be omitted by a disjoint component. Thus all local terms
are functions on their own full compact domains. This
proves the algebraic assertion on finite truncations.
Convergence and derivatives follow next.

## 3. Uniform majorants

We give the numerical selections by upper-bound tests. In
particular all thresholds can be fixed **before** sending
the period or $\beta$ to infinity. Take $s_0\le1$ and
$C_0\ge1$ common to both incoming scalar and matrix
expansions, their absolute sums through $k+1$ without
derivative weights at exponent $s_0$, and finite frame
multiplication. These numbers or $1/s_0$ have polynomial
bounds in $1+J_0$ by §1 and reentry §4, decreasing $s_0$
as needed. Projection from old supports to the enlarged
ones of §2 costs a size factor $D_0$ and at most $D_0$
old root choices at a new root. Use 81 times the size of
a four-dimensional lattice ball of radius twice the sum
of all finite enlargement ranges plus ten, increasing it
to cover any included local lists. A support needing
$T_0$ sites has diameter at most $T_0$. All these numbers
are polynomially bounded. For $s_{\rm test}D_0\le s_0/4$
the rooted total for (3) is at most
$4096D_0 C_0(r'/r+r^{-2})$, using termwise norms before
substitution. Positive gauge derivatives after substitution
are accounted for at the end of this section.

Use $\zeta=\min(1/4,d'\delta/(2M_0),d'/4)$ of reserve (4).
Choose an integer $P_*$ at least $10^6(k+3)!$ and $J_0+1$
dominating the following unscaled bounds for both steps.
It can be increased by using any proved upper bounds.

1. Include $1/s_0,4096D_0 C_0,D_0$, the finite counts and
   coefficient bounds of reserve §§1–3 through $k+3$,
   $\zeta^{-1},B+B^3/\epsilon,B(1+A)^3+2/\epsilon$ and
   all single cutoff and chart bounds through $k+3$,
   excluding the displayed $\beta,R$ scalings. Include
   the bound on $\sqrt{\beta s_p}/R$ for local incoming
   faces on small supports by the sums of the rows of
   $T,T^2 L$ and four-link telescoping. Include finite
   bounds for left velocities through $k+1$ of the
   substitution after removing powers of $1+R+\max|\phi|$
   and using the scaled derivatives below.
2. Include the number of hard vectors, finite gauge
   terms, projected sites and new omissions in the
   mandatory neighbourhood of **one** flag, large vector
   or incoming deletion, and the number of such neighbourhoods
   seeing any root. Include the sums of logarithms of
   scalar sup bounds there using at least one per ratio,
   and the summed norms of the short scalar and matrix
   terms meeting the neighbourhood before field radii.
   The latter use $C_0$ times the neighbourhood size,
   with the factor $4096$ allowed. They require no
   enumeration of all short words in a size estimate.
3. Include the rooted bounds through $k+1$ needed for
   Taylor comparison of the two paired evaluations in
   (2), using $C_0$, enlargement and ordered chain
   rules. For products of these fixed preliminary bounds
   used as single constants one may take their product
   after replacing each by one plus its modulus.
   None uses a field radius, tag radius, $R$ or the
   succeeding derivative radius.

All these tests admit polynomial bounds in $1+J_0$.
Set $P=P_*$. The following estimates specify how much
slack is needed. Require $p_R\ge1/2$, $3R/\sqrt\beta<
\theta/2$, $M_0\eta\le\epsilon$ and
$P^2(R^3/\sqrt\beta+\eta^2R^2)\le1$, with $\eta$
of reserve §3. Require the chart and Taylor neighbourhoods
there and the small-support incoming face bound below
the region of constant permanent cutoff. In the second
integration require $R_{\rm in}\ge2P R$ for the inherited
$q_p$ threshold. Then on every optional incoming face
that cutoff is identically one locally.

For $m_H,m_L,m_D$ flags, large vectors and incoming
positive deletions in a component let $m_B=m_H+m_L+m_D$.
The mandatory part in coefficient norms including a new
deletion price $\Delta'$ costs at most
\[
 \exp\left\{-\frac{R^2}{4P}(m_H+m_L)+P R^2m_D+
       P^3(1+(r')^2)m_B+P\Delta' m_H\right\}.                      \tag{4}
\]
Indeed reserve (4) gives
$-\zeta(\|\phi\|^2+Z^2)+P R^2 m_D+m_B$.
Reserve $\zeta/4$ for the two large-set tests and $\zeta/4$
for differentiated moments. Integrate the rest at cost
at most $2(2/\zeta)^4$ per eight-vector including the
good-probability divisor. At most $P m_B$ such vectors
are required. Short scalar and quadratic exponentials
are bounded together by exponentiating the **summed**
norms times $1+(r')^2$. Haar and other smooth ratios
cost the finite bounds above. All fit the third term of
(4). An incoming support with no deletion requires
no such integration by itself.

For optional factors use $s_{\rm test} P\le1/4$ and
the finite support bounds, increasing $P$ to cover
the size of any one optional finite gauge factor.
At gauge radius $1/\sqrt\beta$ a bound for the rooted
sum of short deviations on small supports is
\[
 P^{20(k+3)^2}(1+r')^2(1+R)^{(k+3)^2}(\beta^{-1/2}+\eta) .         \tag{5}
\]
To check this, the local piece exponent is
$-\mathcal R_\gamma+Q_\gamma(y+u,f)$, with three small
factors in the Taylor remainder of reentry §3. Each
factor including scaled derivatives through $k$ costs
$C(1+R)/\sqrt\beta$ times the finite coefficient bounds
since $f$ has bounded positive scaled derivatives, and
$v$ has the explicit divisor $\sqrt\beta$. The prefactor
is $\beta$. For (4) of reentry use four small factors.
Haar ratios and the first smooth convolution require
one small factor. Residual linear and ordered quadratic
entries cost $C(1+R)^2\eta$ in summed scaled norms.
For (2) integrate the derivative between $\exp(t v)R(V)$
and $R(V)$, $0\le t\le1$. One factor is the displacement
or its scaled derivative and at most $k+1$ derivatives
of the old term occur. Their positions are summed in
the old norm. No derivative of the compensator occurs
on these small supports. Each differentiated factor
uses at most $k+3$ local insertions with size bounds
covered by $P$, the ordered placements and factorials
by $P^{10(k+3)}$ per factor. Apply
$\|e^D-1\|\le e\|D\|$ at size below one, ensured by
§4. This gives (5). For long terms the same exponential
bound with the original unscaled log majorant and
support tail gives $eP(1+r')^2 e^{-s_0T_0/2}$. This
last bound applies also when the actual fields are large.

Here are details for the positive derivatives on a
component. Let $n_0'$ be the sum of enlarged support
sizes before joining. Put $\rho_0/\sqrt\beta$ for the
incoming derivative radius, with $\rho_0=1$ on bare
tags. For all terms include incoming norms with their
own derivatives in their prices. For a single positive
chain derivative use the product rule for $T,y,u$.
Left velocities of each incoming link through order $k$
in units of the incoming radius cost at most
\[
 P^{4(k+3)}(1+\rho_0^{-1})(1+R+Z+t_\phi)^{k+1},
\]
where $t_\phi$ is the largest norm on the mandatory
union or zero if empty. In fact real derivatives of an
exponential of an anti-Hermitian matrix are integrals
of ordered products of unitaries and inserted directions.
The link velocity uses also its unitary inverse. A
positive scaled derivative retains the $1/\sqrt\beta$
factor from (1) or from the coarse derivative. In
$\beta R_\gamma$ and the scaled chord terms two small
factors, possibly differentiated, are bounded by
$P^{4(k+3)}(1+R+Z+t_\phi)/\sqrt\beta$ each. Here $Z$
allows a flagged face of arbitrary size. Inherited
transition cutoffs use the scaled squared chord divided
by $R_{\rm in}^2$. Use compact bounds on the bare
collar and hard Haar factors directly, also at zeros.
Derivatives of the mandatory exponentials preserve
their exponential in (4). The derivatives of short
log factors can be summed before choosing each location.

At most $k$ positive-order factors are needed. Their
positions among elementary terms cost at most
$(1+P n_0')^k$ apart from the summed log bounds.
Use the incoming ordered derivative sums before the
chain rule on each Wick entry, long term or label.
This avoids any division by its value. The product
majorants before the final integration thus require
at most the additional multiplier
\[
 [2P(1+n_0')(1+R+R_{\rm in}+r'+\rho_0^{-1})
          (1+Z+t_\phi)]^{100(k+3)^4}.
\]
Indeed each of at most $k$ chain factors has at most
$k+2$ local derivatives or entries, and all ordered
Leibniz and partition counts are bounded by powers
of $(k+3)!$. The finite support extensions at unflagged
faces have the same bound. Use the reserved Gaussian
with $\sup_{x\ge0}(1+\sqrt2 x)^l e^{-\zeta x^2/4}
\le(2+4\sqrt{l/\zeta})^l$. Set
\[
 L_*=10^4(k+3)^6,\quad
 B_*=[2P(1+R+R_{\rm in}+r'+\rho_0^{-1})]^{L_*},
 \quad \rho'_0=[B_* e^u(1+L_*/u)^{L_*}]^{-1}.                    \tag{6}
\]
Use $R_{\rm in}=0$ at the first step. The integrated
positive derivative cost at $1/\sqrt\beta$ is at most
$B_*(1+n_0')^{L_*}$ times the product majorant. At
$\rho'_0/\sqrt\beta$ each positive order gains at least
$\rho'_0$, leaving a cost $e^{u n_0'}$. Including order
zero use twice each primitive weight and one further
support exponent $u$. These are bounds on the sum
of coefficient suprema with a single radius for all
odd degrees.

## 4. Choices and two strict bounds

Use the same unscaled preliminary $P=P_*$ in both steps.
Take the incoming field radius $P^{128}$ in the first
step and all original tags at $h=P^{-240}$. The outputs
use the following values. $M$ is reentry §3.
\[
\begin{array}{c|cccccc}
 \text{width}&d_{\rm out}&R&r'&s_{\rm out}&u&\Delta'\\\hline
 3&1/(120M)&P^{100}&P^{60}&P^{-4}&P^{-30}&P^{24}\\
 9&1/(2400M^2)&P^8&2&P^{-8}&P^{-12}&0
\end{array}
\]
Use (6) in succession, taking the first actual $\rho'_0$
as the second $\rho_0$. The $u$ here is the summation
allowance, unrelated to the hard vector of reserve (1).
Require $s_{\rm test}=s_{\rm out}+3u$ with
$s_{\rm test}D_0\le s_0/4$, $s_{\rm test}P\le1/4$ and
$s_{\rm test}D_0<P^{-4}$ in the second application.
Increase $J_0$ with a polynomial preliminary bound $P$
as in §3 until these inequalities and
\[
 P^{1000(k+4)^2}(e^{-J_0}+\eta_1+\eta_2)\le P^{-300}
\]
hold. The test terminates by reserve §1 with two fixed
geometric rates. Then fix this choice and require
$P^{1000(k+4)^2}/\sqrt\beta\le P^{-300}$, together with
the finite threshold, period and chart tests above.
They hold on the whole tail. In particular the bound
$P^{100}\ge2P\cdot P^8$ permits every optional inherited
face test in the second calculation.

At the test exponent the 32 independent bare tags give
at most $64 e P^{-111}$ after projection. Equation (3)
costs $P(P^{-68}+P^{-256})$ in the first calculation
and $P(2P^{-60}+P^{-120})$ in the second. Short and
long deviations together cost at most $P^{-100}$ by
(5) and $s_0T_0/2\ge J_0+1$. For each large vector or
flag the exponent in (4) is at most $-P^{199}/8$ at
width three and $-P^{15}/8$ at width nine. Indeed the
positive costs are bounded by $P^3(1+P^{120})+P^{25}$
and $P^3(1+4)$ respectively. Their root and support
prices cost at most $2eP$ combined. There are no incoming
deletions on the first application. In the second their
price per omitted positive term is
\[
                    P^{17}+5P^3<P^{24}.                            \tag{7}
\]
Thus the incoming component norm proved in the first
application costs at most $P^{-29}/4$ on the second,
including the projection factor. This is where an
unweighted bound on the first interaction would fail.

At either input one may also multiply by independent
tagged factors $\exp(\sum B_X)$ with even combined
parity and
$\sup_x\sum_{X\ni x} e^{s_{\rm test}D_0|X|}
\|B_X\|_{r,h,\rho_g}\le P^{-110}$, counting the new
tag radii in this norm. Their deviations add at most
$2P^{-109}$ after projection. These factors can overlap
the incoming supports. Repeated field slots vanish
before pairing, and the other choices use exactly (3).
For example at the intermediate step the 32 new tags
per site cost at most $32eP^{-180}$ in the input test.
Ordinary scalar tags can use the absolute power series
norm. This does not change any omission decision.

After the derivative factor two and the exponent loss
$u$ of §3, the rooted primitive sum at $s_{\rm out}+2u$
is below $u/4$ in each case. In a positive tree bound
root at one primitive containing the specified site.
If the summed child weights are bounded at each root
by $u$, the unordered collection of children costs
at most $\exp(u|X|)$ at a parent $X$ by the exponential
series, allowing repetitions in the upper bound.
Counting a spanning tree for every joined set and
iterating from zero gives
\[
 \boxed{\sup_x\sum_{X\ni x}
 e^{(s_{\rm out}+u)|X|+\Delta'|D(X)|}
 \|z_X\|_{r',P^{-240},\rho'_0/\sqrt\beta}\le u/4 .}                  \tag{8}
\]
The first instance of (8) supplies precisely the second
input used above. The integrated bounds permit termwise
summation and differentiation on every finite torus,
since the sum over disjoint components is bounded by
the exponential of the total norm there. The bound in
(8) itself has no volume loss. It includes each interaction
on each whole local compact tuple. The second integral
uses the first coefficients and lists directly. Fubini
in block §2 identifies the result with the exact ninefold
physical marginal. The thresholds and positive reserves
have changed. In particular (7) does not give a third
application.

## 5. Actual parameters and the retained complement

Where every outgoing chord is below $R/\sqrt\beta$, all
$q'_P$ and any output permanent caps equal one. Terms
with a flag vanish and no other terms have omissions.
Use the logarithm argument of compact §5 at exponent
$s_{\rm out}$ on (8). The connected interaction has norm
at most $u$ by the second rooted tree bound. Restoring
(1), reentry (6), the permanent term and **all** of (2)
of reserve gives the actual logarithm there. For the
real scalar body, exponentiation and continuity from
zero activity give positivity. No logarithm of the
physical marginal is used on the complement.

For an explicit norm input to extraction §3 take $s$
the smaller of $s_{\rm out}$ and the regular families'
support exponents, and $\rho$ the smaller of their
radii, $\rho'_0/\sqrt\beta$ and one. Use the fixed
orthonormal HS frame including the normalized probe
generator in extraction. If using ordered derivatives,
Taylor along coordinate exponentials costs at most their
ordered norm by symmetrization. Set
\[
 \epsilon=e^s|v'_0|+\|W'\|_{s,\rho}
     +2048\|A_{\rm out}\|_{s,\rho}
     +\beta\left(d_{\rm out}\sum_{P}^{\rm root}
       \|s'_P\|_{s,\rho}+\sum_{\alpha}^{\rm root}
       \|R'_\alpha\|_{s,\rho}\right)+u .
\]
The two rooted sums here mean the maximum over a site
of incident weighted sums, once per term, computed with
the displayed finite positive lists. The kinetic price
includes $32^2$ entries, the factor half and radius two
squared. These are bounds from the input constants above
and compact finite words. At zero tags read the 68 tests
of extraction §2 at identity and retain the corresponding
representatives and their exact difference with this
logarithm. Thus $|v_{\rm meas}|\le\epsilon$,
$|m_G|\le2\epsilon$, $|z_{G\mu}|\le2\epsilon/s$ and
$\sum|c_{pq}|\le64\epsilon(313(2/\rho)^2+
21(2/\rho)^4)$, with complementary norm at most
$\epsilon+10^7e^{16s+128\rho}(|v_{\rm meas}|+
\sum|m_G|+\sum|z_{G\mu}|+\sum|c_{pq}|)$.
Powers of $h_{\rm field}/2$ control degrees at least
three as there. The input to integration uses the exact
recombined families. In particular the readings are not
substituted for a kinetic reference on arbitrary arrays.
Off the identity region the full presentation (1) of
reentry with (8) is retained.

Every gauge operation in this proof was a Haar change
of variables, a finite partition or a compensated
factorization. At either scale all coefficient identities
of block §§1–3 therefore hold, with the index insertion,
every contact between the two noises and every tag in
its original order. A gauge-dependent contact factor
is inserted before the fibre integral. In particular no
rotation is imposed on a separately averaged Gaussian.
See [the marginal estimates](pins.md) for the square
sum on physical profiles, the translated equation
argument and the distinction between two normalizations.
