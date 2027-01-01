# Invertible short-distance coordinates modulo the physical field equations

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the actual four-AP limits in
[Zero selection §3](zero-selection.md), with the columns and
products of [Fixed period](fixed-period.md). We establish the
coordinate input for [Rotation detectors §4](rotation-detectors.md).
This is a statement about the vector spaces of separated fields.
The differential of the interacting theory does not enter
their dimension count.

## 1. Two spaces at each fixed weight

Keep the full finite set $\mathcal V_b$ through weight $b$,
including the independent slots $(w,\gamma)$ of a polynomial
on a profile derivative, $w+|\gamma|\le b$. Center every
singleton by its physical mean. Use one common reference
for any finite interval of weights, transporting the initial
coordinates of a lower weight to it by the ordered lift of
Fixed period §2. Equivalently use the intrinsic family of
lower fields and all of their profile derivatives. Indeed
the diagonal lifts on a profile derivative are the chain
rule on the underlying lower column. Their equations on
the smaller list are the same when that list is included
in a larger one. The higher readings of the lower column
are retained in the triangular matrix, as in
[Columns §§3–4](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
In particular the coordinate change respects total weight
and the signed rotation group. Denote the kernel of all
separated tests of centered fields by $\mathcal N_b$.
It uses every compact profile and every exterior separated
word. Include all finite choices of the latter, with
arbitrary fixed weights. Add the unit separately to the
quotient, obtaining $\mathcal F_b$.

Map the free list to Wick jets by putting
$(-\partial)^\gamma$ on the polynomial and imposing the
linear field equations. Write $\mathcal N_b^0$ for the
kernel and $E_b$ for the resulting free jet space with
the unit adjoined. These are the spaces of
[Field equations §1](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
We show
\[
     \dim\mathcal N_b=\dim\mathcal N_b^0,\qquad
            I_q:E_b\longrightarrow\mathcal F_b
                           \text{ is an isomorphism}               \tag{1}
\]
for all sufficiently late interior levels $q$ depending
on $b$. These maps are defined below. On profiles
$f((x-z)/a_q)$ all separated correlations in the $I_q$
coordinates converge to the free ones in the rescaled
variables. The maps intertwine inversion and preserve
the filtration. There is no assertion of a bounded
condition number in a fixed unscaled basis as $q$ increases.



## 2. Separated arrays at a moving scale

We give details on the actual inputs of
[Short §§2–6](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
and its [review supplement](../overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Set $\lambda=1+\log\log x_q$, $P_q=e^{\lambda^3}$,
$K=\lceil\lambda^5\rceil$ and $t=q+2K$, keeping
$[q-4K,q+4K]$ in a constant part of the increasing
schedule. The notation $t_s$ for a link unit is
independent of the index $t$. All estimates below are
for a fixed list length and weight. Stage delays can
include the finitely many constants at each eligible
index as in [Same vacuum §4](same-vacuum.md).
Use unit bounded shape families with scaled separations
at least $c>0$. For level-$q$ columns on such profiles
take the derivatives in mesh units $a_q$ with the
corresponding change of coordinates from $b_q^2a_q$.
At a fixed order this change and its inverse cost $P_q^C$.

At $s\ge q$ a single array has rooted bound
$P_q^C M_{q,s}^{c_b}$ with $c_b=(b-4)_++1/2$.
This is the lift bound of Fixed period §2 with the
scaled profiles. For two or more labels the forced
part uses a cover of at least $c' M_{q,s}^{19/20}/b_q$
since the support of the entire read includes the
descendants of both labels. For the fixed list a spare
exponent pays arbitrarily many powers of $M_{q,s}$,
at cost $P_q^C$. The homogeneous propagation including
the child sum costs at most $L^{101/100}$ per step
by the weight-three bound of [Physical step §6](physical-step.md).
Consequently the joint array and each new joint number
have bound $P_q^C M_{q,s}^{-7}$. To see the induction
take enough spare powers in the forcing to leave
$M_{q,s}^{-8}$ after multiplying the proper-subset
bounds and the scale polynomial, then sum the geometric
series to the fine end. There is no joint starting
counterterm. The support count at cover $n$ is at most
$C(M_{q,s}+(1+n)b_s)^4$, so the joint numbers sum.
At $s<q$ use total norms, summing before return. The
one-child bound $L^{-29/10}/2$ together with the two
proper-subset factors at every join gives
$P_q^C M_{s,q}^{-29/10}$ also for a singleton. These
estimates use the actual packing terms before scalar
erasure. A change from the physical to the retained
start at $t$ has the gain $M_{s,t-1}^{-1/20}$ below
$t$, by the lift telescope and one differenced factor
per join as in Fixed period §§2–4. The separate estimates
at $t$ and above suffice at the top. Summing gives
$P_q^C L^{-K/20}$ on joint numbers.

For uniformity in the physical period use the
within-cell exponential subtraction of
[Energy sign §2](energy-sign.md) on the second prescription,
with a fixed large cell and bounded deficit. For this
application subtract singleton numbers as well. Below
$q$ take exponent $14/5$ for the weight per cell in
place of $29/10$. Above $q$ use radius
$r M_{q,s}^{-c_b-1}$ per label, $r=P_q^{-C'}$ times
a small constant. Thus the one-cell weighted costs
are at most $rP_q^C M_{s,q}^{-1/10}$ below $q$ down
to a fixed $l_0$, and $rP_q^C M_{q,s}^{-1/2}$ above.
The radius change per excess cell for the entire
return to the terminal radius is at most a fixed
power of $M_{0,s+1}$, since $m\le2(m-1)$ for $m\ge2$
cells and their list lengths are bounded. Apply
[Volume currents (3)–(6)](volume-currents.md). Restoring
the exponential gives the signed sum of partitions
into nonsingleton emitted numbers up to
$P_q^C M_{0,q}^{-14/5}$. Use the sign of the permutation
into the ordered blocks on the odd variables, also
in the inverse exponential. For centering one may
work first with the unaveraged subtraction and then
subtract the actual mean. The singleton expectation
after the first subtraction already has this error
bound. Scalar translation changes on singleton labels
cancel in centering and every higher local change is
zero for these separated supports.


## 3. The finite change at the moving scale

We specify the change since accepting constant symbols alone
would give the wrong frame from weight six onward. At the
retained start $t$ use the Wick stencils of Short (6)–(7)
on its **regular projected slots**, with field units
$\sqrt{\beta_q}$ on a curvature and the spin units there.
Omit pure numbers. In this auxiliary calculation this
ensures that the first regular contraction is $M-P$,
including inside a single stencil. At actual microscopic
birth the unprojected slots of Physical step §6 remain
unchanged. Project the returned array at $q$ through its
weight onto the columns starting at $t$, obtaining $e_q(v)$
by Short (8). Denote its extension on mesh profile derivatives
by $E_q$. The following bounds are used on this trajectory:
\[
  |E_q|+|E_q^{-1}|\le P_q^C,\qquad
  \big|\omega(\text{separated rescaled list})
              -\langle\text{corresponding Wick list}\rangle_0\big|
                    \le C e^{-\lambda^4}.                         \tag{2}
\]
The constants allow bounded shapes of fixed sufficient
smoothness at fixed scaled separation. For the list use
the physical level-$q$ columns with coordinates $E_q$.
All limits are on the increasing prescription. The
following details identify the step and precision required
to use the short-distance calculation.
**Step in the window.** Keep a polynomial on the
linear curl and spin slots and its covariantized form
at each root, as in Short §4. For each subset $J$ use
degree budget $\sum_{i\in J}\lfloor 2w_i/3\rfloor$,
including for every product in a connected coefficient.
Joining adds the budgets and each pairing removes two
letters. Thus the finite paths needed for coefficients
and derivatives are covered by the fixed order chosen
for this list. A term with a previously incurred error
uses [Physical step (2)](physical-step.md) directly.
For the comparison term with no previous error:

* A further unmarked occurrence after taking the
  background exponential costs a scale polynomial times
  $x_q^{-1/2}$ by Physical step §§3–4,6. Terms reading
  a seed or a changed selector use the corresponding
  gain before cancellation. The corrected guards enlarge
  the read at that term, charged there by the spare
  exponent. Dropping a local fine constraint on an
  otherwise flat term uses the union of actual reads,
  with the physical marginal identity of Physical step
  §2. The cost per fixed union from removing an interior
  cutoff is at most $P_q^C e^{-c_j S_q^2/(1+b_q)^C}$.
* With only the marked vertices left, take the joint
  polynomial coefficient on the common conditional law.
  Expanding its logarithm gives the connected contractions.
  Retain both the linear conditional mean of a curl and
  its noise. The two parts of the same Gaussian law are
  identified in Same vacuum §3. The covariance on the
  selected coordinates is the restriction **after** the
  crossing rows have been included by
  [Window floor §§3–4](window-floor.md). The change to
  the flat predictor and covariance, including fixed
  derivatives, costs $P_q^C t_q$ as in Fixed period §4.
  For higher products telescope one factor at a time.
  After the linear term each curvature error has two
  small link arguments before the $\sqrt{\beta_q}$
  conversion, counting a normalized variation as such
  an argument. Higher differentiated errors use the
  same powers by [Rooted germs §§3–7](rooted-germs.md)
  and the differentiated local inverse of
  [Remote response §§3–4](remote-response.md).
  Wick moments of the fixed degree times these errors
  cost a scale polynomial. The spin contractions use
  the projected ends of Fixed period §4. A change
  from $\beta_{s+1}$ to $\beta_q$ in the window costs
  $P_q^C/x_q$ by the local update bound.
* Replacing a cut kernel by the full one in a connected
  term pays $C'_j e^{-c'_j b_s}$ on one line, summed by
  convolution on a spanning tree containing the line,
  or by the supremum on a closed return. For the retained
  finite-box coefficients use the same bound on the
  omitted lengths when recovering a coefficient from
  the covariantized form. This includes the terminal
  products in Short (23), as in the supplement §3.
  The Gaussian on the curls on the full slice is
  independent of the auxiliary gauge tree by the
  two-slice identity of Same vacuum §3. Forest dependence
  in a cumulant over the tags therefore has at least
  one error factor if there are two or more blocks.
  Reattaching transports to the resulting polynomial
  costs $P_q^C t_q$ by the same finite path estimate.

This gives the error recurrence of Short (22). Over
the $3K$ steps the bound on a contribution with an
error, in the finite polynomial norms there, is
\[
       P_q^{C K} L^{C K}
                     (t_q+e^{-c'_j\min_{[q-K,t]}b_s})
                                   =o(e^{-4\lambda^4}).            \tag{3}
\]
Indeed a term has a bounded number of branches, at most
the fixed number of input labels, with only that many
minus one joins. The growth of the right side before
the parenthesis has log of order at most $C\lambda^8$
and the delayed rates times $b_s$ dominate $\log x_q$.
The link unit is $x_q^{-1/2}$ times a subpower of
$x_q$. In changing back to physical order use
$(-1)^{o(o-1)/2}$ for a source coefficient with $o$
odd labels, once at each conversion. Scalar blocks
have even $o$, so the cross terms in this exponent
are even and only the odd permutation of the blocks'
contents remains in the moment formula.

**Exact cancellation before applying the column estimate.**
For a single open polynomial in the window let $F'_s$
denote its uncontracted form and $B_s$ the compact
linearized representative of its ideal readings in the
same units. For a field of weight $w$ the normalization
in both is $M_{q,s}^{w-4}$. The leading Taylor calculation
of Physical step §6 gives the diagonal multipliers on
the two types of letters, with position derivatives
contributing their additional inverse ratios. In the
uncontracted composition terms differentiating the
principal multiplier multiply lower moments of the
stencil, which are zero. The nonprincipal aliases
vanish to the fixed Taylor order. The finite reading
difference $d_s=\mathcal P(F'_s-B_s)$ after undoing
the normalization is bounded by (3) with an enlarged
constant, by the length tails and higher curvature terms.
Here $\mathcal P$ includes the covariantization of a
flat form when applied to that form. On the compact
list the linearized reading matrix differs from the
triangular actual matrix by $O(P_q^C(t_s+e^{-c'_jb_s}))$.
Invert it by a Neumann series to get a right inverse
$\mathcal R_s$ in the same form class with norm $P_q^C$.
Thus the complement to propagate is
\[
                    F'_s-B_s-\mathcal R_s d_s .
\]
Its readings vanish exactly. By Fixed period (1) its
normalized recurrence multiplier for the open propagation
is $C_j/L$. In fact deleting contracted terms changes
the estimate by at most $C_jL^{-j-2}$ per child as
in Physical step §6. The forcing from the two compact
columns costs $C_j$ in normalized units, plus the
small error (3) times $P_q^C L^C$ from the correction.
This is the recursion of the supplement §4. Its bound
at $q$ is $P_q^C$ without an iteration of an order-one
loss. Within a Wick stencil each contraction lowers
letter count by two. Inverting the full triangular
reading, including the readings of lower columns in
higher weights, preserves this decrease up to (3),
since flat propagation cannot add letters. Hence
on a diagonal weight block one has
\[
         \operatorname{diag}((t_q\sqrt{\beta_q})^n h_q^l)
                         (1+C_q)+O(e^{-2\lambda^4})
\]
with $n$ curvatures, $l$ spinors, $C_q$ strictly
decreasing the number of letters and $|C_q|\le P_q^C$.
The remaining blocks lower the underlying polynomial
weight and preserve the upper cut including profile
derivatives. Finite triangular inversion proves the
first bound of (2). This argument is why the literal
regular-slot subtraction at $t$ matters.
**Numbers.** For the auxiliary raw label remove the
rebuilt column on each step. The zero full reading on
the complement and the child sum give the bound
$P_q^C M_{q,s}^{w-4} M_{s,t}^{-1+1/100}$ on that
complement and its new reading. At $q$ the coordinates
agree by definition. The ordered inverse telescope
of Fixed period §2 therefore bounds the difference
from the column lifted from $q$ by
$P_q^C M_{q,s}^{c_b} M_{s,t}^{-9/10}$. The physical
start comparison of §2 of this note gives exponent
$1/20$ instead. Through $q+K$ use this last gain
on one factor. Above $q+K$ the separation exponential
of §2 beats $L^{-K}$ after summing all roots. Hence
the change in joint numbers costs $P_q^C L^{-K/20}$.
Below $q-K$ their remaining tails cost $P_q^C L^{-29K/10}$.
In the window use (3) and compose the flat conditional
expectations. For curls this is Gaussian conditioning
on the same slice, for the slots it is the projected
contraction composition of Short, Lemma 3, with the
projection restored at the interface. Thus every
retained joint number is the full flat cumulant at
$t$ to these errors, since the uncontracted terminal
remainders at $q-K$ have the same small total bound.

There are no internal lines in the resulting Wick
measurement. At mesh $\epsilon'=a_t/a_q=L^{-2K}$
all lines run over scaled distances at least $c$.
The rescaled kernel error for a pair of letters of
dimensions $d_1,d_2$ is bounded in absolute value
by $C'_j\epsilon' |z|^{-d_1-d_2-1}$ at scaled
displacement $z$, by Short, Lemma 3(d) and the
supplement §5. This estimate is on the tensor,
including at zero components. The mesh sums of the
smooth separated products have error $O(C'_j\epsilon')$.
With the finite graph count the partition formula
of §2 proves (2), since
$P_q^C(M_{0,q}^{-14/5}+L^{-K/20}+e^{-2\lambda^4})
\le e^{-\lambda^4}$ for late $q$.


## 4. Independent equations, including derivatives

Fix one parity and an upper weight $b$ of that parity.
Use the full number $\nu=\dim\mathcal N_b^0$.
We give the lower bound on the physical nullity first.
For the two minimal weights there are no relations.
For higher weights take a homogeneous basis of the
free kernel consisting of equations times polynomials,
summations by parts and profile derivatives of these.
Indeed after moving profile derivatives to the monomial,
the letter equations cut out a linear subspace of the
curvature and spin jets. In a split basis the kernel of
restriction of the symmetric times exterior algebra
is the ideal of the annihilator of this subspace, by
expansion in monomials. The annihilator is spanned by
the prolonged linear gluino and Maxwell equations,
with Bianchi already built into curvature coordinates.
Average the coefficients over color. Nondegeneracy of
the remaining Wick tests follows also from Rotation
detectors §§1–3. Choose $\nu$ independent rows from
this spanning set and keep those rows throughout.

Use the microscopic formulas of Field equations (2)–(5),
with the full force convention of
[Full divergence §1](full-divergence.md). To detail the
contact convention, let $P$ be the polynomial with a
free color index paired with the equation. Normalize
by $h_N^{-l} t_N^{-n}$ for the **full** nominal stencil,
where $l$ counts spin letters and $n$ the number
of curvatures.
The gluino row before conversion of field order is
\[
   2\{(\nabla^\alpha D X)_i P
       -(\nabla^\alpha(1-D)C^{-1})_{ij}\partial_j P\}.              \tag{3}
\]
Include the transport and any force difference in $P$
for the gauge row and sum the appropriate anchors.
With a dot denoting the corresponding Haar derivative,
its expression in the same order is
\[
 \begin{split}
    &\left[E+\frac{g^2}{2}
             (-X^TC\dot D X/2+\operatorname{Tr}\dot D/2)\right]P\\
    &\quad+\frac{g^2}{2}\left[\dot P-(\dot D X)_j\partial_jP
                  +\tfrac12(\dot DC^{-1})_{jm}\partial_j\partial_m P
                       \right].                                   \tag{4}
 \end{split}
\]
Here $\nabla$ acts in lattice units, $D$ is the overlap
kernel, $E$ the force of the complete weight, and the
letter derivatives have the order of Field equations (3).
The differentiated weight is always used before any
division. Equations (3)–(4) result by moving one removal
or the two removals of the Haar variation through $P$
first. The trace is taken before contraction with $P$.
All derivatives falling further to the right encounter
only separated tests. The Haar derivative differentiates
the transports too. In the physical spin convention use
the common phase for the nominal letter count on each
whole equation. Thus deletion of two letters has a
relative minus when written in converted stencils.
The third row type is the identity Full divergence (2)
for the corresponding general polynomial. Multiplying
any row by a lattice difference on its test preserves
these identities. Separated expectation errors of
(3)–(4) are exponentially small at fixed period by the
last argument of Full divergence §3. These operations
all precede the conditional integration.

At the bare scale use profile units $a_N$, with the
single-variable induction in Full divergence §2.
For clarity the following estimates hold for each fixed
upper cut, as in [the corrected rows §§1–3](../actual_corrected_high_products_joint_sources_20261231/higher-Breaking-FieldEq-reference-and-contacts.md).

* On its own degree and weight the first reading of a
  row is the chosen equation, up to $o(1)$, by the symbols
  $2D(p)=\mathrm i\gamma\cdot p+O(|p|^2)$ and the
  divergence of the clover. The latter has the multiplier
  $1+2\kappa_{\rm collar}/\beta_{\rm bare}=1+o(1)$.
  The symmetric differences on a profile have leading
  coefficient one. At the same degree the finite Taylor
  corrections start at higher weight. A further curvature
  costs $O(t_N)$, including on the transports. The spinor
  deletion loses two letters and carries $h_N^{-2}$.
  In (4) the degree-raising term costs at most
  $C g^2 h_N^2/t_N\le C t_N$. A differentiated clover
  can replace a curvature by a constant with
  $g^2 t_N^{-2}\le C S_N^{-2}$ and lowers degree.
  A differentiated transport and the one-slot and
  trace corrections cost $O(g^2/t_N)$. The two-slot
  correction can only lower the degree further.
  Thus ordering by descending letter-plus-curvature
  count and then by increasing weight gives the
  selected independent diagonal blocks, bounded later
  blocks and $o(1)$ earlier errors. The same triangular
  order applies to the raw compact reading inverse.
  Back substitution over finitely many blocks gives a
  uniform lower bound on the smallest singular value
  of the matrix of the $\nu$ initial column coordinates
  $c_i$.
* Let $Q_N$ be one raw row minus its column, and $z_s$
  the coordinates of the readings of $\mathcal T_s Q_{s+1}$.
  Remove the column at each $s$. The full-reading
  complement estimate of Fixed period (1), now summed
  over children, yields
  \[
       |Q_s|+|z_s|\le C_{J_N}\prod_{s<j\le N}
                            C_{J_j} L_j^{-(b-3)} .
  \]
  The associated effective vector is
  $w_i=c_i+\sum_{r\le s<N}\mathcal L_{N,s} z_s$ for
  fixed reference $r$. Each step of the paired product
  costs at most $C_{J_j}^2 L_j^{-1}$, so the difference
  tends to zero as in Full divergence (5), absorbing
  the initial constant in the last ratio. These are
  coordinates of actual rows. We never divide by the
  norm of a redundant relation.
* For a bounded vector in
  $\mathcal N_{d,N}=\mathcal L_{N,r}^{-1}
                            \operatorname{span}(w_1,\ldots,w_\nu)$
  the coefficients on the rows after applying
  $\mathcal L_{N,r}$ cost at most
  $C_\epsilon M_{0,N}^{b-4+\epsilon}$. The remaining
  array for one row after removal of the effective
  column has the complement above and the column
  of $-\sum_{r\le i<s}\mathcal L_{s,i}z_i$ at level
  $s$. Use $M_{i,s}^{b-4+\epsilon}
  M_{i,N}^{-(b-3)+\epsilon}
  =M_{s,N}^{-(b-3)+\epsilon}M_{i,s}^{-1+2\epsilon}$.
  Summing and including the row coefficients gives
  \[
    C_\epsilon M_{0,N}^{b-4+3\epsilon}M_{s,N}^{-(b-3)}
      =C_\epsilon M_{0,s}^{b-4+3\epsilon}M_{s,N}^{-1+3\epsilon}
                                                                    \tag{5}
  \]
  with arbitrarily small fixed $\epsilon>0$. The
  full scalar emitted by an even row must be kept
  separately.

For any fixed word $W$ away from the profile, the centered
pairing of a vector in this subspace is
$O_{d,f,W}(M_{0,N}^{-1/2})$ for unit reference norm.
Indeed subtract the multiple of the identity by taking
the covariance with $W$ and use (3)–(4) also with the
empty exterior. The single emitted number cancels.
For (5) extract $M_{0,N}^{-1+3\epsilon}$ and allow
the remaining fixed power of $M_{0,s}$ at the first
join as in Full divergence §3. All joining estimates
are summable. Terms reaching level zero without
joining have the same bound with fixed-period division.
This proves the stated rate, taking $\epsilon<1/10$.
The $\nu$-planes are in a fixed finite space, so one
can take convergent subsequences first at fixed period
and then on the period list. Rank persists in taking
limits of orthogonal projections. Fixed period §1
and Volume currents §5 pass the vanishing pairings
to the limits. Thus $\dim\mathcal N_b\ge\nu$.


## 5. Upper bound and simultaneous choice of the coordinates

Use the limit matrices at each fixed $q$ as in Fixed
period §2. On positive-weight coordinates let
$B_q=a_r^{-4}\mathcal L_{q,r}^{-1} E_q$ with the unit
conversions of §1, so that the rescaled measurement of
$B_q v$ uses (2). This is a change on the **full** list
before taking either kernel. Each limit point of
$B_q^{-1}\mathcal N_b$ belongs, as a subspace, to
$\mathcal N_b^0$. In fact if $v_q\to v$ from these
spaces, every centered separated measurement of $B_qv_q$
is zero. Test with the rescaled lists of (2) and take
$q$ to infinity. Boundedness of the finitely many
coordinates permits this limit on every list, including
the one-label centering term. All free separated tests
of $v$ vanish. Rotation detectors §1 then gives the
assertion. Thus $\dim\mathcal N_b\le\nu$ and equality
holds by §4. Every accumulation plane is the same,
so the planes converge to $\mathcal N_b^0$.

Take homogeneous sections of the free jet quotient,
including total derivatives as jets. One can choose
them consistently at successive cuts, equivariantly for
the signed rotation group by averaging. The homogeneous
sections are transverse to $B_q^{-1}\mathcal N_b$ for
large $q$. Restrict $B_q$ to them, take the centered
physical classes, and add the unit in the convention of
Rotation detectors §4. This defines $I_q$ of (1).
The mesh derivative rule in $E_q$ and the inclusions
in §1 preserve compatibility on the smaller cuts.
All these operations commute with coordinate inversion.
In particular in choosing a basis for a component
$Y$ of derivative order $p$ one can retain its inversion
eigenvalue including $(-1)^p$. The unit expectation
is one in rescaled coordinates and (2) gives the
remaining assertions of §1.

This proves a count of independent field directions
and constructs coordinates by measurements and ordered
finite lifts. The kernel here consists of centered
fields invisible to **all separated tests**. A class
in this kernel can still have nonzero contacts. In
particular (1) says nothing by itself about the rank
of a supercharge on the quotient or the number of
its cohomology classes.

## 6. Small counts

In weight units $z^{2w}$, for order $p$ take
$4\binom{p+3}3$ odd slots and
$4\binom{p+4}3-\binom{p+5}3$ curvature slots per
color before equations. The second number comes from
an order-$p+1$ potential modulo gradients. After equations
the two numbers become $2(p+1)(p+2)$ and $2(p+1)(p+3)$
by the two polarizations in Field equations §1.
For each slot take one copy of each color weight
$m=-1,0,1$. Its generating factor is $1+u^m z^{2w}$
in odd parity and $(1-u^m z^{2w})^{-1}$ otherwise.
Subtract the coefficient of $u^1$ from that of $u^0$
in the product. This selects the trivial representation
since every positive integer spin contains both weights
once. No quotient by total derivatives is taken.

Exact weight | Before equations | With profile derivatives added | Physical increment of (1)
---|---:|---:|---:
$3$ | 6 | 6 | 6
$7/2$ | 24 | 24 | 24
$4$ | 85 | 109 | 69
$9/2$ | 196 | 292 | 156
$5$ | 460 | 860 | 318
$11/2$ | 960 | 1984 | 636
$6$ | 2065 | 4875 | 1253

The third column uses an independent multi-index on
every lower field, before integration by parts.
At weight five the final count can be seen directly:
$4\cdot24+\binom{12}2$ from two spinors,
$6\cdot16$ from two curvatures and $6\binom52$
from the alternating triple of one curvature and
two spinors. The [finite test](test_np_thin_frame.py)
uses the character calculation through weight fourteen.
