# Fixed-ratio lower fields on the first integration

OpenAI Codex, 2027-01-01. The first integration in
[common §1](common.md) already has the six plus twenty-four
columns of [columns](columns.md). Here we extend its
separated fields through $9/2$, including the four additional
cubic components. We give the fixed-order estimates needed
for [the comparison at two normalizations](../../research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md).
No interaction parameters are matched a second time.

## 1. Two successive weights of each parity

Take the enlarged space of short §1, with profile derivatives
in units $a_s$, $r=0$. Put $w_0=3,7/2$ respectively and
$\bar w=w_0+1$. Use the same compact basis stencils at birth
as for the second integration, with the weights $t_s,h$
of the first. In particular the initial lowest odd stencils
are precisely the clover times $X$ and the pair convention
is that of columns §3 after undoing its signed change of
basis. At the next weight the even types are $F^2$ and
$\psi\partial\psi$, and the odd types are $(\partial F)\psi$,
$F\partial\psi$, $f\psi^3$ and $d\psi^3$. At weight $4$
there are $21+64$ coordinates. At $9/2$ they give
$80+96+20+4$. One can and will choose identical unweighted
raw stencils in the two integrations. The sign counting of
jets §2 makes the readings of a derivative stencil zero
one weight lower. At equality an extra link derivative
cannot appear in these types, since another curvature
raises weight by two. Use one fixed right inverse on the
linear Bianchi space. Thus no combination across types
depending on the integration is needed.

For marked coefficients only, take third moments and
directions growing with the third power in columns §2.
Keep six derivatives. Choose the output cover exponents
needed for jets (1), jetmaps and the single-cell estimates
before choosing $L=L_1$. The resulting single-child map
obeys jets (1) through $\bar w$, with the first bound also
at $\bar w+1$. To check the differences from that proof:

* Changing the direction anchor costs at most
  $(1+\mathrm{diam})^{21}$ using all directions and
  the slot moment. On a connected support with cover $n$,
  the extra power at an unmarked factor is at most
  $C(1+n)(1+b)$ for each of its six derivatives and for
  the slot moment. The conversion to hits in columns §2
  still costs a fixed polynomial after using spare
  cover. These factors in every nonprincipal term are
  covered by the same delay since they multiply
  $g$, an attached tail or a seed. In a principal
  contribution the only changing coefficient is the mark,
  in the stronger norm. The pure extension errors cost
  $C_{L,h}(1+b)^C(t+1/S_y)$ as before.
* The regular curved open-end error in bands §3 with a
  third moment costs at most $C\delta L^{180+9}$ by
  spending half of the rate $cL^{-3}$ in fine units.
  With $\delta\le c_1L^{-200}$ this fits $CL^{-11}$.
  The contracted pair price can still be taken below
  $L^{-8}$ by the choice of $h$. On the flat ends four
  boxes give the alias bound of orders §2 with exponent
  $-4$ per coordinate. Three differences are summable
  since $-4+3-1=-2$ on a largest coordinate. Thus the
  moment argument gives $CL^{-3/2-l}$ up to $l=3$.
  The gauge row has six averages and hence the three
  differences in jets §3. The nonprincipal derivatives
  needed on reading tests (degree at most two) vanish.
* Expand the lifted potential through degree two in fine
  coordinates. The remainder is $CL^{-4}$ in the
  cubic direction norm. Six normalized derivatives give
  an integral remainder $CL^{-6}$. After killing gradients
  as in jets §3 a scalar requires two curls, so with a
  remainder costs at most $CL^{-6}$. A single slot needs
  a colour partner, giving $CL^{-4-3/2}$ for the gauge
  remainder. In the slot variables expand to order two
  with the third-difference remainder. With one slot
  this also needs a curl and with two it costs $CL^{-6}$.
  On three slots the flat constant test is allowed,
  and its first difference costs $CL^{-11/2}$. Four
  slots already cost $CL^{-6}$. The exact leading
  coefficients are those of jets (1), since a
  derivative on an amplitude in place of the plane
  wave gives a lower reading. These arguments require
  no third moment of the unmarked input repeatedly
  transported with the linear marked rate.

Use jetmaps §2 for both weights, always retaining lower
readings on a first derivative. Choose $L$ large so that
the fixed products of pre-ratio bounds in the linear
estimates cost $\le L^{1/1000}$. The ordered inverse
on raw sums satisfies
\[
 \|\mathcal L_{s,i}\|\le C M_{i,s}^{\bar w-4+1/100},
 \qquad \|\Delta\mathcal L_{s,i}\|\le
     C M_{i,s}^{\bar w-4+1/100}M_{s,t-1}^{-1/20}                   \tag{1}
\]
on comparing starts at $N$ and $t$ for $s<t$.
Indeed the normalized triangular inverse in jetmaps (4)
costs at most four since $h$ is fixed and $t_s/t_{s+1}$
is between one and two. The forward factored matrix
has bounded norm too. The extra factors and the geometric
telescope of jetmaps §3 fit the displayed exponent.
On $V_{w_0}$ alone the exponent uses $w_0$.

## 2. Separated compactness and rank

The present application only needs separated products of
these labels, with arbitrary fixed finite list sizes.
Define their singletons by extension §1, subtracting all
extracted singleton scalars. Center by the actual expectation
when comparing. Use all spin seams. Here are the details
of specializing the bounds with the fixed losses of (1).

A singleton at any start has per-root norm $\le C m_s^{.51}$
on fixed smooth tests, $m_s=M_{0,s}$. At a separated
join all evaluated diagonal lifts vanish. Use the full
downward multilinear recursion, paying the fixed powers
from hit conversion as in extension §2. Across $k$
separated groups the cover at large $s$ has size at
least $c(k-1)m_s^{19/20}$. The exponential remaining
after two units of cover pays every fixed polynomial
in $m_s$ and every one-step ratio. This proves extension
§4 and its start difference by downward induction with
a factor $M_{s,t-1}^{-1/20}$, using (1) on singletons.
There are only finitely many other steps for each list
and separation. Thus at fixed side the marked density
at any fixed stop has the uniform bound and compactness
of jetlimits §1 by vacuum (5). Adjunction of the held
levels uses exactly the first integration. For the
positive half comparison run the same marked recursion
at the common start $t$ of comparison with a fixed
separation between all individual supports within each
word. The changed unmarked output at a step below $t$
costs $C_t2^{-(N-t)}$ after scalar removal by comparison.
The same estimate passes through each of these finitely
many marked operations by their absolute sums and
inverse differences on bounded matrices. All fields
at $t$ are polynomials in the centered slots on a fixed
stencil with masks, so for $t$ large they are inside
the permitted margins of halves. Taking $N$ and then
$t$ gives the positive Gram bound, with the spin reversal
of planes. For the volume estimate of jetlimits §§2–3
use radius exponent $\kappa_*=2$ on the singletons,
which absorbs $.51$ and a local polynomial loss.
Cross-cell terms pay $M_{l_0,s+1}^{2km}$ for $m$ cells
of at most $k$ labels by the same separation exponential.
Scalars inside a cell are bounded by the preceding
separated recursion after singleton subtraction. The
estimate on one cell and the diagonal selection therefore
hold for every such list. This gives a first functional
$\omega_1$ on separated tests on the common sequence.

For rank it suffices to compare one label and its reflection
at a grid plane in this functional. Use the calculation of
short §§1–3 and wick with $L,h$ constant, $K=\lceil
(1+\log\log y_q)^5\rceil$ and $T=q+2K$, on the first
integration. For precision:

1. Above $q$ the singleton growth in (1) is at most
   $M_{q,s}^{.51}$, which fits $c_w=1$ for odd top
   and $c_w=1/2$ for even top (even growth $\le .01$).
   Below $q$ the total norm per mark costs
   $CL^{-3}\le L^{-2.95}$ without the child count.
   Thus the bounds of short (1), including the gain
   $M_{s,q}^{-2.9}$, apply. The within-cell scalar
   and repetition estimate uses $2.8<2.9$ as there.
2. The fixed-order version of wick (1) follows directly
   from the alias identity of bands, with the four-box
   filter. The projected covariance $M_s^0-\Pi_s$,
   both transported ends and their derivatives used
   there have uniform fixed-width analytic bounds away
   from the subtracted principal pole. The principal
   amplitude is one with zero linear correction by
   evenness, so the two limiting kernels of wick (2)
   are unchanged. At these orders the largest slot
   polynomial degree is one, and the largest potential
   degree is two. For products in the finite window
   the bound (4) of wick uses only the prescribed
   six external link derivatives, since products are
   differentiated in total and the lifted open forms
   are polynomials of bounded degree. The remaining
   fixed powers of the patch radius in this window
   cost $P_q^{CK}L^{CK}$. Times $t_q+e^{-c_L b_{q-K}}$
   this is $o(\epsilon_q^3)$ in the notation of short.
   The heat comparison is absent in this flat evaluation.
3. At three or fewer constituents a Wick subtraction
   leaves a scalar or a linear colour invariant. Only
   the former occurs and is extracted. The normalization
   (5) of wick is therefore the diagonal $\kappa_q$
   up to $O(\epsilon_q^2)$. The zero-reading gain
   $C/L\le L^{-.99}$ and the loss $.01$ in (1)
   leave more than $.9$ in the return estimate there.
   The separation and below-$q$ sums then give (6)
   of wick on the two separated tests. Centering
   changes the estimate by $O(P_q^C M_{0,q}^{-14/5})$
   by the singleton case of short (2).

Let $\mathcal H_i^0$ denote the space of vectors whose
centered one-field states vanish on every positive
half test for integration $i=1,2$. By this comparison,
freejets §1 and the compact Grassmannian argument of
short_rank §1, $\dim\mathcal H_1^0\le\dim\mathcal N^0$.
Only tests in one open half ball are needed there,
since every plane wave product pairs nontrivially with
some test in that ball. For the second integration
the same argument, together with nulls §3, gives
$\mathcal H_2^0=\mathcal N$. Both restrictions to
$V_{w_0}$ have zero kernel by the corresponding
lowest-weight comparison. In the even space of
dimension 115 there are 40 free nulls including
24 profile relations. In the odd space of dimension
320 there are 136 including 96 profile relations.

## 3. A direction on the first integral

Apply (1) to the five entries of supercurrent (3) for
charge $-1$. The ratio is fixed. The sum bounding
$|w-c|$ in nulls §1 is now $C\sum_{i\ge1}(C/L)^i$,
which we take below $1/100$ by the original choice of
$L$. The endpoint Taylor errors vanish with $N$.
Thus the $x_3$ cancellation still gives $|p|\ge1/2$.
The forward current image has norm at least
$c m_N^{1/2-1/100}$. After division by $a_N$ times
this norm, the zero-reading remainder has arrays at
most $C m_s^{.52} M_{s,N}^{-.96}$ by the geometric
sum in nulls (2) with fixed loss $.01$ for each
product. For separated tests the singleton and joined
estimates of §2 then give $O_d(a_N^{1/20})$ as in
nulls (6). The exact rows have (5) there since the
microscopic integral and all its slots are the same.
The profile error after summation by parts costs
$O_d(a_N^{2-.02})$. Extract the direction at both
limits as in supercurrent §3. It is conserved on
separated first fields, and nonzero by §2. This
construction needs no convergence of a single unmixed
bare coefficient at fixed ratio.
