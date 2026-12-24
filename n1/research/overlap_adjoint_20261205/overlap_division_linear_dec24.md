# One power of separation for the current and the quadratic counterterm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [insertions §§1–2](overlap_division_insertions_dec24.md)
through **cacd138b54e6c02dc4d317be5aef741b35ef9d14**,
[local (1)–(3)](overlap_division_local_dec24.md),
blob **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**,
and [inherited §§1–4](overlap_occupied_inherited_dec24.md),
blob **69098102f891afa35f8f070a4ebdbe44ab4218f6**.
We use [November (126.4)–(126.17)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
with the following adjoint calculation. The supporting
column has four box convolutions. The observed ternary
kernel has not been changed.

## 1. Linear claim

At a fine site $o$ differentiate the exact unmarked
step from $s+1$ to $s$ in one marked direction $G$.
Equivalently retain the coefficient of one variable
of square zero. Use the same scalar, wave, gauge
fit and thresholds as on the unmarked step. Write
$T_s G$ for the resulting increment at the parent,
after removing short scalar values, and $u_s(G)$
for that additional extracted scalar, separate from
the unmarked $u_s$. This notation for a linear
functional uses its argument throughout. Keep
the support records of extracted terms. For odd
$G$ take $w=7/2$ and for even $G$ take $w=3$.
Use $P_w$ of insertions §2 on its respective lattice.
Choose compatible spin frames by lifting the two
roots together. A change to another lift includes
the corresponding sign in the odd map.

For every prescribed fixed output exponent $A$
one can represent these arrays linearly so that
$$
 \boxed{\begin{aligned}
 \|T_s G\|_A+|u_s(G)|
   &\le C_A L^{-w}\|G\|,\\
 \|T_s G\|_A+|u_s(G)|
   &\le C_A L^{-w-1}\|G\| &&(P_wG=0),\\
 \|P_w T_s G-L^{-w}H_\tau P_w G\|
   &\le C_A L^{-w-1}\|G\|,\\
 H_\tau&=\begin{cases}
                t'/t,& w=7/2,\\
                1,&w=3 .
              \end{cases}
 \end{aligned}}                                                       \tag{1}
$$
Here and below the scalar bound includes the
sum of its absolute contributions with the
indicated output support weight. The constants
are fixed before $L,h$, then the delay is taken
large enough at fixed $L,h$. The first two
lines use the norm at **one prescribed mark**,
without an $L^4$ preimage count. The last line
also holds for the raw stencils of insertions §2
on the first integration, with their coefficient
norm on the right and the prescribed coordinate
vector as the input reading. The first line
then has the same interpretation. All scalar
extractions are zero in odd parity.

## 2. Reduction to the principal term

The rooting and hit proof of local §2 applies to
one odd mark as follows. Put its source variable
on the left of its slots and keep all other
variables in the indicated order. The full
factor is even and commutes with other full
factors in the exterior polynomial. Evaluating
a matching moves odd variables past the indicated
slots with the exterior sign. The open arguments
are the same arguments as in
[regions §2](overlap_occupied_regions_dec24.md).
A single odd mark has one more or one fewer
creation modulo four. All projection, contraction
and change rules still act on the signed slots
with that charge. There is no new parity factor
in an open one-slot term, since both the source
order and the slot position are preserved.
The estimates of that proof sum absolute values
after forming the elementary tensors. They do
not require an even number of slots separately
on each marked factor. They bound the terms
other than one regular principal occurrence,
including every resulting packing term and
the wave change, by $o_{L,h}(1)\|G\|$.
The notation means a bound tending to zero
as the lower inverse coupling increases at
fixed $L,h$. All such errors in this proof can
be taken below $L^{-10}\|G\|$ after their fixed
multipliers. For a first raw occurrence use
the third list and the flag estimate in
insertions §2. The output has just the usual
two types of projected slots.

For the remaining occurrence use inherited (2).
At fixed $L$ increase $h$ so a contracted pair in
the send estimate has price at most $L^{-8}$
relative to its two letter weights. The outgoing
degree and support charges of inherited (3)
give at most $C_A L^{-9/2}$ on three or more
slots in odd parity and $C_A L^{-6}$ on four
or more in even parity. In detail a matching
with $d$ slots and $q$ pairs uses $d-2q$
open factors $C_A L^{-3/2}$ and $q$ sends
with their partners. The open, send and
accept choices cost at most a constant per
slot, already allowed in the choice of $L,h$.
The leading zero-wave bound on any fully
contracted two-slot term is $C_A L^{-8}$.
The differentiated errors with a lost end
factor tend to zero at fixed $L,h$ as in
inherited §2. On a long input $n^3\ge L$
the spare exponential in the input cover
$n=n_{b(y)}(X)$ gives $C_A L^{-6}$ even
without a slot. Throughout, the long terms
keep their masks and spin paths.

Consider the short terms with zero, one or
two slots. The same reductions as in inherited
§§3–4 use attached lengths through $c_L b$
and a common good ball about the output anchor
of radius $C b$, with $C$ fixed before $L$.
The short input diameter is at most
$(2b(y)+1)m_L$. Its **projected** diameter,
all guarded collars and the short attached
paths fit this ball after increasing the side
threshold as in components. The ball has
bounded cover and is short for large $L$.
For every term moved from a support $X'$ to
the ball $B$ use
$$
        \chi_{X'} f=\chi_B f+(\chi_{X'}-\chi_B) f .
$$
The second term keeps the original test
and reads the failed flags in $B$. Before
any common cancellation it has rough hit
at most $C_{L,h}(1+b)^C\|G\|$ by the local
rooting estimate. Its attachment to the
packing therefore has the compulsory
exponential gain, with the masked summand
bounded on its own good support. This uses
the prescribed sets and the full coverage
condition of [components §5](overlap_occupied_components_dec24.md).
It is the adjustment (126.17). The lengths
above the cut cost
$C_{L,h}(1+b)^C e^{-c'_L b}\|G\|$.
In particular the short **aggregate** may
be estimated on one common regular domain
before taking absolute values there. No
gauge-field derivative falls on an indicator.

## 3. The flat extension and its first difference

On this ball use the common axial frame
at the point being tested, fixed during
differentiation. Transport each input slot
back to the fine root, with its inverse on
the adjacent end as in inherited §3. The
extra paths include their guards throughout.
The transported color tensors at the root
can be evaluated on the fine chart of
November (13.6). Its residual root rotation
and these additional transports in the
anchored frame differ from identity by
$C_L(1+b)^C t$ through six normalized
derivatives. This is an estimate in that
frame. The intrinsic tensor has its original
covariance upon undoing the frame.

Use $K$ here for either flat open kernel
with its indicated conjugation convention.
From [ends (5)–(8)](overlap_occupied_ends_dec24.md),
blob **3c27ff60b3809220492baf75556549295d15ff1b**,
for $\Delta$ one fine difference and $j=0,1$,
$$
 \sum_{\substack{v\\\mathrm{coarse\ sites\ on\ the\ cover}}}
  e^{c|v-\operatorname{parent}(u)|_1}
       \|\Delta^j K(u,v)\|\le C L^{-3/2-j} .                       \tag{2}
$$
Indeed in cell coordinates the factor $L^{-2}$
multiplies the alias bound (7) of ends with
four powers of the box. A difference supplies
$C(1+|l|)/L$ on alias $l$, leaving an absolutely
summable product. Use the uniform strip for
the exponential. This uses the actual end
with range in the fine band. A preceding
projection at flat links acts identically
on that range. At zero coarse momentum
every nonprincipal alias vanishes and (6)
of ends supplies $L^{-3/2}$ times the
zero-momentum band inclusion. For a hole
this follows from $t_0=L^{-1/2}$ and the
$L^{-2}$ cell factor. For a particle apply
the complementary graph identity. A raw
creation or removal gives the same projected
zero test. The spin rotation in insertions
is applied on both lattices.

For a flat tensor with one or two slots
insert the fine band projections on each
slot before taking a constant reading.
Their absolute second moments are uniformly
bounded by the common strip in bands §2.
They act by the transpose or adjoint paired
to the slots, since the open row already
has that range. They leave the transmitted
tensor unchanged. For $k=1,2$ open ends
replace the product of their kernels at
the $k$ fine positions by its value when
all positions equal $o$. The difference
in the outgoing weighted sum is bounded by
$$
          C L^{-3k/2-1}(1+D)^2,                                    \tag{3}
$$
where $D$ is the largest fine displacement
from $o$. For $D\le L$ telescope, using
(2) on one row at a time and noting the
bounded parent displacement. For $D>L$
use the two separate bounds, at cost
$C L^{-3k/2}(1+D/L)^2$, which suffices.
The output weight used here is the maximum
slot weight in position, paid by one of
the $k$ row sums. With zero projected constant
reading the product at the common position
sums to zero. For a nonzero reading its
zero-momentum image is exactly $L^{-3k/2}$
times that reading. This computation is
multilinear, so two equal types use the
ordered alternating tensor with the same
bounds. In particular a vanishing alternating
reading suffices since the common kernel
acts in the exterior algebra.

As in inherited §4 complete the **numerical**
short sum by the full flat sums on the cover
and keep their negative tails on the common
indicator. The input positions use their
short lifts, including the spin transition.
The kernel length tail and projected moments
beyond the lifting distance cost
$C_{L,h}(1+b)^C e^{-c_L b}$ in these estimates.
The flat row replacement in this calculation
costs $C_{L,h}(1+b)^C t$ by the extended
kernel bounds and the local interpolations
of inherited §3. In particular it can be made
after a derivative has acted on the input
tensor. Restoring equivariance uses the
canonical transports on the same ball.
Two paths there give an error
$C_{L,h}(1+b)^C t'$ by plaquette exchanges.
All these errors multiply the **original**
input bound. Thus (3) is applied only to
the common sum of coefficients of the same
tensor type with the same anchor.

## 4. Counting the gauge directions

We give the derivative argument since an
estimate on the values alone would lose the
gain at the next step. Use logarithms divided
by $t$ in the input. In the weighted direction
norm growing quadratically in distance, each
value or first input sensitivity of the
principal field has the splitting
$$
       \text{constant}+\text{linear}+\text{remainder},\qquad
                   C/L,\quad C/L^2,\quad C/L^3                     \tag{4}
$$
up to errors tending to zero at fixed $L$.
All higher sensitivities have just this error.
In (4) the coarse variables have unit normalized
directions and the coarse field itself is in
the fixed axial frame. This is (13.7)–(13.10)
as used in inherited §3. To recall the estimates,
the normalized stationary extension of the
coarse potential has first two fine differences
bounded by $C L^{-1-j}(1+|u-o|/L)^2$ for
difference order $j=1,2$. Its gauge smoothing
index is at least six here. The alias bounds
of (8.18)–(8.19) used in (126.6) are summable
also after two differences. Taylor subtraction
at $o$ by telescoping through distance $L$,
then the separate bounds beyond $L$, give (4).
At leading order the fine linear curl on
a constant coarse curl is precisely
$L^{-2}t'/t$ times that curl. The principal
alias at zero has multiplier $L^{-1}$,
differentiating the plane wave gives another
$L^{-1}$, and differentiating the multiplier
itself adds only a constant. The other aliases
vanish to higher order. The cutoff on this
affine test costs the exponential tail of
the stationary row.

The errors in (4) have bounds
$C_{L,h}(1+b)^C(t+S_y^{-1}(1+|Z|)^C)$
on the inspected Gaussian coordinates, as
in inherited §3. One may take the inner
range up to $(1+b)^J$ per coordinate for
a sufficiently large fixed $J$ in this
paragraph. On that range the errors are
uniformly small. The complement costs
$o_{L,h}(1)$ by the uniform Gaussian moments
and the tail for a list of polynomial size
in $1+b$ on short supports. The guard
and density derivatives obey the same
integrable bounds. In particular the
segment of input logarithms from zero
to the actual argument is in the regular
domain on the inner range. For this last
fact use the fine curl bound of (13.8)–(13.9)
or (126.13) separately at the parent of
each read face. The linear fine curl is
at most $C t'/L^2$ on a coarse regular
patch up to the guard tail. The nonlinear
and noise errors are $o_{L,h}(t)$ and the
chart commutator is at most
$C_L(1+b)^C t^2$. The linear curl of each
point of the radial segment has no larger
norm than at its endpoint. This gives a
fixed margin at large $L$ after delay.
The argument uses derivatives on that
segment, never an extra derivative at the
outer test boundary.

For a transported coefficient $f$ on the
lift, each derivative at zero with one
constant or curl-free affine argument is
zero up to $C_L(1+b)^C t$ times its input
bound. In fact this direction is a lattice
gradient with a potential vanishing at
$o$, of supremum at most $C_L(1+b)^C$
in normalized units on the read patch.
Apply the infinitesimal gauge identity in
coordinates $\exp(tu)$ with gauge parameter
$t$ times that potential. The undifferentiated
gauge vector at zero is the indicated
gradient. Every derivative of the gauge
vector has at least one further factor of
$t$, by the derivative of multiplication
in logarithmic coordinates. The root action
is trivial and the endpoint actions, if
left on a path, have the same small bound.
Differentiate the identity at zero through
five times, allowing the other directions
of (4). This gives the stated estimate
through order six. The first derivative
on a gradient vanishes exactly. This
argument is the gradient estimate following
November (126.13), with one, two or no
adjoint slots.

In the derivative of the composite input
count the arguments already on $f$. If a
Taylor expansion is needed, stop with at
most six total arguments on that function,
using Taylor's integral remainder. Six
arguments on the actual derivatives cost
$C L^{-6}$ plus the small errors by (4).
Terms with fewer arguments evaluated at
zero can discard constant and curl-free
linear arguments by the preceding identity.
Thus the following are bounds **before**
the open kernels, in all six differentiated
orders.

* A scalar with its constant extracted has
  zero gradient by color invariance. The
  first two remaining arguments together
  cost $C L^{-4}$. This also bounds its
  new scalar value. No affine-pair zero is
  imposed.
* For two slots the value at flat links
  is the only term of order one. Its other
  terms cost $C L^{-2}$. On the value use
  (2)–(3) for two ends. They give $L^{-3}$
  on the retained reading and a cost at
  most $C L^{-4}$ when that reading is zero.
* For one slot the flat value vanishes.
  The linear curvature term costs $C L^{-2}$
  and all other terms $C L^{-3}$. On the
  former use (2)–(3) for one end. In (4)
  the linear test is common to the whole
  short sum at this root, so it is exactly
  the projected **derivative** on which
  $P_{7/2}$ is taken. If it vanishes, (3)
  gains the extra power. At the leading
  derivative the transmitted reading is
  $L^{-3/2}L^{-2}(t'/t)P_{7/2}G$.
  The derivative on the end itself has no
  leading contribution because the flat
  coefficient is zero.

All stated costs multiply the corresponding
input bound, with the vanishing controlled
errors of §§2–4 added before taking the
delay. Leading terms are estimated in the
weighted sum by the common absolute row or
subtracted row bound. For the last line of
(1) one may subtract the compact representative
of the input reading first, use the second
line on the difference and compute the
displayed leading value on that representative.
Winding paths and the part outside the common
ball have already been bounded absolutely.
For an extracted scalar use the mask
correction of local §2, with its flagged
restoration. These estimates prove (1).

The linear estimate keeps the growing
directions themselves. In particular a
bare clover is not assumed to have zero
first curvature response. The evolution
of the inverse matrices and of products
remains to be controlled.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
