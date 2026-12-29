# A single traversal with a growing number of other slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

Use [Law](law.md) and [Sites (1)](sites.md). The goal
is a signed estimate on lists up to $a^{-1/10^6}$, in
contrast to the fixed-order use in [Links §3](../../mass_gap_d01_vanishing_sea_mass_20261229/links.md).
Work before summing the path endpoints.

## 1. Individual bond operations

Take $b$ original coordinates and $k$ distinct bond
derivatives at fixed first output, with $q$ prescribed
events, as in [Moving §§1–3](../overlap_division_moving_dec24.md).
Use the separations of [Bonds (1)](../overlap_division_bonds_dec24.md),
$H=\lfloor a^{-1/100}\rfloor$ and $b+k+q\le a^{-1/2000}$.
Derivatives are on the undivided ket, including its first
substitution. The directions have norm at most one.
Then, with the event denoted by $\mathcal B$,
$$
 [\mathbf1_{\mathcal B}\|\partial_{\rm list}T^m_{I,t}\|]_m
 \le K_t'\,[C(1+b)^{1/2} y^{\varepsilon/2}]^b\,
                   y^{-k/16} e^{-c S_y^2 q}.                       \tag{1}
$$
The same assertion holds for fixed $k+q$, $b=0$, with
the distances of [Fourier §§1–2](../overlap_division_fourier_dec25.md)
and $H=\lceil\sqrt y\rceil$.

Here are details on uniformity of the change to $m>0$.

* Differentiate the physical centered polynomial first,
  with the ordered fine contacts as in Moving §2.
  On conversion back to the unscaled polynomial the
  numerical factor on a term of output degree $h$ is
  $(1-m)^{-(b+h)/2}$. Since $h\le12V_t$ and
  $m(b+12V_t)\to0$ in this range it is bounded by two.
  Extra raw rows from a differentiated quadratic form
  are uncentered. For them include their fine contacts
  with one another, the original slots and the output.
  In the remaining centered slots the factors
  $\sqrt{1-m}$ only decrease the estimates. The
  contact Gaussian is independent of the links.
* In every nonempty link derivative the quadratic matrix
  becomes $(1-m)\partial_J D$ for the indicated set $J$.
  Thus the contour derivative tails of Bonds §2 persist.
  Use (1) of Sites with lengths zero, no separated
  groups, and weight reciprocal to one plus the total
  coordinate count for the nonsparse errors. Event
  indicators can be dropped in these errors. The sum
  of discarded costs divided by $K_t'$ is at most
  $$
    \exp\{-cH+C(1+b+k+q)\log(2+b+k+q+y)\}.
  $$
  The counting here includes all partitions, orders,
  coincident fine contacts and column choices, as in
  Bonds (4). This absorbs the desired derivative and
  failure powers for both choices of $H$ since
  $S_y^2/\sqrt y\to0$ and $1/2000<1/100$.
* In the remaining boxes use $R=\lceil y^{1/32}\rceil$
  and the original free $G_R$ of Bonds §3. The identity
  $$
   1-G_R D_m=(1-G_R D)-m G_R(1-D)
  $$
  adds at most $C m R$ to the local absolute row sums
  by the free truncation bound and exponential locality.
  Its tails beyond $H$ are exponential. Use $D_m$
  in the equation. The same-box free trace term is
  zero by the traceless color generator, including
  the factor $1-m$. Cross-box equation contacts use
  $D_m C^{-1}$ and keep their tails. A differentiated
  column, or an incidence on the output from the local
  equation, uses Moving (1), at most $C_l a^{9/5}$
  after the possible $G_R$ sum is put outside.
  Indeed $l^{-(5/2-1/100)(n-t)}\le C_l a^{12/5}$
  on this tail. Distinct separated bonds cannot both
  differentiate the same first column entry.
* Use Sites (1) once on all resulting slots. The $b$
  original coordinates use zero lengths. For the two
  surviving positions at distance at least $R/16$ in
  a derivative box take the largest lengths allowed by
  $K b(y) l^{l_i}\le R/16$ on both, where $K$ is the
  separation constant of Sites. These are **extra**
  positions so their exponent is $3-2\varepsilon$.
  Use zero lengths on a remaining single coordinate,
  with its other end paid by a column bound. All these
  extra groups together have at most $C(k+q)$ positions
  and hence fit the allowance in Sites. With
  $\tau(y)$ the original small-field threshold, the
  price per derivative in the last display of Moving
  becomes at most
  $$
   C_l y^{2\varepsilon}
    \big\{(b(y)/R)^{3-2\varepsilon}
         +R^3\tau(y)+e^{-cR}+mR+(1+R)a^{9/5}
         +R^4 e^{-c S_y^2}\big\}\le y^{-1/16}/2 .
  $$
  Here $(3-2\varepsilon)/32-2\varepsilon>1/16$,
  $m\le a$, and the threshold and cover terms are
  those in Moving §3. An event and two surviving
  separated positions in this use are alternatives
  in the designated good or bad box, with flags
  outside that box keeping their own separation.

The original weight $(1+b)^{-1}$ costs just
$(1+b)^{1/2}$ per original coordinate. It is not
used on a new group. The single factor $K_t'$ and
the losses exhibited above prove (1).

## 2. A shorter stretch than in the massless proof

Put
$$
             D_*=\lceil a^{-1/64}\rceil,\qquad
 b'=\left\lceil 400 b\log(1/a)/\log y\right\rceil ,
                   \qquad 1\le b\le a^{-1/10^6}.
$$
Suppose a lifted monotone path has its stretch between
$D_*$ and $2D_*$ bonds back from the endpoint available
for a single nontrivial adjoint traversal. Require that
the stretch stay at least $D_*/5$ from all coordinate
sites and that the other multipliers read none of
the selected bonds. They can be Borel functions on
the complementary arguments of
[Conditional §§1–3](../overlap_division_conditional_dec25.md).
With $P$ the resulting entry, all remaining factors
of norm at most one, we have
$$
      \left\|[P T^m_{I,t}]_m\right\|\le K_t' a^{8b}.               \tag{2}
$$
In particular this is a norm **after** integration.

Indeed the spacing of the selected bonds on one segment
can be a fixed integer depending on $l$, because the
first auxiliary likelihood has fixed range. For
$M=\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
selected bonds per segment and gaps of $200H$ steps
between segments, the required length is at most
$C_l b'(M+H)<D_*$. The strict inequalities used here are
$$
       1/100+1/10^6<1/64,\qquad b+b'\le a^{-1/2000}
$$
after delay. Monotonicity with the lift restrictions
gives maximum distance at least a quarter of the path
distance. Include both endpoints of each bond.

The conditional distribution of the selected links
before the Majorana ket is unchanged, with the actual
displaced $\beta_{\rm bare}$ between fixed multiples
of $y$. Keep the entire first-step likelihood.
The successful segments give products of means or one
derivative with summed matrix bound $C_l$ by Conditional
§§2–3. A failed one has at most $C_l M$ choices of a
flag or noise seed. Restore the success probabilities
before using (1). Thus the total segment price is at most
$$
 [(1-c_l/\beta_{\rm bare})^M+C_l y^{-1/16}
              +C_l M e^{-c S_y^2}]^{b'}\le y^{-b'/32}\le a^{25b/2}.
$$
The original-slot price in (1) costs at most $a^{-b}$
after delay. This proves (2), including any spectator
matrices in their original order. Seam signs have
modulus one, and conditional differentiation never
acts on a matrix at a different selected bond.

For $b=0$ the same argument with the segment count
for $b=1$ gives $K_t'a^8$. On a straight traversal
of length $h_*=\lceil y(\log y)^{3/2}\rceil$ use instead
the fixed segment count and reserved bonds of Fourier
§§2–4. The second case of (1) allows the smaller gaps.
First multiply by the smooth reserved-bond cutoffs
and their complement tests of Fourier §3. They are
fixed under the segment integrations. For dimension
$v\ge2$ the Fourier entry of **this cut-off measure**
on the retained data is bounded in variation by
$$
 C_l K_t'\min\{y^{-b'/32},(C_l y/v)^{p_*}\},
$$
now with $b'>32(A+14)$ and $p_*>A+14$ fixed for the
desired power $A$. The reserved-bond cutoff and
integration by parts are those of Fourier §3. They
use (1) for the ket and the unchanged conditional
log-density for the rest. Summing $v^3$ times this bound below and above $y^3$
gives $C_A K_t'y^{-A}$. The constant Fourier term
is the same complementary marginal of the cut-off
measure. Restore the omitted measure **once**, on
both sides together, at total variation cost at most
$C_l p_* K_t' e^{-c S_y^2}$ by Sites (1) on each
failure event. This proves
Fourier (3) for the massive ket, also for the positive
linear reading $\nu_m$ by increasing $K_t'$ in Law (8).
For several intervals use the same telescoping as in
Fourier §4, retaining all repeated links.
