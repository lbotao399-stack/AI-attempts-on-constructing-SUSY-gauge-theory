# Overlapping actions and the price of the common level

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Common](common.md). First record the
form of the absolute estimate needed
after returning to the original histories.
It will also be used with additional
one-site releases in [Sites](sites.md).

## 1. Coincident projected actions

Use the fixed number of blocks of
[Cuts (1)–(4)](../overlap_adjoint_20261205/overlap_breaking_multiple_cuts_dec28.md).
Each regular block at $s_i$ is an ordered
monomial of $k_i$ projected excitations
$E_P$ with its given connected cover of
$n_i$ balls of radius $b_{s_i}$. Allow
their polynomial degree and cover bounds.
Include also the bounded number of fine
coordinates, the $j$ assigned fine adjoints
implementing output multiplication and
the bounded window multipliers there.
Take **no** selected blocks in the charge
estimate. Use the following separation
only.

* Blocks at the same level can overlap
  arbitrarily.
* At distinct levels require the short
  supports of the finer block after taking
  parents to miss the other block by
  $D$ in the coarser units. Require this
  for the fine letters and assigned
  adjoints against the intermediate blocks
  as well. Use a power $D$ as in Cuts §3
  chosen after the fixed polynomial degree,
  cover and displacement powers. All fine
  output adjoints are on the left before
  the first substitution.
* For the failures in Cuts allow a union
  of a bounded number of polynomial
  inspection balls at each level, omitting
  the levels of inserted blocks in the
  absolute estimate. Put
  $\mathcal S=\sum_l S_l^{3/2}$ over the
  remaining required levels, with
  $S_l=\exp((\log\log x_l)^2)$. The
  demand at each is a failure somewhere
  in that union. At the absolute stage
  it suffices to demand one of the
  original failures. All such choices
  are deterministic for a given tuple.

Then after restoring the window functions
and suppressing them by their pointwise
outcome bounds, the integrated norm with
these failures is at most
$$
 C_{\epsilon}y^C e^{-2\mathcal S}
 M^{(-5/2+\epsilon)j}
       \prod_i e^{C_0 n_i} h_{s_i}^{k_i}2^{-k_i} .                  \tag{1}
$$
Here $h_s$ is the slot weight. Spatial
counts of the performed actions and their
own coefficients are paid separately.
Masks, site powers and numerical weights
are not included in (1).

To check the overlap issue in (1), begin
with **centered** lists. The proof of
Cuts (1) with the empty selection uses
one connected input cover per block.
At equal levels it takes induced order
on the combined list before applying
the two positive readings. A repeated
coordinate either vanishes or is among
the ordered deletions before this step.
At the color enlargement equal selected
coordinates in a single raw list give
zero. The sender bound counts receivers
on the whole list. The first-push
cost on each positive factor is the
product of the prices of Cuts (2) with
a fixed additional scale polynomial.
The proof of Cuts §2 already allows
this overlap. It also applies on unions
of inspection balls by the assigned
flag rule of
[Flags (3)–(5)](../overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md),
which uses the number of inspected sites
without charging the cover of the union.
An alternative is to bound a failure
of a union by the sum over its balls
*after* taking the modulus. This costs
a fixed factor per failed level and
can be included in §2 below.

Now expand projected generators using
the absolute numerical kernel bounds of
[Block §3](../overlap_adjoint_20261205/overlap_reconstruction_tied_dec27.md).
First use the short displacements in
Cuts §3. At each level concatenate all
the blocks in their prescribed order
and resolve equal canonical coordinates
on that **single** list. Moving distinct
coordinates past each other gives just
their signs. At a single coordinate
write $X,Y$ for the two dual letters.
$X^2=Y^2=0$, $XY+YX=1$ imply
$XYX=X$, $YXY=Y$. Thus before placing
the adjoints to the left there is
only zero, the identity, a single
letter or one of the two ordered
products. At most two summands survive
the final ordering on this coordinate.
Every surviving letter can be assigned
to one of the original occurrences with
the same coordinate, before moving
distinct letters back to their retained
orders. One can, for example, use the
first occurrence left after each of
the two triple reductions, taking
the leftmost applicable reduction.
No extra sum over these assignments
occurs. The total loss is at most
$2^{\sum k_i}$. Retain for each surviving
subword its original block cover enlarged
by the displacements, even after a
deletion. The input cost is a product
over these covers. No long cover
connecting the original blocks is needed.

These are the same ordering and cover
losses used for each block in Cuts (4).
No parity gain has to survive a deletion.
The remaining adjoints move through the
finer insertions without cross contractions
by the stated distances and the box
displacement of
[Networks §3](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md).
In particular there is no anticommutator
between an assigned fine adjoint and an
intermediate action. Use
[Retained (7)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
on the same history for the surviving
columns. For the $j$ original adjoints
this gives the power in (1). Spin factors,
the two choices per coordinate and the
kernel row sums fit the prechosen
$D_0,h_s$ of Cuts. An internal deletion
uses no more slot weights than keeping
both letters. This proves (1) on short
displacements, including when the whole
word on some level reduces to a number.

For longer displacements the last
paragraph of Cuts applies with the
total degree, at most $C y^B$.
The cost of resolving all possible
cross contractions, even between levels,
is at most $\exp(C y^B\log(2+y))$.
Use the original enlarged covers and
the unselected centered bound on the
remaining list. The extra strip factor
$\exp(-c y^{B'}/b_N)$ with $B'>B+4$
pays this, all lost inspections, all
fixed powers of $M$ and $e^{-y^2}$.
This choice accounts for the required
power in $D$. The long part fits (1)
after increasing its constant.

## 2. Summing the inspected tuples

First apply (1) to Common alone. At a
success $s<N$ sum the actions by
Common (3), using the cover reserve to
pay $e^{C_0 n_i}$ and the slot weights
before summing the monomials. The
bounded partition count fits a constant.
For $s=N$ use the fixed-site costs of
Integration §2 with the truncations,
keeping the earlier failures. The
remaining physical slots are at the fine
end, to the right of the assigned output
multiplications. For each tuple, besides
the output power the bound is
$$
                     C y^C m_s^A e^{-2\mathcal S}.                 \tag{2}
$$
A fixed power $A$ suffices for **both**
cases. The signed comparison errors,
including long chain and face truncations,
remain negligible after summing all tuples,
whose count is at most a fixed power of
$M$ since $L_l\ge3$.

For fixed $s$ include the first and
subsequent counts of Common §2. Factor
$$
 m_s^A=m_r^A
   \prod_{r\le l<s} L_{l+1}^{A} .
$$
On each of these levels a failure was
required. With any fixed $A',C'$ and
all large $N$,
$$
         C' L_{l+1}^{A'}e^{-S_l^{3/2}}\le 1                        \tag{3}
$$
by [Step (3)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
and $x_l\ge c y^\tau$. Take $A'\ge A+4p$
and include the fixed count per level
in $C'$. Thus half the failure exponent
pays all the ratios and refinement counts.
A bounded number of omitted levels costs
at most a polynomial in $y$. This also
holds when omitting the levels of additional
blocks introduced in Sites. Choices of
the finitely many stopping levels cost
at most $(1+N)^C\le C y^C$. Including
the first tuples leaves
$$
              C y^C m_r^{A+4p}
                        \le C_\delta e^{C_\delta y^\delta}
                        \qquad(m_r<T L_r,\ \tau<\delta).
$$
This proves Common (1). Neither a small
dimension on the physical slots nor any
mutual margin on them entered (3).

## 3. Centered gauge averages

For later use take $j=0$ and no prescribed
fine slots. Keep bounded window multipliers
and one centered small gauge average
$Y-\mathbb E_0Y$ of
[Gauge (2)](../overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md),
of width at most a fixed power of $y$ in
fine units, with arbitrary deterministic
bounded site weights, supported off the
physical tests by the fixed gap. The
corresponding variation is
$$
                         \le C e^{-c y^{1/40}} .                    \tag{4}
$$
One may include polynomial factors in
$y$ in those weights and sum the other
windows with polynomial absolute envelopes.
The centering here uses the same weights
on the two terms. This is a **summed**
gauge estimate.

Indeed take $\tau=1/100$. For masks use
a finite box partition and the smooth
tensor expansion of Test, now also in the
gauge site argument, before the argument
of Common. Each tensor has the requisite
gap, and its physical factors are independent
of the gauge summation site. Apply the
signed comparison for each site separately.
The inspections and remaining pure actions
are independent of the site. In the restored
history form $Y-\mathbb E_0Y$ before taking
the absolute bound. For $m_s\le e^{y^{1/20}}$
and total degree at most $y^{1/20}$ use
[Averages (3)](../overlap_adjoint_20261205/overlap_breaking_multiple_averages_dec28.md)
with the projected monomials. The reduction
in §1 works before this bound. At this
one common level it leaves at most that
many centered coordinates, with the
adjoint columns bounded on the same
history. This gives $\exp(-c y^{1/5}\log y)$
after its costs, also for degree zero.
Take the geometric mean with (1),
retaining $e^{-\mathcal S}$. The
projected slot weights and any fixed
cover costs fit the same action bounds
by the choices of reserve. The price
after (3) is at most $C y^C e^{C y^{1/100}}$.

At larger degree retain $2^{-\sum k_i}$
in (1). At larger $m_s$ use the other half
of the failure exponent for a factor
$C y^C m_r/m_s$ by (3) with one extra
ratio per level. This includes every last
leaf. These give (4). At no point did the
indicators of a common success depend on
a fine gauge summation site.
