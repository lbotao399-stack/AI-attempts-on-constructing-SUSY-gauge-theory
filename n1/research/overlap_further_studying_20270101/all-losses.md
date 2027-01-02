> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# A rescaling comparison at every fixed grade of the lattice charge

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the filtered complex on the
selected four-AP theory of [Fourth weight](fourth-weight-lift.md).
The algebraic inputs are the supplied differential on invariants,
[Relative §4](../overlap_quantum_supercharge_rigidity_20261229/relative.md)
and [Separated §§2–3](separated.md). We do not compute its
perturbative coefficients. This is an application of the physical
estimates to the question about the other grades in
[Physical §7](../overlap_quantum_supercharge_rigidity_20261229/physical.md).

## 1. The comparison and its limitation

Let $D=T_{j,\mathrm{gr}}/s_j$ and $h=h_j$ have the
meaning of [Slot transfer §1](slot-transfer.md).
Use $P$ for the full separated measurement of
[One chart §4](one-chart.md), in the coordinates
specified below. A loss $m$ means the input minus
output count of even letters on the reduced words.
On an exhaustion of all finite cuts there is a
near-identity change of the reduced coordinates
preserving $N$, ghost number and opposite spin.
In these coordinates, on every fixed component,
\[
    D_{(m)}=h^m q_m+O_*(g^{m+1}) \quad(m\ge1),\qquad
    D_{(0)}=\delta+O_*(g),\quad
    D_{(m)}=O_*(g)\quad(m<0).                                      \tag{1}
\]
Here $q_m$ are in the same units as in Slot
transfer. Moreover, up to a chain homotopy for
$D$, the corresponding measurement has
\[
    P_{(m)}=h^m M_m+O_*(g^{m+1})\quad(m\ge1),                       \tag{2}
\]
with the same size-zero and negative-loss
statements using $P^0$ instead of $\delta$.
The $M_m$ are the supplied type of separated
product from Separated §1, with $M_0=P^0$.
There is no requirement of convergence of the
power series in the displacement variables.

Put $H=h^b$ on each even-letter count $b$.
Then on every fixed grade
\[
       H D H^{-1}=d(1)+O_*(g),\qquad
       H P(H^{-1},H^{-1})=M(1)+O_*(g)                               \tag{3}
\]
on the indicated representative of the product.
Both right sides are finite in each input and
output grade. Indeed a positive loss cannot
exceed the number of input even letters.
The error in (3) cannot itself exclude an
additional small pivot on the cohomology of
$d(1)$. We obtain the upper bound on diagonal
cohomology in §5, and equality in positions
where no such adjacent pair exists.

## 2. What the physical approximation gives at arbitrary precision

Here is the extension of the argument for two
sizes, spelling out the changes needed to keep
the same coordinates for the true charge and
every product. For any integer $d$ use
[Deep returns (1)](deep-returns.md) through
$d+1$. Choose the length $K$ in Long window
so $L^K\ge g^{-100(d+2)}$ with the smallest
such $K$. All the estimates using a fixed
power of $g^{-1}$ on the interval remain valid.
The number of steps is still $\mathfrak p$.
The product of pre-ratio constants on inverse
stretches after extracting their leading powers
is $\mathfrak p$ by Long window §3. The
$O_*(g)$ comparisons and both lower bounds
therefore hold unchanged. In particular the
integer accuracy to any prescribed higher power
uses the auxiliary starts of One chart §1 with
the increased window length in its estimates.
All comparisons are at fixed $d$ first.

The result needed from the lattice for (1)–(2)
is that **at each size** both $D$ and $P$ admit
finite-order changes in the sense of Invariant
order, with orders allowed to grow with the
size but independent of the input words.
For $D$ allow the cost of one lost power in
division by $s_j$. We give the details.

* Use (2) and (4) of [Selected lifts](selected-lifts.md)
  with forcing
  $\sum_{k=1}^a U_{s,k}S_{s+1}^{a-k}$ and
  $\sum_{k=1}^a W_s^{a-k}U_{s,k}$ respectively
  at index $a$. Take the $m_a$ of Deep returns
  large enough to dominate sums of bounds on
  the constituent indices. When an output
  argument is used again both counts save
  one. Thus the unchanged maps of that note
  are identical and each forcing has the
  stated bound on its selected inputs in
  the first case and selected outputs in
  the second. Apply [Open inverses §§4–5](open-inverses.md).
  There are only finitely many rate reductions
  per term and the factors $\mathfrak p$ multiply
  a fixed number of times. In the actual
  comparison (3) of Selected lifts the defect
  now costs $\mathfrak p g^{d+2}$. In (5) there
  the number of changes in the flat transports
  is at most $d+1$ and the number of choices
  of change levels at most $(2K+1)^{d+1}$.
  In (7) there the induction on indices uses
  the same zero-reading propagation at every
  index. All terminal errors are smaller than
  the stated defect after the increase of $K$.
  No bound on the number of letters is needed
  for the **actual** inverse acting on this
  final error.
* Use [Matched powers §§2–4](matched-powers.md)
  with this expansion. The separation
  estimate above its intermediate level beats
  every fixed power, and the ordered Taylor
  substitutions there through index $d+1$
  use §2 and §5 of Deep returns. With at most
  $d+1$ changes the count is bounded by
  $m_a$ as before, allowing enlargement for
  the chart substitutions. In §5 there, let
  $m$ be the largest count through index
  $d+1$. Use $\lfloor m/2\rfloor+1$
  consecutive values of $n$ with $2n>m$.
  The partial trace formula (12) there holds
  for **every** $r$, by the differentiated
  sphere integral, and its degree is at most
  $r\le\lfloor m/2\rfloor$. This proves the
  higher precision of the scalar prescription.
* The dual detector of [Dual probes §2](dual-slots.md)
  uses the inverse series through index $d+1$.
  A product of positive-size corrections has
  at most $d+1$ factors, and each intermediate
  cut is imposed on the accumulated shifts
  of the selected letters. The current and
  orbital cancellation of §3 there works on
  each coefficient, and a current correction
  still uses at most two additional slots.
  In the compact comparison expand the
  iterated integrals through $d+1$. Repeat
  the change (4) there $d+1$ times. If
  off-block entries have size $O_*(g^a)$,
  the off-block part of $E^2$ has size
  $O_*(g^{a+1})$ and all terms with at least
  two new basis changes have size at most
  $O_*(g^{2a})$. Hence the final free
  cancellation has cross errors $O_*(g^{d+2})$.
  The commutator with a one-letter derivation
  never adds an unaffected argument. All
  counts remain finite per size, with the
  original bounds through the first two.
* For [Physical decoder §4](physical-decoder.md)
  let $C=\pi+E$ and $F=t_y+\sum_{k\ge1} F^k$.
  At size $a$ suppose $C^1,\ldots,C^{a-1}$
  have been lifted with nonnegative shifts
  and remainder $O_*(g^a)$. In (8) there
  the expression in parentheses becomes
  \[
       \pi\sum_{k=1}^{a} F^k+
        \sum_{r=1}^{a-1}\sum_{k=1}^{a-r} C^r F^k .                  \tag{4}
  \]
  Divide by $g$ in $\mathcal B/g^a\mathcal B$.
  As in that proof, no intermediate weight
  truncation is necessary and (4) has finite
  selection bounds on every length shift,
  with only finitely many such shifts per
  size. Use Punctured jets at this precision,
  lifting the first remaining part after
  subtracting the previous $C^r$. Increase
  $m_a$ in (5) of Physical decoder (replacing
  its $3a$) to dominate the previous counts
  and the sums in (4). Thus each new size
  has a finite selection bound. The physical
  singleton translation polynomial has the
  required estimate since any fixed negative
  power of $M$ beats the present errors.
* Now apply [Fourth weight §2](fourth-weight-lift.md)
  at arbitrary output grades, with the
  translation, inclusion, compact correction
  and projection just obtained. All counts
  in this calculation are again finite on
  the changed arguments alone. This proves
  the assertion about $P$. For $D$ use the
  measured charge of Dual probes §3 directly
  through index $d+1$, conjugate and cancel
  by §5 there, and project to the prescribed
  shifts. The inclusion and projection have
  unchanged maps $i_0,\pi_0$. A free operator
  on an unchanged letter that survives both
  maps would be $\pi_0d_0 i_0=0$ on one
  survivor. Even counting a possible such
  action adds at most two letters. Keeping
  $N$ and raising $r$ by one is a condition
  on selected arguments only. Divide the
  resulting comparison by $s_j$. This
  proves finite order through size $d$,
  since $|s_j|=g^{1+o(1)}$. The much more
  precise first positive loss still uses
  the product argument of Fourth weight §3.

These are assertions on finite systems of
equations, not a choice of bounded kernels on
a completed space of all jet orders. One may
obtain (3) on any prescribed finite grade
range by choosing $d$ once larger than all
possible losses **on that range**, proving
the estimates at that precision on arbitrary
fixed input lists. For simultaneous choices
take an exhaustion after these constructions:
at stage $D$ keep the results through grade
$D$ with precision at least $D+1$. Choose
the interior level sufficiently late that
on the finite retained rows each of the
subpower factors (also after the algebraic
operations below) is bounded by $g^{-1/D}$,
and the indicated near-identity changes and
their inverses have bounded norm on the
retained finite cuts. This uses only a finite
number of inequalities at each stage, on the
same physical fields. It does not require
uniform constants in $d$.


## 3. Using the loss to organize the charge equation

Fix the requested precision $d$. The preceding
bounds imply that modulo $O_*(g^{a+1})$ there
are only finitely many losses at each size
$a\le d$, uniformly on invariant inputs.
We explain one technical convention used in
applying this assertion. If a component starts
at size $a$ by an independent estimate, and its
expansion through size $a$ has finite-order
kernels without that size bound on the
individual kernels, take the finite difference
identities first. After division by $g^a$ they
hold in the ring $R$ of Slot transfer §2.
[Invariant order, Theorem 1](invariant-order.md)
and the finite-row lifting argument there
then give a finite-order kernel in $R$.
Preserve the ghost and length shifts by
projection, and the opposite spin for the
charge by averaging. In particular this
works after previously chosen representative
changes. A fixed finite product of such changes
and their truncated inverses has finite order
to the required precision.

Use the first-loss conclusion of Slot transfer
§3, before its second-size change:
\[
   D_{(1)}=h q_1+O_*(g^2),\qquad
   D_{(m)}=O_*(g^2)\quad(m>1).
\]
For $a\ge2$ assume (1) for $1\le m<a$
and $D_{(m)}=O_*(g^a)$ for $m\ge a$.
For each $m\ge a$ form in $R$
\[
          U_m=h^{-a}D_{(m)}-\mathbf1_{m=a}q_a .
\]
The quotient is defined since $h/g$ is a
unit of $\mathcal B$. We have
$[\delta,U_m]=0$. Indeed in loss $m$ and
at size $a$ the only products of two
strictly smaller positive losses that can
survive have sum $a=m$. Each uses its
leading part there. They cancel against
$[\delta,q_a]$ by the supplied square-zero
identity. A strictly negative loss necessarily
multiplies a loss above $a$ and costs an
additional power, as does the correction
to loss zero.

Now $U_m$ is finite order on invariants by
the preceding argument. Its ghost shift
is one and its total length shift is
$1-m<0$. By the higher-order vanishing of
Relative §4, lifted over $R$ as in Slot
transfer, $U_m=[\delta,Y_m]$, with a
finite-order even primitive of the same
even loss, ghost shift zero and the specified
spin symmetry. Lift the coefficients to
$\mathcal B$. Only finitely many $m$ are
needed because of the uniform order at
size $a$. Make the change
\[
           B=1-h^a\sum_{m\ge a}Y_m,\qquad
           D\longmapsto B^{-1}D B,\qquad
           P\longmapsto B^{-1}P(B,B).
\]
The leading new term of the first change
is $-h^a\sum[\delta,Y_m]$. The inverse is
finite on a fixed grade by strict loss.
This proves the induction through $a$,
including the new bound on every $m>a$.
In particular loss-preserving corrections
and corrections **increasing** the even
count were never assumed to vanish.

## 4. The corresponding product

Use the already changed $D$ through the desired
precision. The estimate $DP-PD_\otimes=O(g^\infty)$
is unchanged on fixed grades. The conjugations
keep finite order before translation, since
they preserve $N$ and on each affected translated
letter one expands just its Taylor coefficients
through the desired output grade. On an unaffected
letter all the changes leave the given translation.
For $a=1,\ldots,d$ suppose (2) has been proved
at smaller positive losses on a representative
of the product up to homotopy and that the losses
$m\ge a$ cost $O_*(g^a)$. This starts with the
free approximation. In $R$ the map
\[
           V_m=h^{-a}P_{(m)}-\mathbf1_{m=a}M_a,\qquad m\ge a,
\]
obeys $\delta V_m-V_m\delta_\otimes=0$.
The same counting as in §3 applies to products
of the two different operations. Terms with
sum of smaller losses $a=m$ now cancel by
the supplied chain equation for $M$. The
size-$a$ charge at $m=a$ acts on $P^0$
with its already determined coefficient.
All loss-zero corrections have excess size.

Apply Separated §2 over $R$ to $V_m$, of
length shift $-m<0$. There is a bilinear
finite-order primitive $B_m$ of ghost shift
$-1$ with the same even loss. Choose lifts
as before, and replace $P$ by
\[
             P-h^a\sum_{m\ge a}
                         (D B_m+B_m D_\otimes).                    \tag{5}
\]
This is an exact homotopy modification with
the *actual diagonal* charge. Thus the chain
error is unchanged, and so is evaluation on
cycles modulo actual boundaries. At higher
precisions the terms in (5) still have finite
order before translation. In particular for
a composition into a Taylor output the charge
preserves $N$, and at fixed output $N$ the
input to that charge contains no larger
grade. The argument of §3 proves (2).
Conjugating both operations by $H$ multiplies
loss $m$ by $h^{-m}$. This proves (3).


## 5. Actual ranks at and beyond the checked cuts

Fix a graded sector including opposite spin.
Take the matrix $d(1)$ on it from the supplied
complex, and let $e_r$ be its cohomology
dimension in ghost number $r$. Write $e_r^{\rm ph}$
for that of the physical diagonal. If $a_r$
denotes the physical rank out of $r$ minus
the supplied rank out of $r$, then
\[
       a_r\ge0,\qquad e_r^{\rm ph}=e_r-a_{r-1}-a_r .                \tag{6}
\]
Indeed a fixed nonzero minor of the supplied
matrix persists in (3). The rescaling and
basis changes do not change rank. Use square
zero for the second equality. In particular
any extra rank needs **both** $e_r,e_{r+1}$
positive at that same $N$ and opposite spin.
Whenever this is excluded, (6) determines
both ranks there. Equality of the ranks
through a chain gives an actual conjugation
in the rescaled coordinates tending to the
identity. Choose images of a fixed set of
independent columns as a boundary basis,
lift representatives of the cohomology by
projection to the actual kernel off the
incoming images, and keep the fixed outgoing
pivots as complements. All these changes cost
$O_*(g)$ by the fixed nonsingular minors.
This gives an identification without using
generation by lists at the new grades.
The near-identity assertion in this argument
is in the **rescaled** coordinates, not a
bound after undoing the singular powers.

For example on all sectors through sixteen
the needed isolation holds by the supplied
table. A physical product on such cycles,
in a component where the radial comparison
of One chart §5 holds, now has the rescaled
limit of the supplied product on cohomology.
Indeed use the preceding kernel and boundary
changes on both inputs and output of (3).
The comparison error of order $M^{-1+7/100}$
remains negligible under any fixed powers of
$h$ or $1/h$. The representatives in (5)
give zero on that quotient for their added
terms. No computation of a new product
coefficient is involved.

For general sectors the possible excesses
$a_r$ with both neighbors present remain
to be settled. A nonzero coefficient smaller
than every power of $g$ in a normalized matrix
would still count in (6). Moreover this result
does not address the components dropping
$N$ by four or more. They concern a separate
filtration from the even-letter rescaling.
