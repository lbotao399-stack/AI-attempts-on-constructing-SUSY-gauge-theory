# Dual probes for the physical quotient and the current shells

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use the representatives including
the unit from [Matched powers §6](matched-powers.md). The
order control here is needed before projecting an operator
to the cohomology of the free charge. All measurements are
on the same massless physical fields as [Physical brackets](physical-brackets.md).

## 1. The assertion

Write $A$ for the unrestricted polynomial jet algebra
and $B$ for its free quotient, using color invariants,
as in [Punctured jets](punctured-jets.md). Write $\pi$
for the free projection. Take a homogeneous one-letter
section, extended multiplicatively, before imposing
color invariance. It may respect the free rotations
and the integer. Use these section columns, in the
units of Matched powers, as coordinates on the
physical fields. This is a filtered isomorphism by
[Selected lifts §2](selected-lifts.md) and
[Thin frame (1)](thin-frame.md). All bounds below
are in mesh units. In particular a derivative includes
the inverse mesh frequency $M^{-1}$ and the charge
the factor and phase of Filtered charge (2).

We prove the following estimates.

* The map of an unrestricted column to physical
  coordinates is $\pi$ up to changes of sizes one
  and two in the sense of Selected lifts §1 and
  $O_*(g^3)$ error.
* The derivative, the phased physical supercharges
  and the angular generators act by the corresponding
  free one-letter derivations plus changes of the
  same sizes and error. For rotations the orbital
  term is removed.
* In both statements the change at size $a$ selects
  $k$ input letters and has $l$ output letters with
  $k+l\le3a$. All unselected letters follow the
  **identity** or $\pi$, including in a change to a
  derivation. The same estimate holds after passing
  to the compact symmetry coordinates below, with
  the original leading operations.

This means that on any fixed finite list of inputs
and their subwords one can choose the kernels in
these comparisons simultaneously. For a list of
invariant blocks include their products as needed.
Use arbitrary cutoffs large enough for the list,
and write $O_*$ for the bounds with this list fixed.
Only the actual field maps have to be compatible
exactly. The consequences involving uniform order
on arbitrarily high weights are obtained by the
difference test, without a bound on norms uniform
in the weight.
## 2. A detector with a letter-by-letter inverse at leading order

Fix all orders in use, including the raised output
weights. Choose a finite one-letter list on $B$
through a common large weight $D$. On two small
separated boxes as in Matched powers (9), take
the linear combinations of the opposite letters
dual to this entire list in the free covariance
at $x,y$. Use the inverse as a smooth multiplier
of the joint test. Choose the same boxes and a
single smooth compact joint density of integral
one for all entries. The one-letter inverse
uses both fermionic orientations, with the order
of the two arguments fixed. The color part is
the ordinary invariant pairing.

On an output monomial use the graded symmetric
product of these dual probes at $y$, lifted by
the chosen section, testing at $x$ the given input.
Use the divided power on the dual side for repeated
even variables. Equivalently keep ordered color
and component tensors, include $1/m!$ on the
dual with $m$ letters and sum the ordered outputs
in the polynomial algebra with no other factor.
Choose the reversed odd order for duals giving
the identity on the exterior power. For an
invariant detector contract the tensors with
invariants. It is legitimate to compute first
with formal open colors in this identity:
the resulting tensor for an invariant input
is invariant, so is determined by just those
contractions. The tests on the actual theory
use only color singlets. In particular no product
of independently measured one-color fields
is assumed.

Call the measuring map on section columns $G$.
Include the empty output using the scalar
measurement. For the empty word on one side
integrate the test in that position as well.
On the section list the leading map is the
identity, on unrestricted inputs the leading
map is $\pi$. This follows directly by free
Wick pairing, since each letter of the first
word must be assigned to exactly one letter
of the second. For corrections to either
map use the scalar case of Matched powers §1.
If $k$ letters of the first word and $l$
letters of the second are selected, then
$k+l\le3a$. Every remaining pair is still
the Kronecker pairing, also for nonconstant
dual coefficients, by simplification on the
smooth test before evaluating distributions.
The $l$ selected dual indices are precisely
the output indices of the kernel. There is
no other dependence on the number of pairs.
For example with $m-l$ unchanged pairs the
multiplicity on the ordered dual is
\[
                  {m\choose l}(m-l)!/m!=1/l!.
\]
For exterior factors move both sets of selected
entries to the front in their respective orders,
and pair the unchanged entries in the induced
order. This is exactly the Koszul sign for the
corresponding action on the input. Thus both
measurements have the required estimates with
identity or $\pi$ on the other letters.

Choose the exterior probe order by the largest
**single-letter** order needed in this calculation.
An exterior word can involve many such large
orders at once, even when reading a low total
weight, because the dual coefficients can mix
orders. Use the resulting full finite set of
exterior probes. Truncating their total weight
at the weight of the row being read would in
general invalidate the inverse.

For physical coordinates of an unrestricted input of
weight $w$ retain the measured output rows through $w$.
The true coordinate vector belongs to that space.
The measured vector is $G$ times this vector in those
rows, so invert the restriction of $G$ to them.
It has leading matrix one. More generally for an
operation of upper shift $d$ from the same input
use all output rows through $w+d$. Inverting
$1+G^1+G^2$ uses
\[
                       1-G^1-G^2+(G^1)^2                            \tag{1}
\]
to the indicated precision. Each intermediate
cut in a product of kernels with identity or
$\pi$ off their selection is a condition on the
change of weight of the **selected** part alone.
Indeed the cutoff $w+d$ includes the unchanged
weight in $w$ once, canceling the same weight
in the intermediate output. The counts of
selected and produced letters add under
composition, with a saving of two for each
reuse as in Selected lifts §2. These observations
prove the first assertion, with common kernels
as $w$ varies. For a nontrivial leading
derivation we will first subtract its *measured*
value, before using (1).
## 3. A derivative or a current

Let $T$ be a physical operator on the list and
$T^0$ its free derivation. Use the same detector
as in §2. Measure the difference
\[
                  G T-G T^0                                        \tag{2}
\]
through the indicated upper shift. In the first
term implement the operation by its physical
identity on the field at $x$. In the second use
the section columns on the free answer. We claim
that (2) has a change of at most $3a$ letters
at index $a$, with the identity on every other
letter. Its index zero vanishes.

For an ordinary derivative, differentiate the
two-position distribution at $x$ before inserting
the dual coefficients. Where the derivative hits
an unchanged free line it cancels the second
measurement on that differentiated letter, using
the free equations on the line. The term where
it hits the selected kernel has the old count.
On the subtracted side a derivation on a letter
that becomes selected again has the same count.
This proves the assertion for $d=1$. This use of
the product rule includes derivatives of tests
that are part of the final pairing with the
dual. Free Kronecker contraction is applied
**after** the cancellation.

For a current take a fixed shell around the entire
first box, disjoint from the second. Use the
charge convention of [Physical brackets (4)](physical-brackets.md)
with $d=1/2$, or the angular moment with the
orbital subtraction of [Local rotations (3)](local-rotations.md)
with $d=0$. Both scaled currents have their free
values up to $O_*(g)$ on their fixed cuts by
Long window §6. The proof there uses the
$O_*(g)$ separated estimate and conditioning,
which hold here by Selected lifts §2 and
Matched powers. Alternatively the transition
on these fixed cuts differs from the original
one by $O_*(g)$ by testing the old and new
columns against the same free duals: the same
separated estimate applies to a mixed list by
the single-column comparison and Long window §4.
The charged current through $7/2$ and the stress
tensor through four in the chosen sections have
at most two letters in any term by color and
weight. A constant in the stress tensor has
zero angular flux since $\operatorname{tr} A=0$
for a rotation and the tensor is symmetric.
One can therefore take a quadratic free term
and a quadratic change assigned index one,
with its entire $O_*(g)$ coefficient.

Evaluate the scalar rule of Matched powers on
the three positions, with the middle insertion
the current. First consider a term on the
leading current with no selected current letter.
The other kernel does not depend on its position.
Indeed in the single-mark calculation in
Matched powers §§3–4 that label then occurs
only in the unchanged pairings. The root path
is fixed independently of it. A shell integral
on two lines to the exterior vanishes by free
conservation inside. Two lines to the input
vanish by free conservation on annuli and decay
as the radius goes to infinity, since only
the two free lines depend on the shell position.
The decay of a free line is at least the inverse
third power and the surface with a moment costs
at most the fourth power. For one line on either
side the free flux gives the action of the
free charge or the angular action on that
one input letter. These are the one-letter
identities in Physical brackets §1 and Local
rotations §3, including derivatives. The signs
are those of a graded derivation by moving the
current past the preceding labels. This term
cancels precisely the part of $G T^0$ acting
on an unchanged argument. In the angular case
the free orbital derivative on that line cancels
against the derivative in the orbital subtraction.
The orbital derivative on a selected kernel is
retained there, as for the ordinary derivative.

If $h\ge1$ leading current letters are selected,
remove them from the selection and add the
$2-h$ arguments hit by the remaining current
lines. The net increase is $2-2h\le0$.
If the current itself is corrected, the
two arguments it can add cost at most two
in the budget of three for its index. This
uses no assumption of conservation for the
correction by itself. On the subtracted side
a free operation hitting an argument inside
the selection preserves the count. Thus (2)
has the claimed form. Summation over the dual
indices is as in §2, including the case that an
unchanged current line hits a dual argument
that must now be selected. Every untouched
pair contributes exactly a Kronecker factor.

The physical output belongs to the assigned cut
by [Local flux §4](flux-collapse.md) and Local
rotations §3. Multiplication of (2) by (1)
therefore gives the estimate on $T-T^0$.
In particular a differentiated free spectator
has **not** been counted as an additional
pair of active letters at first size.
## 4. Compact corrections and translations

The order-four character action differs from the
free one by $O(g^\infty)$ on the whole cut. One
may use the proof of One chart §§1–2, since integer
accuracy on the open columns follows by the same
argument there with the actual data in Selected
lifts (3). The polynomials prescribing those data
are chosen in the integer block of the input.
At any nonzero integer the unit addition was set
to zero. Equivalently use the same character on
the exact column projections and the Gram
argument of Filtered charge §2. A separated
measurement with nonzero total integer still
has the error of One chart §1, since every
extra singleton number used in such a measurement
has integer zero. This gives the integer test
also on the detector, fluxes and derivative.

For actual and free compact rotations use the average
of Local rotations (9), including the unit.
In the expansion of an exponential on a bounded set
of angles, put the changes of §3 between free
exponentials using the iterated integral formula.
The remainder with at least three powers is
$O_*(g^3)$ in operator norm on a fixed cut. In
the comparison to the free rotation move the
free actions to the ends by conjugation. They
act on letters, so such conjugation preserves
both counts, including the identity on the
complement. Two changes give the sum bound
as in §2. Compactness allows one uniform
angle bound, for example by exponentiating
in the two unit quaternion factors. Thus
the average and its inverse are the identity
plus changes satisfying the stated bounds.
The order-four average is included at the
same time. These choices respect all inclusions
by the actual filtered angular and character
actions. They fix the unit. The corrected
coordinates are those of Filtered charge (2)
with a choice of **unit extension**, before
any quotient by the constant line.

Conjugation of a free one-letter derivation
$D_0$ by such a matrix $1+E$ has difference
$(1+E)^{-1}[D_0,E]$ from $D_0$. In the commutator
the action on every unchanged letter cancels,
so it has the same counts as $E$. This proves
the last assertion in §1. It also gives a useful
version for the top part of the translation
operator. Keep just the shift $+1$ of each
translation, writing the resulting operators
as $p_\mu$. Then for any vector $z$,
\[
                        \exp(z^\mu p_\mu)                          \tag{3}
\]
has unchanged map $e^{z\cdot\partial}$ with
the same two bounds. Indeed selecting shift
$+1$ is a condition just on the affected
letters. In the iterated integral argument
use the free exponential of the one-letter
translations on all unaffected slots. It
commutes through all operations on the
selected slots. Its factors there combine over
the subintervals to the full translate. These
are formal exponentials graded by the weight
increase. At fixed output weight only a finite
number of terms is needed. This argument
works also with smooth variable $z$ in a
compact set, treating the resulting polynomials
as multipliers.
## 5. Free cancellation without counting unchanged pairs

Let $d$ denote the phased physical differential in
the corrected coordinates, and $d_0$ its free
part. Work on fixed cuts of $\beta=w+n$ as in
[Filtered charge §3](filtered-charge.md). The free
one-letter differential splits into pairs and
representatives of the surviving $b,c$ jets. This
is the one-letter splitting used in [First §2](../overlap_adjoint_20261205/reduced_differential_20261228/First.md).
Choose homogeneous splittings compatible with
left weight, opposite spin and integer. Take
the odd derivation $H$ sending the second letter
of each free pair to the first, zero on the first
and on the representatives. In particular $H$
is **not** divided by the number of pairs in a
word. We have
\[
                 [d_0,H]=C,\qquad
 C=\text{number of letters belonging to either end of a pair}.
\]
These are supercommutators. All three maps preserve
the invariant algebra. Projection to $C=0$ on this
algebra is the free reduction $\pi_0$ and the
multiplicative section is $i_0$. This follows
directly by dividing $H$ by the positive eigenvalue
on each nonzero eigenspace, so the splitting after
taking invariants introduces no extra cohomology.

For any operator $U$ write $U_e$ for the part
changing $C$ by $e$. Extracting this part from
a correction with identity on unaffected slots
preserves its counts: the increase is computed
only on its selection. The same applies to
$[H,U]$. In particular all the expressions below
can be formed on invariant operators, without
choosing a nilpotent extension of $d$ to colored
operators. Write $d=d_0+E$. Define
\[
        Z=-\sum_{e\ne0}\frac{[H,E_e]}{e},\qquad
        d'=(1+Z)^{-1}d(1+Z).
                                                                    \tag{4}
\]
This is a filtered even change of basis preserving
both spins needed for the fixed charge (left
weight and opposite spin), the character and
$\beta$ filtration. Indeed $H$ undoes the
weight, left weight and character of $d_0$,
and $d$ has the corresponding upper weight
shift and exact compact labels. It also fixes
the unit. Formula (4) is $O_*(g)$ from the
identity in its basis change, and by §4 preserves
the two count bounds. Since $d^2=0$,
$[d_0,E]=-E^2$. Graded Jacobi gives
\[
 [d_0,[H,E_e]]=e E_e-[H,[d_0,E_e]].
\]
Thus all nonzero changes of $C$ in $d'$ are
$O_*(g^2)$. Repeat (4) with $d'$ in place
of $d$. For a nonzero $e$ the component of
$(d'-d_0)^2$ uses at least one off-diagonal
factor and costs $O_*(g^3)$. Hence the final
$d''$ has all nonzero changes of $C$ of size
$O_*(g^3)$. Write $J$ for the product of the
two basis changes, so $d''=J^{-1}dJ$.

Now apply the **exact** cancellation (4) of
Filtered charge to $d''$, taking the free pair
complement $Y$ separately inside each $C>0$.
The resulting inclusion and projection, in
the original $d$ coordinates, are
\[
       i=J i_0+O_*(g^3),\qquad
       \pi_d=\pi_0 J^{-1}+O_*(g^3).                                \tag{5}
\]
Indeed the matrix sending $d_0Y$ to $d''Y$
has off-block entries $O_*(g^3)$, as does
its inverse by bounded conditioning. The same
holds for the cross terms in the pair homotopy
and in the corrected projection, and the latter
is the identity on $C=0$ up to the stated error.
The exact changes, inverses and cancellation
respect inclusions of the cuts. They preserve
the integer with $O(g^\infty)$ precision by
the character and integer argument in §4,
with the corresponding shifts for the charge
and homotopy. Consequently (5) suffices at the
two sizes, while for the chain identities use
the exact maps.

In particular the projection of an unchanged
translated survivor is the ordinary holomorphic
translate. This follows by the mixed free
bracket for antiholomorphic derivatives and
the one-letter description of the representatives.
The procedure above avoids applying a denominator
depending on the total number of translated
nonrepresentative letters in a word to a
first-size correction. Such a denominator would
not generally have the required selection bound.
