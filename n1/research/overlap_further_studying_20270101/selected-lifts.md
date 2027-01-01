# Selecting arguments through the physical column inverse

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We continue [Open inverses](open-inverses.md)
with the **actual** linear marked return of
[Marked return](finite-step.md). We use the massless
four-AP limits of [Long window](long-window.md). The
result is a pair of one-insertion estimates, one for
putting a field into the marked recursion and one for
reading a merged array. The latter applies to arbitrary
exponential forms of fixed degree. It uses the true
tuning with all its levels below the comparison interval.

## 1. Statement and conventions

In the notation of Open inverses keep the flat Wick
polynomial, including its number, at a single root.
Use $B_s^{[j]}$ there and the terminal interpolation
$f_s$ of (7) there. Write
\[
           A_s=\mathcal A_s,\qquad T_s=A_s+U_s+V_s
\]
for the three parts of Marked return (1). On the
upper interval the corresponding operators include
the sum on the translated child cells. The operations
$U_s,V_s$ have size indices $1,2$. Use indices also
in composition, dropping terms with total index above
two. This is equivalent to using a formal variable
$\lambda$ on these parts modulo $\lambda^3$ and
evaluating the three retained coefficients at one
only after the calculation. Actual sizes are
$O_*(g^a)$ at index $a$. One may take the two changes
zero on the unit, by the normalization of the moment
map. Use the equivariant choices within the conserved
integer of [One chart §1](one-chart.md) throughout.
An error $O(g^\infty)$ at a fixed step is harmless
also after a fixed power of the total mesh ratio.

A term on a word selects $k$ of its letters, uses a
kernel on these with $l$ outputs, and applies the
indicated unchanged map to all other letters. Sum
over subsets with the permutation signs, using one
kernel on each list of selected arguments irrespective
of the other arguments. We use
\[
                 k+l\le 3a\quad\text{at index }a>0.                \tag{1}
\]
Arbitrary internal color indices may be kept until
taking the invariant input and output. This does
not define a colored physical field.

* For each input word of weight $w$ there are
  compatible actual column coordinates of the
  type in Long window §3. On $j\le s\le j+K$ their
  regular forms, **modulo numbers**, agree in the
  actual norm with covariantized Wick forms $S_s$
  to $O_*(g^3)R_{js}^{w-4}$ per cell. The latter
  obey (1) with unchanged map $a\mapsto f_s(a,x)$
  and common position $x$. At index zero the
  product is inside Wick ordering, integrated
  in $d^4x$ in units of $j$. Higher kernels are
  distributions on the marked cell. A scalar
  prescription for centered fields is given
  below.
* On the other side there are polynomial readings
  $W_s$ in the unrestricted jets of Open inverses
  for $i\le s\le j$, with unchanged map $B_s^{[j]}$.
  The same (1) holds, and the weight-$v$ output
  is bounded at index $a$ by
  $O_*(g^a)R_{sj}^v$. At $j$ the scalar row is
  the physical mean to $O_*(g^3)$. For a positive
  cut $u$, on one-root polynomial forms, the
  **actual tuning** of [Local flux §§2–3](flux-collapse.md)
  through $u$ is a bounded linear map of the
  positive readings $(W_j)_{\le u}$ up to $O_*(g^3)$.
  Here bounded means $O_*(1)$. This last linear
  map can depend on the whole cut. We will not
  treat it as an operation on a bounded number
  of letters.

In each statement use a fixed finite list of weights
and derivatives. All assertions comparing actual
arrays are on invariant inputs, with exceptional
terms estimated in their value norms. Both statements
apply before quotient by the physical null space.
The second concerns the linear tuning of an **already
merged** array. The rule converting a product to
such an array is a separate issue.
## 2. Fine side

Use local test units, so $d^4x=R_{js}^{-4}d^4z$
on the receiving cell in (7) of Open inverses.
Define $S_s^0$ by the integral in §1. Then
$S_s^0=A_s S_{s+1}^0$. For indices $a=1,2$ prescribe
\[
 S_s^a=A_s S_{s+1}^a+
            U_s S_{s+1}^{a-1}+V_s S_{s+1}^{a-2},                   \tag{2}
\]
omitting a negative index. The forcing at a particular
selection is taken before multiplying by its unchanged
factors at $s$.

Here are details of that prescription. When the next
operation uses $h$ of the former $l$ active outputs and
$b$ formerly unchanged slots, it takes $h+b$ inputs.
If it has $c$ outputs, the new counts are $k+b,l-h+c$.
The sum of the two counts has increased by $b+c-h$,
at most the new cost $h+b+c$. Untouched active outputs
are carried by $A_s$ and kept active, so the count
is valid even for disjoint changes. A former zero-output
kernel can participate by multiplication of its test by
newly selected letters. At the first operation use just
the cell integral on the empty selection. Terms with
the same selected inputs are summed over their internal
histories. These histories and their coefficients do
not involve the other arguments: one can polarize the
input and move all unselected labels to the right in
the original order. No factorial for the length of
the original word remains in the kernel.

In such a term pull the still unchanged factors
through the child sum by the first identity (7)
of Open inverses. This is an identity of functions
on each child cell, including at its boundary and
with their derivatives. Equivalently evaluate the
distribution on the product of the given test and
those functions in the output Wick algebra.
With $w'$ the sum of the weights of the selected
input letters, the remaining forcing on a cell
has norm at most
\[
                    O_*(g^a) R_{js}^{w'-4}.
\]
Indeed each new selected letter of weight $d$
costs at most $\mathfrak p R_{j,s+1}^d$ by that
same estimate on derivatives. The previous
distribution is bounded in its fixed dual norm
on this product by Leibniz's rule. For this
single step, converting to $s$ and summing
children costs a fixed power of $L$, included
in $\mathfrak p$. Polynomial sums use the spare
exponent of Short (20) as in Marked return §4.
Choose a common large finite profile order for
(5) of Open inverses. The distributions there
are finite sums of transported source terms
and compact moment lifts. Their orders can in
fact be bounded by the largest Taylor order in
the specified inversions, by using derivatives
at cell centers as lifts. Test norms with
higher regularity are allowed. This also permits
a single choice for the same selection occurring
in different words.

Apply (5) of Open inverses on this kernel with
$w=w'$ and then multiply back the unchanged factors.
In this multiplication no free contraction is
taken: these are the coefficients of a **single**
Wick polynomial. Flat transport is multiplicative
in them, proving (2). This gives the asserted
$O_*(g^a) R_{js}^{w-4}$ norm on the word at
every level to $t$. The same exponential bounds
hold with a fixed decrease of rate. Only the two
changes, not every step in the interval, require
the decrease. Multiplication by a factor depending
on the position in the middle of a distribution
is the reason for using (7) of Open inverses.

Covariantize in ordinary variables after reducing
the Wick polynomial. Remove the resulting constant
when comparing open arrays. A constant removed at
any level propagates only to a constant, up to the
mask errors in Marked return §2. Such errors are
bounded by arbitrary powers on this interval.
Equations (2) and Marked return (1) now give a
defect in the **actual** open recurrence bounded
by $O_*(g^3) R_{js}^{w-4}$. Apply the argument of
Long window (4)–(5) with this new defect. To
spell out the boundary condition, project the
resulting array at $j$ by the true full reading
through $w$, **including** the profile indices.
Use these data for the actual lifted field at
$j$. At each $s$ the complement to the actual
lifts has norm bounded by
\[
          \mathfrak p R_{js}^{w-4}
                      (g^3+R_{st}^{-9/10}).
\]
The estimate follows by iterating the projected
one-step bound $L^{3-w+1/100}$ on that complement,
starting with the direct bound at $t$. On the
coordinate part iterate the inverse from $j$,
with the forcing from the same defect and the
complement. The inverse on a stretch from $r$ to
$s$ costs $\mathfrak p R_{rs}^{w-4}$ as in Long
window §3. Thus the full difference is at most
\[
          \mathfrak p R_{js}^{w-4}
                        (g^3+R_{st}^{-4/5}).                       \tag{3}
\]
The last term is negligible through $j+K$.
This use of the **whole-word** inverse only
estimates an error. The terms at indices zero,
one and two were already fixed by the inverses
on selections.

Take these coordinates by underlying weight and
use the ordinary profile derivative convention for
copies with profile indices. Fixed-order comparisons
are uniform late in the two physical limits and
the choices of limit points may be made together
as in Long window §3. The new fields are invertible
on the free sections. Indeed the zero-index fields
in separated tests have the same free comparison
by Short Lemma 3(d), with compact moment stencils
and smooth interpolation as in Open inverses §5.
For two different stencil prescriptions the
moments at $j$ of their zero-index forms agree
through the fixed cut to $O_*(R_{jt}^{-1})$
after transport by the same $B_j$. For the
original lattice sum this uses quadrature on
smooth tests and the Taylor error of the compact
stencils on polynomial fields. In separated
pairings use the corresponding differentiated
line estimate, as in Generation §4. Differentiating
the interpolant gives the same estimate at any
fixed order when exactness is imposed first at
that larger order. Equivalently expand each
compact stencil at a nearby site in the finite
difference jets of the line, with lower moments
zero. The missing terms have an extra terminal
mesh by the next difference estimate. Thus
Long window §§4–6 give the same $O_*(g)$ free
comparison and the same conditioning of the
quotient change. In applying the moment comparison
to a cell with faces one can sum over its
terminal cells, with boundary error
$O_*(R_{jt}^{-1})$. This uses no pointwise
limit of an interacting kernel.
## 3. Reading on the coarse interval

Set $W_s^0=B_s^{[j]}$. Impose the coefficient equations
\[
 W_{s+1}^a=W_s^a A_s+
            W_s^{a-1}U_s+W_s^{a-2}V_s,\qquad a=1,2.                \tag{4}
\]
In this equation the second operator in a composition
acts first. In a forcing term keep track of selected
arguments exactly as in §2. For example if an operation
with $k$ inputs and $l$ outputs is followed by a row on
$h$ of those outputs and $b$ formerly unchanged slots,
with $c$ final outputs, the new arguments number
$k+b,l-h+c$. An untouched output of the first operation
is evaluated by $B_s^{[j]}$. On all the other letters
$B_s^{[j]}A_s=B_{s+1}^{[j]}$ by Open inverses (1).
For a selected kernel with total **active output**
weight $v'$ the forcing is bounded in operator norm by
$O_*(g^a)R_{s+1,j}^{v'}$. Indeed each factor of final
weight $e$ on an unchanged former output costs
$\mathfrak p R_{sj}^e$, and the former row costs the
indicated power for the other outputs. The single-step
difference between the two ratios costs $L^{v'}$.
Use exponential coefficient norms, decreasing the rate
for each change as before.

Apply (6) of Open inverses with $v=v'$ on this kernel
alone. The single path of roots is independent of all
slots. Extend by the unchanged map on the others.
This proves (4) and (1), and gives the claimed bound
on all the rows. For a fixed cut the total number of
output weight partitions used on a fixed input is
finite. These row choices are compatible as the cut
is enlarged since each selection uses its own output
weight and the same unchanged factors. Use zero
correction on the empty input. This is possible in
(4) since $T_s$ fixes the unit. In particular on
the invariant list one may remove numbers both
from the input and the output of (4) when considering
positive weights only.

For the scalar output write $\omega_{\mathrm{ret}}$
for the number obtained from a mark at $j$, including
its initial constant and all remaining emissions.
On a unit exponential form $F$ of fixed degree we have
\[
        \omega_{\mathrm{ret}}(\mathcal C{:}F{:})
                         =(W_j F)_0+O_*(g^3).                       \tag{5}
\]
Here $\mathcal C$ includes the assignments on the true
reads, leaving a separated number as a number.
To prove (5), start the three coefficient recurrences
$F_s=T_s F_{s+1}$ at $j$ with $F$ at index zero.
On the open invariant forms the flat propagation
bound is $\mathfrak p R_{ab}^{-3}$ by (2) of Open
inverses applied to every slot. Each monomial has
at least two letters by invariance. A nonzero
scalar at an intermediate stage has no subsequent
effect on an open form. On each of the at most
three stretches between changes use this bound,
charging a fixed power of $L$ at a change. There
are at most $(2K+1)^2$ choices of change levels
per type. Thus each positive-length part at $s$
has bound $\mathfrak p g^a R_{sj}^{-3}$. The
numbers are bounded by summing the one-step
emissions, with no such decay required of an
already emitted number.

Covariantizing these approximants incurs a defect
$O_*(g^3)R_{sj}^{-3}$ at a return to $s$ by Marked
return (1), including the scalar. A pure constant
is passed exactly. The sum of the actual remaining
emissions from one open defect costs at most
$\mathfrak p$ times its norm by the total return
bound of Thin frame §2, including the final
finite levels. This also bounds the contribution
of the open remainder at $i$ by
$\mathfrak p R_{ij}^{-3}$. Finally the coefficient
equations (4) identify the sum with $W_i F_i$ in
the scalar row, which likewise costs at most
$\mathfrak p R_{ij}^{-3}$ on the open part.
This proves (5). The replacement by a physical
mean has the additional negligible centered
partition error of Long window §4. This argument
keeps all scalar changes from undoing Wick order.

In particular a singleton $S_j$ can be centered
by subtracting $(W_j S_j)_0$ up to $O_*(g^3)$.
A positive input in this subtracted term must be
selected **in its entirety**, since an unchanged
jet has strictly positive weight. Its length is
therefore at most $3a$. The same rule can be
used before composition at an intermediate
level with $R_{js}=\mathfrak p$ by including the
steps down to $j$ in (5). The open error in (3)
then costs $O_*(g^3)$ in the final number. No
assumption about a small actual one-point
coefficient at a fixed physical position enters.
## 4. Comparison with the full tuning

Write $\mathcal L_u$ for the linear tuning on open
arrays at $j$ with no forcing below $j$, as in
Long window §5. The input is a single mark after
the packing there. Let $E_j$ be the right inverse
of the positive polynomial moments through $u$,
without scalar input. For this section write $W_s$
for its positive rows through $u$, again dropping
numbers on the input. The following identity holds
on a bounded set of exponential forms of fixed
degree, with an error linear in the bound:
\[
 \mathcal L_u(\mathcal C{:}F{:})=
     \mathcal L_u(\mathcal C{:}E_j{:})\,
            (W_j E_j)^{-1} W_j F+O_*(g^3).                         \tag{6}
\]
On the right use covariantization of each column
of $E_j$. All norms of factors there are
$\mathfrak p$. In particular $W_j^0 E_j=1$,
so one can use either the ordinary inverse or
its index-two truncation. The true tuning on
the left is not truncated at the coarse end of
the comparison interval.

Take the formal residual
$F_j=F-E_j(W_j E_j)^{-1}W_j F$ through index two.
Transport it by $T$ as in §3 modulo constants.
Equations (4) show that $W_s F_s=0$ through the
same indices at every level. We claim for
$a=0,1,2$ that
\[
                 \|F_s^a\|_\kappa
                    \le\mathfrak p g^a R_{sj}^{-u-1}.              \tag{7}
\]
At index zero this is (3) of Open inverses.
Assume the bounds at all earlier indices. Divide
the zero reading in row $v$ by $R_{sj}^v$.
By (4) the resulting unscaled polynomial
moment of $F_s^a$ is bounded by the right side
of (7), since each of the other terms acts
on an earlier index and the power from the
row is canceled by that division. Lift all
these moments by $E_s$ at this scale. The
difference lies in $Z_s^u$ of Open inverses.
It obeys the flat recurrence with a forcing
in $Z_s^u$ bounded by the same right side:
one subtracts the lift here, adds the one-step
image of the next lift and includes the changes
on earlier indices. A fixed power of $L$ here
costs $\mathfrak p$. Propagate by (3) of Open
inverses. Each transported term costs at most
the right side of (7), and there are at most
$K+1$ terms. This proves (7).

After evaluation at $\lambda=1$ and covariantization
the defect on return to $s$ is at most
$O_*(g^3)R_{sj}^{-u-1}$ by (7) and Marked return.
Apply the **forced** coordinate estimate following
Long window (7). In detail, in the sum of
[Generation (7)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
down to $i$ the terminal contribution of this sequence
is bounded by $\mathfrak p R_{ij}^{-1+1/200}$.
Removing a forcing at $s$ costs its norm times
$\mathfrak p R_{sj}^{u+1/200}$: the immediate
coordinate has that inverse bound and any later
projection of its complement uses the decay
$R_{rs}^{-u-1+1/100}$ for $r<s$. Their sum is
geometric. Sum also over $s$ with (7). For the
now unforced array the rest of the tuning costs
$\mathfrak p R_{ij}^{-1+3/200}$ by the same
complement bound. Both terminal powers are
$O_*(g^3)$ by the choice of $K$. This proves (6).

Thus at fixed positive cut one is left with
a finite **linear** decoding of the rows, followed
by the physical quotient. Inverting the matrix
of actual output fields on a moment-subtracted
shape has cost $\mathfrak p$ by Long window §5,
also with the new columns of §2 since its free
comparison uses the same moments. The error of
(6) stays $O_*(g^3)$ on that inversion. Nothing
here bounds the order of this decoding by itself.
In particular an arbitrary choice of section of
the physical equations on the whole word would
not justify the order hypothesis in
[Invariant order §6](invariant-order.md).
